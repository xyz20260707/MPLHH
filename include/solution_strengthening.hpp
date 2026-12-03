#pragma once
#include "packing_evaluation.hpp"
#include "gurobi_c++.h"
#include "pallet_pattern_generation.hpp"

namespace pallet_patterns {
using pallet::PalletGroup;

struct StrengtheningMetrics {
    int cached_layouts=0, patterns=0, optional_value_status=0, optional_value_solutions=0;
    int incumbent_patterns=0, seeded_patterns=0;
    int pallets_before=0, pallets_after_first=0, pallet_status=0, pallet_solutions=0;
    bool pool_limit_reached=false;
    PatternGenerationMetrics generation;
    long long optional_value_before=0, optional_value_gain=0;
    double strengthening_seconds=0, generation_seconds=0, model_build_seconds=0, optional_value_solver_seconds=0;
    double pallet_solver_seconds=0;
    double pallet_time_limit=0, optional_value_time_limit=0;
    std::optional<double> pallet_bound, optional_value_bound;
};
inline StrengtheningMetrics metrics;

inline PalletGroup loaded_part_type_set(const PalletGroup& group,const PalletPackingResult& layout,const pallet::LoadingInstance& data) {
    PalletGroup active;
    for(int t:group) {
        if(data.part_types[t].mandatory_stack_count>0||layout.loaded_optional_count_by_part_type[t]>0)active.push_back(t);
    }
    return pallet::canonical_part_type_set(std::move(active));
}

inline double elapsed_seconds(const pallet::IntegratedPackingEvaluator& evaluator) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now()-evaluator.start).count();
}

inline void strengthen_solution(pallet::MPLHHSolution& incumbent,const pallet::LoadingInstance& data,pallet::IntegratedPackingEvaluator& evaluator,
                   std::uint64_t seed) {
    if(!incumbent.witness.feasible||incumbent.pallet_assignment.empty())return;
    const double started=elapsed_seconds(evaluator);
    const double deadline=evaluator.phase_deadline_seconds;
    const double generation_deadline=started+(deadline-started)*evaluator.config.pattern_generation_time_fraction;
    const auto limit=static_cast<std::size_t>(evaluator.config.pattern_pool_limit);
    metrics.optional_value_before=incumbent.witness.total_optional_value;
    metrics.pallets_before=static_cast<int>(incumbent.pallet_assignment.size());
    metrics.pallets_after_first=metrics.pallets_before;

    if(incumbent.pallet_assignment.size()>limit) {
        metrics.pool_limit_reached=true;
        return;
    }
    try {
        std::map<PalletGroup,PalletPackingResult> pattern_pool;
        std::set<PalletGroup> selected_pattern_sets;
        for(std::size_t i=0;i<incumbent.pallet_assignment.size();++i) {
            evaluator.check_deadline();
            const auto& layout=incumbent.witness.pallets[i];
            auto active=loaded_part_type_set(incumbent.pallet_assignment[i],layout,data);
            evaluator.validate_pallet_layout(active,layout);
            selected_pattern_sets.insert(active);
            pattern_pool.emplace(std::move(active),layout);
        }
        metrics.incumbent_patterns=static_cast<int>(pattern_pool.size());
        evaluator.phase_deadline_seconds=generation_deadline;
        try {
            evaluator.visit_verified_cached_layouts([&](const PalletGroup& group,const PalletPackingResult& layout) {
                evaluator.check_deadline();
                if(!layout.feasible)return;
                ++metrics.cached_layouts;
                auto active=loaded_part_type_set(group,layout,data);
                auto found=pattern_pool.find(active);
                if(found==pattern_pool.end()&&pattern_pool.size()>=limit)return;
                if(found!=pattern_pool.end()&&found->second.optional_value>=layout.optional_value)return;
                evaluator.validate_pallet_layout(active,layout);
                if(found==pattern_pool.end())pattern_pool.emplace(std::move(active),layout);
                else found->second=layout;
            });
        } catch(const MPLHHDeadline&) {}
        metrics.seeded_patterns=static_cast<int>(pattern_pool.size());
        try {
            PalletPatternGenerator generator(data,evaluator,seed,metrics.generation);
            generator.generate_and_improve_pool(pattern_pool,limit);
        } catch(const MPLHHDeadline&) {}
        evaluator.phase_deadline_seconds=deadline;
        const auto model_started=elapsed_seconds(evaluator);
        metrics.generation_seconds=model_started-started;
        metrics.patterns=static_cast<int>(pattern_pool.size());
        metrics.pool_limit_reached=pattern_pool.size()>=limit;
        evaluator.check_deadline();
        GRBEnv environment(true);
        environment.set(GRB_IntParam_OutputFlag,0);
        environment.start();
        GRBModel model(environment);
        model.set(GRB_IntParam_Threads,1);
        model.set(GRB_DoubleParam_MIPGap,0);
        model.set(GRB_DoubleParam_MIPGapAbs,0);

        std::vector<GRBLinExpr> type_coverage(data.part_types.size(),0);
        std::vector<GRBVar> pattern_selected;
        pattern_selected.reserve(pattern_pool.size());
        GRBLinExpr pallet_count_objective=0,optional_value=0;
        for(const auto& [group,layout]:pattern_pool) {
            evaluator.check_deadline();
            auto pattern_selected_var=model.addVar(0,1,0,GRB_BINARY);
            pattern_selected.push_back(pattern_selected_var);
            pallet_count_objective+=pattern_selected_var;
            optional_value+=double(layout.optional_value)*pattern_selected_var;
            for(int t:group)type_coverage[t]+=pattern_selected_var;
        }
        for(int t=0;t<int(data.part_types.size());++t) {
            if(data.part_types[t].mandatory_stack_count)model.addConstr(type_coverage[t]==1);
            else model.addConstr(type_coverage[t]<=1);
        }
        auto pallet_count_constraint=model.addConstr(pallet_count_objective<=metrics.pallets_before);
        model.setObjective(pallet_count_objective,GRB_MINIMIZE);
        model.update();
        const auto set_pattern_start=[&] {
            std::size_t index=0;
            for(const auto& item:pattern_pool)
                pattern_selected[index++].set(GRB_DoubleAttr_Start,selected_pattern_sets.count(item.first)?1.0:0.0);
        };
        const auto query_objective_bound=[&]() -> std::optional<double> {
            const double bound=model.get(GRB_DoubleAttr_ObjBound);
            if(std::isfinite(bound)&&std::abs(bound)<GRB_INFINITY)return bound;
            return std::nullopt;
        };
        const auto read_selected_patterns=[&] {
            pallet::PalletAssignment pallet_assignment;
            pallet::PackingWitness witness;
            witness.feasible=true;
            std::vector<int> seen(data.part_types.size());
            std::size_t index=0;
            for(const auto& [group,layout]:pattern_pool) {
                if(pattern_selected[index++].get(GRB_DoubleAttr_X)<=0.5)continue;
                evaluator.validate_pallet_layout(group,layout);
                for(int t:group)++seen[t];
                pallet_assignment.push_back(group);
                witness.pallets.push_back(layout);
                witness.total_optional_value=checked_add_int64(witness.total_optional_value,layout.optional_value);
            }
            for(int t=0;t<int(seen.size());++t) {
                if(seen[t]>1||(data.part_types[t].mandatory_stack_count&&seen[t]!=1))
                    throw std::runtime_error("Recombination changed part type ownership");
            }
            return std::make_pair(std::move(pallet_assignment),std::move(witness));
        };
        const auto accept_improvement=[&](pallet::PalletAssignment& pallet_assignment,pallet::PackingWitness& witness) {
            const int count=static_cast<int>(pallet_assignment.size());
            if(pallet::lexicographically_better(count,witness.total_optional_value,static_cast<int>(incumbent.pallet_assignment.size()),incumbent.witness.total_optional_value)) {
                incumbent.pallet_assignment=std::move(pallet_assignment);
                incumbent.witness=std::move(witness);
                pallet::record_solution_objective(incumbent,evaluator,"final_solution_strengthening");
            }
        };
        set_pattern_start();
        metrics.model_build_seconds=elapsed_seconds(evaluator)-model_started;
        const double left=deadline-elapsed_seconds(evaluator);
        if(left>0) {
            metrics.pallet_time_limit=left*evaluator.config.pallet_count_objective_time_fraction;
            model.set(GRB_DoubleParam_TimeLimit,metrics.pallet_time_limit);
            model.optimize();
            metrics.pallet_solver_seconds=model.get(GRB_DoubleAttr_Runtime);
            metrics.pallet_status=model.get(GRB_IntAttr_Status);
            metrics.pallet_solutions=model.get(GRB_IntAttr_SolCount);
            metrics.pallet_bound=query_objective_bound();
            if(metrics.pallet_solutions>0) {
                auto [pallet_assignment,witness]=read_selected_patterns();
                const int count=static_cast<int>(pallet_assignment.size());
                if(count>metrics.pallets_before)
                    throw std::runtime_error("Recombination exceeded the starting pallet count");
                metrics.pallets_after_first=count;
                long long warm_start_optional_value=0;
                for(const auto& group:selected_pattern_sets)warm_start_optional_value=checked_add_int64(warm_start_optional_value,pattern_pool.at(group).optional_value);
                if(pallet::lexicographically_better(count,witness.total_optional_value,metrics.pallets_before,warm_start_optional_value))
                    selected_pattern_sets=std::set<PalletGroup>(pallet_assignment.begin(),pallet_assignment.end());
                accept_improvement(pallet_assignment,witness);
            }
        }
        if(elapsed_seconds(evaluator)<deadline) {

            pallet_count_constraint.set(GRB_CharAttr_Sense,GRB_EQUAL);
            pallet_count_constraint.set(GRB_DoubleAttr_RHS,metrics.pallets_after_first);
            model.setObjective(optional_value,GRB_MAXIMIZE);
            set_pattern_start();
            const double remaining=deadline-elapsed_seconds(evaluator);
            if(remaining>0) {
                metrics.optional_value_time_limit=remaining;
                model.set(GRB_DoubleParam_TimeLimit,metrics.optional_value_time_limit);
                model.optimize();
                metrics.optional_value_solver_seconds=model.get(GRB_DoubleAttr_Runtime);
                metrics.optional_value_status=model.get(GRB_IntAttr_Status);
                metrics.optional_value_solutions=model.get(GRB_IntAttr_SolCount);
                metrics.optional_value_bound=query_objective_bound();
                if(metrics.optional_value_solutions>0) {
                    auto [pallet_assignment,witness]=read_selected_patterns();
                    if(pallet_assignment.size()!=static_cast<std::size_t>(metrics.pallets_after_first))
                        throw std::runtime_error("Optional value optimization changed the first-stage pallet count");
                    accept_improvement(pallet_assignment,witness);
                }
            }
        }
    } catch(const MPLHHDeadline&) {
    } catch(const GRBException& error) {
        metrics.optional_value_status=-error.getErrorCode();
        std::cerr<<error.getMessage()<<'\n';
    }
    evaluator.phase_deadline_seconds=deadline;
    metrics.optional_value_gain=incumbent.witness.total_optional_value-metrics.optional_value_before;
    metrics.strengthening_seconds=elapsed_seconds(evaluator)-started;
}
}
