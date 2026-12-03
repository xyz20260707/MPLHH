#pragma once
#include "initial_solution.hpp"
#include "solution_strengthening.hpp"

namespace mplhh {
struct MPLHHMetrics {
    int initial_pallet_count=0;
    long long initial_optional_value=0;
    double initial_seconds=0, assignment_search_seconds=0;
    bool assignment_search_time_limit=false;
    long long evaluated=0, accepted_fewer_pallets=0, accepted_higher_optional_value=0;
    int assignment_search_pallets=0;
    long long assignment_search_optional_value=0;
    long long insertion_calls=0, reassignment_calls=0, complement_calls=0;
    long long gda_rounds=0, gda_targets=0, gda_exchanges=0, gda_squeezes=0;
    long long gda_fixed_rounds=0, gda_fixed_complete=0;
    int brkga_population=0;
    long long brkga_generations=0, brkga_decoded=0;
};
inline MPLHHMetrics trace;

inline PalletPackingResult mandatory_layout_only(PalletPackingResult packing_witness) {
    auto& rectangles=packing_witness.placed_rects;
    rectangles.erase(std::remove_if(rectangles.begin(),rectangles.end(),[](const auto& p){return p.is_optional;}),rectangles.end());
    std::fill(packing_witness.loaded_optional_count_by_part_type.begin(),packing_witness.loaded_optional_count_by_part_type.end(),0);
    packing_witness.optional_value=0;return packing_witness;
}

template<class RNG> void construct_initial_solution_rr_bf(MPLHHSolution& initial_solution,const pallet::LoadingInstance& instance_data,pallet::IntegratedPackingEvaluator& packing_evaluator,RNG& rng,std::uint64_t seed) {
    RRBFInitialSolution search(instance_data,packing_evaluator,seed);
    initial_solution=search.construct_single_type_fallback();
    pallet::record_loading_event(initial_solution,packing_evaluator,"fallback_feasible");
    if(!initial_solution.witness.feasible)return;
    auto rr_bf_solution=search.construct_rr_bf_assignment(initial_solution);
    if(rr_bf_solution.witness.feasible)initial_solution=std::move(rr_bf_solution);
    search.validate_mandatory_assignment(initial_solution);
    PalletAssignment complete_assignment=initial_solution.pallet_assignment;
    if(!pallet::complete_type_assignment(complete_assignment,instance_data,packing_evaluator,0,rng,false)||complete_assignment.size()!=initial_solution.pallet_assignment.size())throw std::runtime_error("RR-BF changed its mandatory ownership during optional fill");

    for(std::size_t b=0;b<complete_assignment.size();++b)
        packing_evaluator.retain_mandatory_layout(pallet::canonical_part_type_set(complete_assignment[b]),mandatory_layout_only(initial_solution.witness.pallets[b]));
    auto packing_witness=packing_evaluator.evaluate_assignment(complete_assignment,seed);
    if(packing_witness.feasible){initial_solution.pallet_assignment=std::move(complete_assignment);initial_solution.witness=std::move(packing_witness);}
}

template<class RNG> class CandidateEvaluation {
    const pallet::LoadingInstance& instance_data;
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    RNG& rng;
    std::uint64_t seed;
    MPLHHSolution& incumbent;
public:
    CandidateEvaluation(const pallet::LoadingInstance& input,pallet::IntegratedPackingEvaluator& evaluator,RNG& random_generator,std::uint64_t base_seed,MPLHHSolution& incumbent)
        :instance_data(input),packing_evaluator(evaluator),rng(random_generator),seed(base_seed),incumbent(incumbent){}
    void refresh_incumbent_from_cache(std::uint64_t packing_seed) {
        auto packing_witness=packing_evaluator.evaluate_assignment(incumbent.pallet_assignment,packing_seed,true);
        if(packing_witness.feasible&&packing_witness.total_optional_value>incumbent.witness.total_optional_value){
            incumbent.witness=std::move(packing_witness);pallet::record_solution_objective(incumbent,packing_evaluator,"pallet_assignment_search");
        }
    }
    bool accept_improvement(PalletAssignment candidate_assignment,pallet::PackingWitness packing_witness) {
        if(!packing_witness.feasible||!pallet::lexicographically_better(int(candidate_assignment.size()),packing_witness.total_optional_value,int(incumbent.pallet_assignment.size()),incumbent.witness.total_optional_value))return false;
        if(candidate_assignment.size()<incumbent.pallet_assignment.size())++trace.accepted_fewer_pallets;else ++trace.accepted_higher_optional_value;
        incumbent.pallet_assignment=std::move(candidate_assignment);
        incumbent.witness=std::move(packing_witness);
        pallet::record_solution_objective(incumbent,packing_evaluator,"pallet_assignment_search");
        ++packing_evaluator.stats.accepted;

        return true;
    }
private:
    bool evaluate_and_accept_candidate(PalletAssignment candidate_assignment,int assignment_completion_mode,bool allow_feedback_singleton,long long iteration,
                         const std::vector<PalletPackingResult>* mandatory_layouts=nullptr) {
        if(candidate_assignment.size()>incumbent.pallet_assignment.size()){++packing_evaluator.stats.count_rejected;return false;}
        refresh_incumbent_from_cache(seed+iteration);
        long long optional_value_upper_bound=0;
        for(const auto& b:candidate_assignment)optional_value_upper_bound+=pallet::pallet_optional_value_upper_bound(instance_data,b);
        if(candidate_assignment.size()==incumbent.pallet_assignment.size()&&optional_value_upper_bound<=incumbent.witness.total_optional_value&&packing_evaluator.evaluate_assignment(candidate_assignment,seed+iteration,true).feasible){
            ++packing_evaluator.stats.bound_rejected;return false;
        }
        ++trace.evaluated;
        auto packing_witness=packing_evaluator.evaluate_assignment(candidate_assignment,seed+100+iteration,false,mandatory_layouts);
        if(!packing_witness.feasible&&pallet::repair_packing_feedback(candidate_assignment,instance_data,packing_evaluator,int(incumbent.pallet_assignment.size()),seed+100+iteration,allow_feedback_singleton)){
            PythonCompatibleRng feedback_rng(std::to_string(seed^std::uint64_t(iteration+0x9e3779b9ULL)));

            if(pallet::complete_type_assignment(candidate_assignment,instance_data,packing_evaluator,assignment_completion_mode,feedback_rng,false))packing_witness=packing_evaluator.evaluate_assignment(candidate_assignment,seed+500+iteration);
        }
        refresh_incumbent_from_cache(seed+iteration);
        if(packing_witness.feasible&&mandatory_layouts)
            for(std::size_t i=0;i<candidate_assignment.size();++i)
                candidate_assignment[i]=pallet_patterns::loaded_part_type_set(pallet::canonical_part_type_set(candidate_assignment[i]),packing_witness.pallets[i],instance_data);
        if(accept_improvement(std::move(candidate_assignment),std::move(packing_witness)))return true;

        return false;
    }

public:
    bool evaluate_candidate_assignment(PalletAssignment candidate_assignment,int assignment_completion_mode,bool allow_new_pallet,long long iteration,bool allow_feedback_singleton=false) {
        if(!pallet::complete_type_assignment(candidate_assignment,instance_data,packing_evaluator,assignment_completion_mode,rng,allow_new_pallet)){return false;}
        return evaluate_and_accept_candidate(std::move(candidate_assignment),assignment_completion_mode,allow_new_pallet||allow_feedback_singleton,iteration);
    }

    void evaluate_mandatory_verified_assignment(PalletAssignment candidate_assignment,const pallet::PackingWitness& mandatory_witness,long long iteration) {
        PythonCompatibleRng optional_rng(std::to_string(seed));
        if(!pallet::complete_type_assignment(candidate_assignment,instance_data,packing_evaluator,0,optional_rng,false)||candidate_assignment.size()!=mandatory_witness.pallets.size())
            throw std::logic_error("Optional filling changed the mandatory assignment");
        evaluate_and_accept_candidate(std::move(candidate_assignment),0,true,iteration,&mandatory_witness.pallets);
    }
};

template<class RNG, class Search> MPLHHSolution solve_mplhh(const pallet::LoadingInstance& instance_data,pallet::IntegratedPackingEvaluator& packing_evaluator,RNG& rng,
                                               std::uint64_t seed,Search assignment_search) {
    trace={};
    pallet_patterns::metrics={};
    MPLHHSolution incumbent;
    packing_evaluator.phase_deadline_seconds=packing_evaluator.config.time_limit_seconds*(1-packing_evaluator.config.strengthening_time_fraction);
    std::function<void()> stop=[&]{packing_evaluator.check_deadline();};
    SkylineStopCallbackScope scope(stop);
    try {
        construct_initial_solution_rr_bf(incumbent,instance_data,packing_evaluator,rng,seed);
        if(incumbent.witness.feasible) {
            trace.initial_pallet_count=int(incumbent.pallet_assignment.size());
            trace.initial_optional_value=incumbent.witness.total_optional_value;
            trace.initial_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-packing_evaluator.start).count();
            pallet::record_solution_objective(incumbent,packing_evaluator,"initial_solution_construction");
            CandidateEvaluation<RNG> evaluator(instance_data,packing_evaluator,rng,seed,incumbent);
            if(!incumbent.pallet_assignment.empty())assignment_search(instance_data,packing_evaluator,rng,seed,incumbent,evaluator);
        }
    } catch(const MPLHHDeadline&) {trace.assignment_search_time_limit=true;}

    packing_evaluator.phase_deadline_seconds=std::min(packing_evaluator.config.time_limit_seconds,std::chrono::duration<double>(
        std::chrono::steady_clock::now()-packing_evaluator.start).count()+packing_evaluator.config.time_limit_seconds*packing_evaluator.config.strengthening_time_fraction);
    auto cached_final_witness=packing_evaluator.evaluate_assignment(incumbent.pallet_assignment,seed,true);
    if(cached_final_witness.feasible&&cached_final_witness.total_optional_value>incumbent.witness.total_optional_value) {
        incumbent.witness=std::move(cached_final_witness);
        pallet::record_solution_objective(incumbent,packing_evaluator,"pallet_assignment_search");
    }
    if(incumbent.witness.feasible&&incumbent.trace.empty()) {
        trace.initial_pallet_count=int(incumbent.pallet_assignment.size());
        trace.initial_optional_value=incumbent.witness.total_optional_value;
        pallet::record_solution_objective(incumbent,packing_evaluator,"initial_solution_construction");
    }
    trace.assignment_search_seconds=pallet_patterns::elapsed_seconds(packing_evaluator);
    if(incumbent.witness.feasible) {
        trace.assignment_search_pallets=int(incumbent.pallet_assignment.size());
        trace.assignment_search_optional_value=incumbent.witness.total_optional_value;
    }
    if(packing_evaluator.config.strengthening_time_fraction>0) {
        pallet::record_loading_event(incumbent,packing_evaluator,"final_solution_strengthening");
        pallet_patterns::strengthen_solution(incumbent,instance_data,packing_evaluator,seed);
    }
    pallet::record_loading_event(incumbent,packing_evaluator,"completed");
    return incumbent;
}

}
