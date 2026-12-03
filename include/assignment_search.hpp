#pragma once

#include "solver.hpp"

namespace mplhh {
struct MandatoryPalletAssignment {
    PalletGroup group;
    long long mandatory_area=0;
    PalletPackingResult layout;
};

using MandatoryPalletAssignmentList=std::vector<MandatoryPalletAssignment>;

template<class RNG> class PalletAssignmentSearch {
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    const std::uint64_t seed;
    const MPLHHSolution& incumbent;
    CandidateEvaluation<RNG>& candidate_evaluation;
    std::map<PalletGroup,bool> checked_mandatory_groups;
    std::set<PalletAssignment> evaluated_mandatory_partitions;

    static PalletGroup with_part_type(PalletGroup group,int part_type) {
        group.insert(std::lower_bound(group.begin(),group.end(),part_type),part_type);
        return group;
    }

public:
    const pallet::LoadingInstance& data;
    const long long pallet_area;
    PalletGroup mandatory_types;
    std::vector<long long> mandatory_area_by_type;

    PalletAssignmentSearch(const pallet::LoadingInstance& input,pallet::IntegratedPackingEvaluator& evaluator,
                     std::uint64_t base_seed,const MPLHHSolution& incumbent,CandidateEvaluation<RNG>& acceptance)
        :packing_evaluator(evaluator),seed(base_seed),incumbent(incumbent),candidate_evaluation(acceptance),
         data(input),pallet_area(1LL*input.pallet_width*input.pallet_length),mandatory_area_by_type(input.part_types.size()) {
        for(int part_type=0;part_type<int(data.part_types.size());++part_type) {
            mandatory_area_by_type[part_type]=pallet::mandatory_footprint_area(data.part_types[part_type]);
            if(data.part_types[part_type].mandatory_stack_count>0)mandatory_types.push_back(part_type);
        }
    }

    bool fits_mandatory_group(const MandatoryPalletAssignment& mandatory_pallet,int part_type) {
        packing_evaluator.check_deadline();
        if(mandatory_pallet.group.size()>=static_cast<std::size_t>(data.max_part_types_per_pallet)||mandatory_area_by_type[part_type]>pallet_area-mandatory_pallet.mandatory_area)
            return false;
        auto group=with_part_type(mandatory_pallet.group,part_type);
        const auto known=checked_mandatory_groups.find(group);
        if(known!=checked_mandatory_groups.end())return known->second;
        const bool feasible=packing_evaluator.permits_part_type_insertion(mandatory_pallet.group,part_type)&&packing_evaluator.evaluate_mandatory_loading(group,seed,false).feasible;
        if(checked_mandatory_groups.size()>=static_cast<std::size_t>(packing_evaluator.config.cache_entry_limit))
            checked_mandatory_groups.clear();
        checked_mandatory_groups.emplace(std::move(group),feasible);
        return feasible;
    }

    void assign_part_type(MandatoryPalletAssignment& mandatory_pallet,int part_type) {
        auto group=with_part_type(mandatory_pallet.group,part_type);
        auto layout=packing_evaluator.evaluate_mandatory_loading(group,seed,false);
        if(!layout.feasible)throw std::logic_error("A verified mandatory group lost its layout");
        packing_evaluator.retain_mandatory_layout(group,layout);
        mandatory_pallet={std::move(group),mandatory_pallet.mandatory_area+mandatory_area_by_type[part_type],std::move(layout)};
    }

    void evaluate_assignment_candidate(const MandatoryPalletAssignmentList& mandatory_assignment) {
        std::vector<const MandatoryPalletAssignment*> ordered;
        for(const auto& mandatory_pallet:mandatory_assignment)if(!mandatory_pallet.group.empty())ordered.push_back(&mandatory_pallet);
        if(ordered.size()>incumbent.pallet_assignment.size())return;
        std::sort(ordered.begin(),ordered.end(),[](auto a,auto b){return a->group<b->group;});

        PalletAssignment pallet_assignment;
        pallet::PackingWitness mandatory_witness{true,0,{}};
        std::vector<bool> seen(data.part_types.size());
        for(const auto* mandatory_pallet:ordered) {
            for(int part_type:mandatory_pallet->group) {
                if(seen[part_type]||data.part_types[part_type].mandatory_stack_count<=0)
                    throw std::logic_error("Invalid mandatory assignment ownership");
                seen[part_type]=true;
            }
            pallet_assignment.push_back(mandatory_pallet->group);
            mandatory_witness.pallets.push_back(mandatory_pallet->layout);
        }
        for(int part_type:mandatory_types)if(!seen[part_type])
            throw std::logic_error("Incomplete mandatory assignment");
        if(pallet_assignment.size()<incumbent.pallet_assignment.size())candidate_evaluation.accept_improvement(pallet_assignment,mandatory_witness);

        if(evaluated_mandatory_partitions.count(pallet_assignment))return;
        check_skyline_stop();
        packing_evaluator.check_deadline();
        if(evaluated_mandatory_partitions.size()>=static_cast<std::size_t>(packing_evaluator.config.cache_entry_limit))
            evaluated_mandatory_partitions.clear();
        evaluated_mandatory_partitions.insert(pallet_assignment);

        candidate_evaluation.evaluate_mandatory_verified_assignment(std::move(pallet_assignment),mandatory_witness,packing_evaluator.stats.candidates);
    }
};
}
