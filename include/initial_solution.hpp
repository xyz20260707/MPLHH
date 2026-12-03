#pragma once
#include "packing_evaluation.hpp"

namespace mplhh {
using pallet::PalletGroup;
using pallet::PalletAssignment;
using pallet::MPLHHSolution;

class RRBFInitialSolution {
    using Area=long long;
    const pallet::LoadingInstance& instance_data;
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    std::uint64_t seed;
    std::vector<Area> mandatory_area_by_type;
    const Area pallet_area;
    PalletGroup mandatory_types;
    Area total_mandatory_area=0;

    static Area ceil_div(Area value,Area divisor) {
        return value/divisor+(value%divisor!=0);
    }
    Area mandatory_footprint_area(const PalletGroup& group) const {
        Area result=0;
        for(int k:group)result+=mandatory_area_by_type[k];
        return result;
    }

public:
    RRBFInitialSolution(const pallet::LoadingInstance& input,pallet::IntegratedPackingEvaluator& evaluator,std::uint64_t base_seed)
        :instance_data(input),packing_evaluator(evaluator),seed(base_seed),mandatory_area_by_type(instance_data.part_types.size()),pallet_area(Area(instance_data.pallet_width)*instance_data.pallet_length) {
        int mandatory_footprint_count=0;
        for(int i=0;i<int(instance_data.part_types.size());++i) {
            const auto& t=instance_data.part_types[i];
            if(!t.mandatory_stack_count)continue;
            const Area each=Area(t.w)*t.l;
            if(each>pallet_area/t.mandatory_stack_count)throw std::runtime_error("Mandatory type exceeds a pallet area");
            mandatory_area_by_type[i]=each*t.mandatory_stack_count;
            if(mandatory_area_by_type[i]>LLONG_MAX-total_mandatory_area||t.mandatory_stack_count>INT_MAX-mandatory_footprint_count)
                throw std::runtime_error("RR-BF mandatory totals overflow");
            total_mandatory_area+=mandatory_area_by_type[i];
            mandatory_footprint_count+=t.mandatory_stack_count;
            mandatory_types.push_back(i);
        }
    }
    PalletPackingResult evaluate_mandatory_group(const PalletGroup& part_type_set) {
        packing_evaluator.check_deadline();
        if(part_type_set.empty()||int(part_type_set.size())>instance_data.max_part_types_per_pallet||mandatory_footprint_area(part_type_set)>pallet_area)return {};
        return packing_evaluator.evaluate_mandatory_loading(part_type_set,seed);
    }
    void validate_mandatory_assignment(const MPLHHSolution& solution) const {
        if(!solution.witness.feasible||solution.pallet_assignment.size()!=solution.witness.pallets.size())throw std::runtime_error("Invalid RR-BF mandatory witness");
        PalletGroup assigned_mandatory_types;
        for(std::size_t i=0;i<solution.pallet_assignment.size();++i){
            const PalletGroup& b=solution.pallet_assignment[i];
            if(b.empty()||int(b.size())>instance_data.max_part_types_per_pallet)throw std::runtime_error("RR-BF type capacity violation");
            packing_evaluator.validate_pallet_layout(pallet::canonical_part_type_set(b),solution.witness.pallets[i]);
            assigned_mandatory_types.insert(assigned_mandatory_types.end(),b.begin(),b.end());
        }
        std::sort(assigned_mandatory_types.begin(),assigned_mandatory_types.end());
        if(assigned_mandatory_types!=mandatory_types)throw std::runtime_error("RR-BF mandatory ownership or coverage violation");
    }
    MPLHHSolution construct_single_type_fallback() {
        MPLHHSolution solution;solution.witness.feasible=true;
        for(int k:mandatory_types){auto e=evaluate_mandatory_group({k});if(!e.feasible)return {};solution.pallet_assignment.push_back({k});solution.witness.pallets.push_back(std::move(e));}
        return solution;
    }
    MPLHHSolution construct_rr_bf_assignment(const MPLHHSolution& fallback) {
        if(mandatory_types.empty())return fallback;
        const int n=static_cast<int>(std::max(ceil_div(total_mandatory_area,pallet_area),ceil_div(static_cast<Area>(mandatory_types.size()),instance_data.max_part_types_per_pallet)));
        MPLHHSolution solution;solution.pallet_assignment.resize(n);solution.witness.pallets.resize(n);solution.witness.feasible=true;
        PalletGroup order=mandatory_types;
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return mandatory_area_by_type[a]>mandatory_area_by_type[b];});
        auto assign_part_type=[&](int k,int j) {
            PalletGroup group=solution.pallet_assignment[j];group.push_back(k);std::sort(group.begin(),group.end());
            auto witness=evaluate_mandatory_group(group);
            if(!witness.feasible)return false;
            solution.pallet_assignment[j]=std::move(group);solution.witness.pallets[j]=std::move(witness);return true;
        };
        int at=0;
        for(;at<int(order.size());++at)if(!assign_part_type(order[at],at%n))break;
        for(;at<int(order.size());++at) {
            packing_evaluator.check_deadline();
            const int k=order[at];
            std::vector<int> pallets(solution.pallet_assignment.size());std::iota(pallets.begin(),pallets.end(),0);
            std::stable_sort(pallets.begin(),pallets.end(),[&](int a,int b){return mandatory_footprint_area(solution.pallet_assignment[a])>mandatory_footprint_area(solution.pallet_assignment[b]);});
            bool found=false;
            for(int b:pallets)if(assign_part_type(k,b)){found=true;break;}
            if(!found){
                auto w=evaluate_mandatory_group({k});if(!w.feasible)return fallback;
                solution.pallet_assignment.push_back({k});solution.witness.pallets.push_back(std::move(w));
            }
        }
        for(int i=int(solution.pallet_assignment.size())-1;i>=0;--i)if(solution.pallet_assignment[i].empty()){
            solution.pallet_assignment.erase(solution.pallet_assignment.begin()+i);solution.witness.pallets.erase(solution.witness.pallets.begin()+i);
        }
        return solution;
    }
};
}
