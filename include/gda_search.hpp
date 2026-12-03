#pragma once

#include "assignment_search.hpp"
#include <tuple>

namespace mplhh {
struct GDAPartialAssignment {
    MandatoryPalletAssignmentList pallets;
    PalletGroup unassigned_types;
    long long unassigned_mandatory_area=0;
};

template<class RNG> class GDAAssignmentSearch {
    PalletAssignmentSearch<RNG>& assignment_search;
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    RNG& rng;

    static constexpr int sampled_neighbor_count=10;
    static constexpr int squeeze_min_pallet_count=6;

    int used_pallet_count(const GDAPartialAssignment& partial_assignment) const {
        return static_cast<int>(std::count_if(partial_assignment.pallets.begin(),partial_assignment.pallets.end(),
            [](const auto& mandatory_pallet){return !mandatory_pallet.group.empty();}));
    }

    GDAPartialAssignment construct_greedy_assignment(int target_pallet_count,const PalletGroup& order,int first_fit_prefix_length) {
        GDAPartialAssignment partial_assignment{MandatoryPalletAssignmentList(target_pallet_count),order,0};
        for(int placed=0;!partial_assignment.unassigned_types.empty();++placed) {
            packing_evaluator.check_deadline();
            int best_pallet=-1, best_type_position=-1;
            std::tuple<int,long long,long long,int> best_rank;
            const bool follow_order=placed<first_fit_prefix_length;
            bool seen_empty=false;
            for(int b=0;b<target_pallet_count;++b) {
                auto& mandatory_pallet=partial_assignment.pallets[b];
                if(mandatory_pallet.group.empty()) {
                    if(seen_empty)continue;
                    seen_empty=true;
                }
                int selected=-1, count=0;
                for(int i=0;i<int(partial_assignment.unassigned_types.size());++i) {
                    const int part_type=partial_assignment.unassigned_types[i];
                    if(!assignment_search.fits_mandatory_group(mandatory_pallet,part_type))continue;
                    if(selected<0||(!follow_order&&
                       assignment_search.mandatory_area_by_type[part_type]>assignment_search.mandatory_area_by_type[partial_assignment.unassigned_types[selected]]))
                        selected=i;
                    if(++count==2&&follow_order)break;
                }
                if(selected<0)continue;
                const int only_fit=count==1?0:1;
                const long long remaining=assignment_search.pallet_area-mandatory_pallet.mandatory_area-
                    assignment_search.mandatory_area_by_type[partial_assignment.unassigned_types[selected]];
                const auto rank=follow_order?std::make_tuple(selected,static_cast<long long>(only_fit),remaining,b)
                    :std::make_tuple(only_fit,remaining,static_cast<long long>(selected),b);
                if(best_pallet<0||rank<best_rank){best_rank=rank;best_pallet=b;best_type_position=selected;}
            }
            if(best_pallet<0)break;
            assignment_search.assign_part_type(partial_assignment.pallets[best_pallet],partial_assignment.unassigned_types[best_type_position]);
            partial_assignment.unassigned_types.erase(partial_assignment.unassigned_types.begin()+best_type_position);
        }
        for(int part_type:partial_assignment.unassigned_types)partial_assignment.unassigned_mandatory_area+=assignment_search.mandatory_area_by_type[part_type];
        return partial_assignment;
    }

    GDAPartialAssignment squeeze_assignment(const GDAPartialAssignment& partial_assignment,int a,int b,long long iterations) {
        ++trace.gda_squeezes;
        PalletGroup items=partial_assignment.unassigned_types;
        items.insert(items.end(),partial_assignment.pallets[a].group.begin(),partial_assignment.pallets[a].group.end());
        if(b!=a)items.insert(items.end(),partial_assignment.pallets[b].group.begin(),partial_assignment.pallets[b].group.end());
        const auto limit=std::min(iterations,static_cast<long long>(items.size()));
        auto local=tabu_assignment_search(a==b?1:2,std::move(items),limit);
        auto combined=partial_assignment;
        combined.pallets[a]=std::move(local.pallets[0]);
        if(b!=a)combined.pallets[b]=std::move(local.pallets[1]);
        combined.unassigned_types=std::move(local.unassigned_types);
        combined.unassigned_mandatory_area=local.unassigned_mandatory_area;
        return combined;
    }

    GDAPartialAssignment force_complete_assignment(GDAPartialAssignment partial_assignment,long long iterations) {
        bool improved;
        do {
            improved=false;
            for(int a=0;a<int(partial_assignment.pallets.size());++a) {
                for(int b=0;b<=a;++b) {
                    if(partial_assignment.pallets[a].group.empty()||partial_assignment.pallets[b].group.empty())continue;
                    auto candidate=squeeze_assignment(partial_assignment,a,b,iterations);
                    if(candidate.unassigned_types.empty())return candidate;
                    if(candidate.unassigned_mandatory_area<partial_assignment.unassigned_mandatory_area) {
                        partial_assignment=std::move(candidate);
                        improved=true;
                    }
                }
            }
        } while(improved);
        return partial_assignment;
    }

    GDAPartialAssignment tabu_assignment_search(int target_pallet_count,PalletGroup items,long long iterations,bool fixed_pallet_count=false) {
        const int n=static_cast<int>(items.size());
        std::sort(items.begin(),items.end(),[&](int a,int b){
            if(assignment_search.mandatory_area_by_type[a]!=assignment_search.mandatory_area_by_type[b])
                return assignment_search.mandatory_area_by_type[a]>assignment_search.mandatory_area_by_type[b];
            return a<b;
        });
        GDAPartialAssignment incumbent;
        incumbent.unassigned_mandatory_area=LLONG_MAX;
        const auto complete=[&](const GDAPartialAssignment& partial_assignment) {
            if(!partial_assignment.unassigned_types.empty())return false;
            if(!fixed_pallet_count)return true;
            ++trace.gda_fixed_complete;
            assignment_search.evaluate_assignment_candidate(partial_assignment.pallets);
            return false;
        };
        const std::set<int> cutoffs{0,n/2,n};
        for(int first_fit_prefix_length:cutoffs) {
            auto order=items;
            auto local_best=construct_greedy_assignment(target_pallet_count,order,first_fit_prefix_length);
            if(complete(local_best))return local_best;
            std::map<std::pair<int,int>,long long> tabu;
            std::vector<std::pair<int,int>> choices;
            for(long long round=0;round<iterations;++round) {
                packing_evaluator.check_deadline();
                choices.clear();
                for(int i=0;i<n;++i) {
                    packing_evaluator.check_deadline();
                    for(int j=i+1;j<n;++j) {
                        const auto found=tabu.find(std::minmax(order[i],order[j]));
                        if(found==tabu.end()||found->second<=round)choices.emplace_back(i,j);
                    }
                }
                if(choices.empty())break;
                long long best_unassigned_area=LLONG_MAX;
                std::pair<int,int> selected{};
                const int count=std::min(sampled_neighbor_count,static_cast<int>(choices.size()));
                for(int i=0;i<count;++i) {
                    std::swap(choices[i],choices[i+rng.randrange(static_cast<int>(choices.size())-i)]);
                    const auto [a,b]=choices[i];
                    std::swap(order[a],order[b]);
                    ++trace.gda_exchanges;
                    ++packing_evaluator.stats.candidates;
                    auto candidate=construct_greedy_assignment(target_pallet_count,order,first_fit_prefix_length);
                    if(complete(candidate))return candidate;
                    std::swap(order[a],order[b]);
                    if(candidate.unassigned_mandatory_area<best_unassigned_area) {
                        best_unassigned_area=candidate.unassigned_mandatory_area;
                        selected={a,b};
                    }
                    if(candidate.unassigned_mandatory_area<local_best.unassigned_mandatory_area)
                        local_best=std::move(candidate);
                }
                const auto [a,b]=selected;
                tabu[std::minmax(order[a],order[b])]=round+3LL*n+1;
                std::swap(order[a],order[b]);
            }
            if(!local_best.unassigned_types.empty()&&used_pallet_count(local_best)>=squeeze_min_pallet_count) {
                local_best=force_complete_assignment(std::move(local_best),iterations);
                if(complete(local_best))return local_best;
            }
            if(local_best.unassigned_mandatory_area<incumbent.unassigned_mandatory_area)incumbent=std::move(local_best);
        }
        return incumbent;
    }

    void reduce_pallet_count(GDAPartialAssignment partial_assignment,long long iterations,int pallet_count_lower_bound) {
        for(int i=int(partial_assignment.pallets.size())-1;i>=0&&used_pallet_count(partial_assignment)>pallet_count_lower_bound;--i) {
            packing_evaluator.check_deadline();
            if(partial_assignment.pallets[i].group.empty())continue;
            auto trial=partial_assignment;
            trial.unassigned_types=std::move(trial.pallets[i].group);
            trial.unassigned_mandatory_area=trial.pallets[i].mandatory_area;
            trial.pallets[i]={};
            for(int j=0;j<int(trial.pallets.size());++j) {
                if(trial.pallets[j].group.empty())continue;
                auto candidate=squeeze_assignment(trial,j,j,iterations);
                if(candidate.unassigned_mandatory_area<trial.unassigned_mandatory_area)trial=std::move(candidate);
                if(trial.unassigned_types.empty()) {
                    assignment_search.evaluate_assignment_candidate(trial.pallets);
                    partial_assignment=std::move(trial);
                    break;
                }
            }
        }
    }

public:
    GDAAssignmentSearch(PalletAssignmentSearch<RNG>& search,pallet::IntegratedPackingEvaluator& evaluator,RNG& random_generator)
        :assignment_search(search),packing_evaluator(evaluator),rng(random_generator){}

    void run(const MPLHHSolution& incumbent) {
        const auto ceil_div=[](long long a,long long b){return a/b+(a%b!=0);};
        long long total_mandatory_area=0;
        for(int part_type:assignment_search.mandatory_types)total_mandatory_area=checked_add_int64(total_mandatory_area,assignment_search.mandatory_area_by_type[part_type]);
        const int bound=static_cast<int>(std::max(ceil_div(total_mandatory_area,assignment_search.pallet_area),
            ceil_div(assignment_search.mandatory_types.size(),assignment_search.data.max_part_types_per_pallet)));
        for(long long iterations=1;;iterations=std::min(iterations*2,LLONG_MAX/4)) {
            packing_evaluator.check_deadline();
            if(int(incumbent.pallet_assignment.size())==bound) {
                ++trace.gda_fixed_rounds;

                const bool unique=bound==1||bound==static_cast<int>(assignment_search.mandatory_types.size());
                tabu_assignment_search(bound,assignment_search.mandatory_types,unique?0:iterations,true);
                if(unique)return;
                continue;
            }
            int low=bound, high=static_cast<int>(incumbent.pallet_assignment.size())-1;
            while(low<=high) {
                packing_evaluator.check_deadline();
                const int target_pallet_count=low+(high-low)/2;
                ++trace.gda_targets;
                check_skyline_stop();
                auto partial_assignment=tabu_assignment_search(target_pallet_count,assignment_search.mandatory_types,iterations);
                if(partial_assignment.unassigned_types.empty()) {
                    assignment_search.evaluate_assignment_candidate(partial_assignment.pallets);
                    reduce_pallet_count(std::move(partial_assignment),iterations,bound);
                    high=static_cast<int>(incumbent.pallet_assignment.size())-1;
                } else low=target_pallet_count+1;
            }
            ++trace.gda_rounds;
        }
    }
};

template<class RNG> void search_assignments_gda(const pallet::LoadingInstance& data,pallet::IntegratedPackingEvaluator& packing_evaluator,RNG& rng,
                                     std::uint64_t seed,const MPLHHSolution& incumbent,CandidateEvaluation<RNG>& candidate_evaluation) {
    PalletAssignmentSearch<RNG> assignment_search(data,packing_evaluator,seed,incumbent,candidate_evaluation);
    GDAAssignmentSearch<RNG>(assignment_search,packing_evaluator,rng).run(incumbent);
}
}
