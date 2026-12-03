#pragma once
#include "solver.hpp"
#include <deque>

namespace mplhh {

template<class RNG> class LNSAssignmentSearch {
    using Area=long long;
    const pallet::LoadingInstance& data;
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    RNG& rng;
    std::uint64_t seed;
    const Area pallet_area;
    std::vector<Area> mandatory_area_by_type;
    Area area_quantum, total_mandatory_area=0, mandatory_footprint_count=0;
    int mandatory_part_type_count=0;
    static constexpr int reassignment_failure_limit=10, complement_iteration_period=31;
    std::map<PalletGroup,int> reassignment_failures;
    std::map<PalletGroup,bool> checked_pallet_groups;

    static Area ceil_div(Area x,Area y) {return x/y+(x%y!=0);}
    static long double square(Area x) {return static_cast<long double>(x)*x;}
    Area mandatory_footprint_area(const PalletGroup& b) const {
        Area sum=0;
        for(int k:b)sum+=mandatory_area_by_type[k];
        return sum;
    }
    static PalletGroup without(const PalletGroup& items,const PalletGroup& removed) {
        PalletGroup left;
        std::set_difference(items.begin(),items.end(),removed.begin(),removed.end(),std::back_inserter(left));
        return left;
    }
    static void insert(PalletGroup& b,int k) {b.insert(std::lower_bound(b.begin(),b.end(),k),k);}

    bool fits_mandatory_group(const PalletGroup& b) {
        if(b.empty()||b.size()>static_cast<std::size_t>(data.max_part_types_per_pallet)||mandatory_footprint_area(b)>pallet_area)return false;
        const auto [entry,fresh]=checked_pallet_groups.try_emplace(b,false);
        if(fresh)entry->second=packing_evaluator.evaluate_pallet(b,seed).feasible;
        return entry->second;
    }

    std::vector<int> pallets_by_mandatory_area(const PalletAssignment& pallet_assignment) const {
        std::vector<int> pallet_indices(pallet_assignment.size());
        std::iota(pallet_indices.begin(),pallet_indices.end(),0);
        std::stable_sort(pallet_indices.begin(),pallet_indices.end(),[&](int a,int b){return mandatory_footprint_area(pallet_assignment[a])>mandatory_footprint_area(pallet_assignment[b]);});
        return pallet_indices;
    }

    PalletAssignment insertion_neighborhood(PalletAssignment pallet_assignment) {
        const auto pallet_indices=pallets_by_mandatory_area(pallet_assignment);
        const int source=pallet_indices[pallet_indices.size()-1-rng.randrange(2)];
        auto& from=pallet_assignment[source];
        std::deque<int> pending(from.begin(),from.end());
        while(!pending.empty()) {
            packing_evaluator.check_deadline();
            const int part_type=pending.front();
            pending.pop_front();
            for(int j:pallet_indices) {
                if(j==source)continue;
                auto to=pallet_assignment[j];
                insert(to,part_type);
                auto remaining=without(from,{part_type});
                if(fits_mandatory_group(to)) {
                    pallet_assignment[j]=std::move(to);
                    from=std::move(remaining);
                    break;
                }
                bool swapped=false;
                for(int other:pallet_assignment[j]) {
                    if(mandatory_area_by_type[other]>=mandatory_area_by_type[part_type])continue;
                    auto replacement=without(to,{other});
                    if(!fits_mandatory_group(replacement))continue;
                    auto new_source=remaining;
                    insert(new_source,other);
                    if(!fits_mandatory_group(new_source))continue;
                    pallet_assignment[j]=std::move(replacement);
                    from=std::move(new_source);
                    pending.push_back(other);
                    swapped=true;
                    break;
                }
                if(swapped)break;
            }
        }
        if(from.empty())pallet_assignment.erase(pallet_assignment.begin()+source);
        return pallet_assignment;
    }

    std::vector<PalletGroup> candidate_pallet_groups(PalletGroup items,Area lower,Area upper,int min_types,int destroyed,
                                const PalletGroup* inherited=nullptr) {
        const int cardinality=std::min(data.max_part_types_per_pallet,static_cast<int>(items.size()));
        lower=ceil_div(std::max<Area>(1,lower),area_quantum);
        upper=std::min(upper,pallet_area)/area_quantum;
        if(lower>upper||min_types>cardinality)return {};
        pallet::shuffle(items,rng);
        using Totals=std::vector<std::vector<Area>>;
        std::vector<Totals> suffix(items.size()+1,Totals(cardinality+1));
        suffix.back()[0]={0};
        for(int i=static_cast<int>(items.size())-1;i>=0;--i) {
            packing_evaluator.check_deadline();
            suffix[i][0]={0};
            const Area w=mandatory_area_by_type[items[i]]/area_quantum;
            for(int k=1;k<=cardinality;++k) {
                std::vector<Area> take;
                for(Area a:suffix[i+1][k-1]) {
                    if(a>upper-w)break;
                    take.push_back(a+w);
                }
                const auto& skip=suffix[i+1][k];
                std::set_union(skip.begin(),skip.end(),take.begin(),take.end(),std::back_inserter(suffix[i][k]));
            }
        }
        std::vector<PalletGroup> result;
        const int limit=std::max(1,100/destroyed);
        Area step=ceil_div(upper-lower+1,limit);
        for(int intervals=limit;intervals>0&&lower<=upper;--intervals) {
            packing_evaluator.check_deadline();
            const Area span=std::min(step,upper-lower+1);
            const Area cap=upper-std::min(span-1,static_cast<Area>(rng.random()*span));
            Area target=0;
            for(int k=min_types;k<=cardinality;++k) {
                const auto& sums=suffix[0][k];
                const auto it=std::upper_bound(sums.begin(),sums.end(),cap);
                if(it!=sums.begin())target=std::max(target,*std::prev(it));
            }
            if(target<lower)break;
            PalletGroup group;
            const auto recover=[&](auto&& self,std::size_t i,int count,Area left)->bool {
                const auto& sums=suffix[i][count];
                if(!std::binary_search(sums.begin(),sums.end(),left))return false;
                if(count==0) {
                    return !inherited||group.size()!=inherited->size()||
                        !std::all_of(group.begin(),group.end(),[&](int part_type){
                            return std::binary_search(inherited->begin(),inherited->end(),part_type);
                        });
                }
                const Area w=mandatory_area_by_type[items[i]]/area_quantum;
                if(left>=w) {
                    group.push_back(items[i]);
                    if(self(self,i+1,count-1,left-w))return true;
                    group.pop_back();
                }
                return self(self,i+1,count,left);
            };

            for(int k=min_types;k<=cardinality;++k)
                if(recover(recover,0,k,target)) {
                    result.push_back(pallet::canonical_part_type_set(std::move(group)));
                    break;
                }
            if(target>=upper-span+1) {
                upper-=span;
            } else {

                upper=target-1;
                if(intervals>1&&lower<=upper)step=ceil_div(upper-lower+1,intervals-1);
            }
        }
        return result;
    }

    static PalletGroup remove_pallets(PalletAssignment& pallet_assignment,std::vector<int> pallet_indices) {
        PalletGroup items;
        std::sort(pallet_indices.rbegin(),pallet_indices.rend());
        for(int i:pallet_indices) {
            items.insert(items.end(),pallet_assignment[i].begin(),pallet_assignment[i].end());
            pallet_assignment.erase(pallet_assignment.begin()+i);
        }
        std::sort(items.begin(),items.end());
        return items;
    }

    PalletAssignment reassignment_neighborhood(const PalletAssignment& current_assignment,std::vector<int> pallet_indices,Area lambda) {
        std::stable_sort(pallet_indices.begin(),pallet_indices.end(),[&](int a,int b){return mandatory_footprint_area(current_assignment[a])>mandatory_footprint_area(current_assignment[b]);});
        const int m=static_cast<int>(pallet_indices.size());
        PalletAssignment kept=current_assignment, groups;
        const auto items=remove_pallets(kept,pallet_indices);
        PalletAssignment original;
        for(int i:pallet_indices)original.push_back(current_assignment[i]);
        std::sort(original.begin(),original.end());
        const auto dfs=[&](auto&& self,const PalletGroup& left,int depth,bool inherited)->bool {
            packing_evaluator.check_deadline();
            if(left.empty()) {
                if(groups.size()!=original.size())return true;
                if(inherited)return false;
                auto partition=groups;
                std::sort(partition.begin(),partition.end());
                return partition!=original;
            }
            const int slots=m-depth;
            if(slots<=0)return false;
            const Area remaining=mandatory_footprint_area(left);
            if(ceil_div(remaining,pallet_area)>slots||ceil_div(left.size(),data.max_part_types_per_pallet)>slots)return false;
            const PalletGroup& old=current_assignment[pallet_indices[depth]];
            const Area old_area=mandatory_footprint_area(old);
            const Area lower=inherited?old_area:ceil_div(remaining,slots);
            const Area residual=ceil_div(remaining,pallet_area)==slots?remaining-Area(slots-1)*pallet_area:0;
            const int min_types=static_cast<int>(std::max<Area>(1,Area(left.size())-Area(slots-1)*data.max_part_types_per_pallet));
            Area upper=old_area+std::min(lambda,pallet_area-old_area);
            if(!groups.empty())upper=std::min(upper,mandatory_footprint_area(groups.back()));
            for(const auto& b:candidate_pallet_groups(left,std::max(lower,residual),upper,min_types,m,inherited?&old:nullptr)) {
                if(!fits_mandatory_group(b))continue;
                groups.push_back(b);
                if(self(self,without(left,b),depth+1,false))return true;
                groups.pop_back();
            }
            if(inherited) {
                groups.push_back(old);
                if(self(self,without(left,old),depth+1,true))return true;
                groups.pop_back();
            }
            return false;
        };
        if(!dfs(dfs,items,0,true))return {};
        kept.insert(kept.end(),groups.begin(),groups.end());
        return kept;
    }

    template<class Predicate> static Area first_true(Area lo,Area end,Predicate test) {
        while(lo<end) {
            const Area mid=lo+(end-lo)/2;
            if(test(mid))end=mid;
            else lo=mid+1;
        }
        return lo;
    }

    PalletAssignment complement_neighborhood(const PalletAssignment& current_assignment,std::vector<int> pallet_indices) {
        std::stable_sort(pallet_indices.begin(),pallet_indices.end(),[&](int a,int b){return mandatory_footprint_area(current_assignment[a])>mandatory_footprint_area(current_assignment[b]);});
        const Area a=mandatory_footprint_area(current_assignment[pallet_indices[0]]), b=mandatory_footprint_area(current_assignment[pallet_indices[1]]), c=mandatory_footprint_area(current_assignment[pallet_indices[2]]);
        const Area sum=a+b+c;
        const std::array<Area,3> original{a,b,c};
        PalletAssignment kept=current_assignment, groups;
        const PalletGroup items=remove_pallets(kept,pallet_indices);
        long double fixed=0;
        for(const auto& group:kept)fixed+=square(mandatory_footprint_area(group));
        const long double old=square(a)+square(b)+square(c);

        long double best_area_concentration=fixed+old;
        auto best_count=current_assignment.size();
        const auto improves=[&](long double local,std::size_t count){
            return (fixed+local)*best_count>best_area_concentration*(kept.size()+count);
        };
        const Area two_lower=std::max(ceil_div(sum,2),sum-pallet_area);
        const auto lower=first_true(ceil_div(sum,3),a+1,[&](Area x){
            const Area y=std::min(x,sum-x);
            return square(x)+square(y)+square(sum-x-y)>old;
        });
        const bool allow_two=ceil_div(items.size(),data.max_part_types_per_pallet)<=2&&two_lower<a;
        const Area first_lower=allow_two?std::min(lower,two_lower):lower;
        for(const auto& first:candidate_pallet_groups(items,first_lower,a,1,3)) {
            if(!fits_mandatory_group(first))continue;
            const auto left=without(items,first);
            const Area x=mandatory_footprint_area(first), rest=sum-x, upper=std::min(x,rest-1);
            if(allow_two&&x>=two_lower&&x<a) {
                const auto area_concentration=square(x)+square(rest);
                if(improves(area_concentration,2)&&fits_mandatory_group(left)) {
                    best_area_concentration=fixed+area_concentration;
                    best_count=kept.size()+2;
                    groups={first,left};
                }
            }
            if(x<lower)continue;
            const Area low=first_true(ceil_div(rest,2),upper+1,[&](Area y){
                return square(x)+square(y)+square(rest-y)>old;
            });
            for(const auto& second:candidate_pallet_groups(left,low,upper,1,3)) {
                packing_evaluator.check_deadline();
                const PalletGroup third=without(left,second);
                const Area y=mandatory_footprint_area(second),z=rest-y;
                if(z<=0||z>y||std::array<Area,3>{x,y,z}>=original)continue;
                const auto area_concentration=square(x)+square(y)+square(z);
                if(!improves(area_concentration,3)||!fits_mandatory_group(second)||!fits_mandatory_group(third))continue;
                best_area_concentration=fixed+area_concentration;
                best_count=kept.size()+3;
                groups={first,second,third};
            }
        }
        if(groups.empty())return {};
        kept.insert(kept.end(),groups.begin(),groups.end());
        return kept;
    }

    PalletGroup mandatory_types_of(const PalletGroup& group) const {
        PalletGroup key;
        for(int k:group)if(data.part_types[k].mandatory_stack_count)key.push_back(k);
        return pallet::canonical_part_type_set(std::move(key));
    }

public:
    LNSAssignmentSearch(const pallet::LoadingInstance& instance_data,pallet::IntegratedPackingEvaluator& packing_evaluator_input,RNG& random_generator,std::uint64_t base_seed)
        :data(instance_data),packing_evaluator(packing_evaluator_input),rng(random_generator),seed(base_seed),pallet_area(1LL*instance_data.pallet_width*instance_data.pallet_length),mandatory_area_by_type(instance_data.part_types.size()),area_quantum(pallet_area) {
        for(std::size_t i=0;i<mandatory_area_by_type.size();++i) {
            if(!instance_data.part_types[i].mandatory_stack_count)continue;
            mandatory_area_by_type[i]=pallet::mandatory_footprint_area(instance_data.part_types[i]);
            area_quantum=std::gcd(area_quantum,mandatory_area_by_type[i]);
            total_mandatory_area+=mandatory_area_by_type[i];
            mandatory_footprint_count+=instance_data.part_types[i].mandatory_stack_count;
            ++mandatory_part_type_count;
        }
    }

    void run(const MPLHHSolution& incumbent,CandidateEvaluation<RNG>& candidate_evaluation) {
        if(incumbent.pallet_assignment.size()<2)return;
        const double density=double(mandatory_footprint_count)/(incumbent.pallet_assignment.size()-1);
        const int rho=static_cast<int>(std::clamp(std::floor(900/(density*density)),1.,30.));

        const Area lambda=total_mandatory_area/(mandatory_part_type_count*(incumbent.pallet_assignment.size()<=3?2LL:1LL));
        bool pending_insertion=false;
        for(long long it=0;it<packing_evaluator.config.assignment_iteration_limit&&incumbent.pallet_assignment.size()>1;++it) {
            packing_evaluator.check_deadline();
            checked_pallet_groups.clear();
            ++seed;
            const auto iteration=it+1;
            PalletAssignment current_assignment;
            std::map<PalletGroup,const PalletGroup*> previous;
            for(const auto& b:incumbent.pallet_assignment) {
                current_assignment.push_back(mandatory_types_of(b));
                previous.emplace(current_assignment.back(),&b);
            }
            auto evaluate_assignment_candidate=[&](PalletAssignment pallet_assignment) {
                if(pallet_assignment.empty()||pallet_assignment==current_assignment)return false;
                for(auto& b:pallet_assignment) {
                    const auto it=previous.find(b);
                    if(it!=previous.end())b=*it->second;
                }
                if(!candidate_evaluation.evaluate_candidate_assignment(std::move(pallet_assignment),0,false,iteration,                          true))return false;
                std::set<PalletGroup> present;
                for(const auto& b:incumbent.pallet_assignment)present.insert(mandatory_types_of(b));
                for(auto f=reassignment_failures.begin();f!=reassignment_failures.end();) {
                    if(!present.count(f->first))f=reassignment_failures.erase(f);
                    else ++f;
                }
                return true;
            };
            const bool insert_round=pending_insertion||iteration%(rho+1)==(density>=20?1:0);
            const int n=static_cast<int>(current_assignment.size());
            if(iteration%complement_iteration_period==0&&n>=3) {
                const auto order=pallets_by_mandatory_area(current_assignment);
                std::vector<int> low;
                for(int i=n/2;i<n;++i) {
                    const auto f=reassignment_failures.find(current_assignment[order[i]]);
                    if(f!=reassignment_failures.end()&&f->second>=reassignment_failure_limit)low.push_back(order[i]);
                }
                if(low.size()>=2) {
                    pallet::shuffle(low,rng);
                    const int high=order[rng.randrange((n+3)/4)];
                    ++trace.complement_calls;
                    ++packing_evaluator.stats.candidates;
                    ++packing_evaluator.destruction_counts[3];
                    evaluate_assignment_candidate(complement_neighborhood(current_assignment,{high,low[0],low[1]}));
                    pending_insertion=insert_round;
                    continue;
                }
            }
            if(insert_round) {
                ++trace.insertion_calls;
                ++packing_evaluator.stats.candidates;
                ++packing_evaluator.destruction_counts[1];
                evaluate_assignment_candidate(insertion_neighborhood(current_assignment));
                pending_insertion=false;
                continue;
            }
            const int m=std::min(n,std::max(n/5,3)-int(trace.reassignment_calls%2));
            std::vector<int> pallet_indices(n);
            std::iota(pallet_indices.begin(),pallet_indices.end(),0);
            pallet::shuffle(pallet_indices,rng);
            pallet_indices.resize(m);
            ++trace.reassignment_calls;
            ++packing_evaluator.stats.candidates;
            ++packing_evaluator.destruction_counts[m];
            if(!evaluate_assignment_candidate(reassignment_neighborhood(current_assignment,pallet_indices,lambda))) {
                for(int i:pallet_indices) {
                    auto& count=reassignment_failures[current_assignment[i]];
                    if(count<reassignment_failure_limit)++count;
                }
            }
        }
    }
};

template<class RNG> void search_assignments_lns(const pallet::LoadingInstance& instance_data,pallet::IntegratedPackingEvaluator& packing_evaluator,RNG& rng,
                                     std::uint64_t seed,const MPLHHSolution& incumbent,CandidateEvaluation<RNG>& candidate_evaluation) {
    LNSAssignmentSearch<RNG>(instance_data,packing_evaluator,rng,seed).run(incumbent,candidate_evaluation);
}
}
