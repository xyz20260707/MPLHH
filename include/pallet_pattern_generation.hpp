#pragma once
#include "packing_evaluation.hpp"

namespace pallet_patterns {
struct PatternGenerationMetrics {
    int groups=0, skyline_checks=0, axis_fallbacks=0, geometry_hits=0, improvements=0;
    int prefix_bound_checks=0, prefix_bound_rejects=0, static_bound_checks=0, static_bound_rejects=0;
    int skipped_existing_groups=0;
    int retried_groups=0, upgraded_groups=0, retry_skyline_checks=0;
    bool retry_completed=false;
    double retry_seconds=0;
    bool completed=false;
};

class PalletPatternGenerator {
    using VerifiedGeometry=std::vector<EvaluatedFootprintBlock>;
    const pallet::LoadingInstance& data;
    pallet::IntegratedPackingEvaluator& evaluator;
    std::uint64_t seed;
    PatternGenerationMetrics& stats;
    std::vector<int> shape_by_part_type;
    std::size_t shape_count=0;

    std::map<std::vector<int>,std::optional<VerifiedGeometry>> geometry_cache;
    std::map<std::vector<int>,bool> minimum_group_infeasibility_cache;
    pallet::LoadingInstance transposed_instance;
    std::optional<pallet::IntegratedPackingEvaluator> transposed_evaluator;
    std::vector<pallet::PalletGroup> existing_groups_to_improve;

    const std::optional<VerifiedGeometry>& find_verified_geometry(const pallet::PalletGroup& group,const std::vector<int>& optional_counts,
                                          const std::vector<int>& footprint_counts_by_shape) {
        auto known=geometry_cache.find(footprint_counts_by_shape);
        if(known!=geometry_cache.end()) {
            ++stats.geometry_hits;
            return known->second;
        }
        const auto packing_seed=seed+static_cast<std::uint64_t>(++stats.skyline_checks);
        auto layout=evaluator.evaluate_fixed_optional_counts(group,optional_counts,packing_seed);
        if(!layout.feasible&&data.pallet_width!=data.pallet_length&&!evaluator.has_certified_infeasible_optional_counts(group,optional_counts)) {
            if(!transposed_evaluator) {
                transposed_evaluator.emplace(transposed_instance);
                transposed_evaluator->config=evaluator.config;
                transposed_evaluator->start=evaluator.start;
                transposed_evaluator->phase_deadline_seconds=evaluator.phase_deadline_seconds;
            }
            ++stats.axis_fallbacks;
            layout=transposed_evaluator->evaluate_fixed_optional_counts(group,optional_counts,packing_seed);
            if(layout.feasible)for(auto& r:layout.placed_rects) {
                std::swap(r.x,r.y);
                std::swap(r.w,r.h);
            }
        }
        std::optional<VerifiedGeometry> geometry;
        if(layout.feasible)geometry=std::move(layout.placed_rects);
        return geometry_cache.emplace(footprint_counts_by_shape,std::move(geometry)).first->second;
    }

    PalletPackingResult assign_type_labels(const VerifiedGeometry& geometry,const pallet::PalletGroup& group,
                  const std::vector<int>& optional_counts,long long optional_value) const {
        PalletPackingResult result;
        result.feasible=true;
        result.optional_value=optional_value;
        result.loaded_mandatory_count_by_part_type.assign(data.part_types.size(),0);
        result.loaded_optional_count_by_part_type=optional_counts;
        std::vector<std::vector<std::pair<int,int>>> stacks(shape_count);
        for(int t:group) {
            result.loaded_mandatory_count_by_part_type[t]=data.part_types[t].mandatory_stack_count;
            for(int r=0;r<data.part_types[t].mandatory_stack_count+optional_counts[t];++r)stacks[shape_by_part_type[t]].emplace_back(t,r);
        }
        for(const auto& position:geometry) {
            auto& compatible=stacks[shape_by_part_type[position.part_type_index]];
            const auto [t,r]=compatible.back();
            compatible.pop_back();
            auto rectangle=position;
            rectangle.part_type_index=t;
            const int mandatory_footprints=data.part_types[t].mandatory_stack_count;
            rectangle.is_optional=r>=mandatory_footprints;
            rectangle.footprint_ids.clear();
            result.placed_rects.push_back(std::move(rectangle));
        }
        evaluator.validate_pallet_layout(group,result);
        return result;
    }

    void optimize_optional_counts(const pallet::PalletGroup& group,std::map<pallet::PalletGroup,PalletPackingResult>& pattern_pool,long long pallet_area) {
        const auto count=group.size();
        std::vector<long long> footprint_areas;
        std::vector<int> footprint_counts_by_shape(shape_count),optional_counts(data.part_types.size());
        std::vector<std::vector<int>> optional_count_choices(count);
        std::vector<long long> remaining_optional_value_bound(count+1);
        long long remaining_area=pallet_area;
        for(int t:group) {
            const auto& part_type=data.part_types[t];
            const long long size=1LL*part_type.w*part_type.l;
            footprint_areas.push_back(size);
            remaining_area-=size*part_type.mandatory_stack_count;
            footprint_counts_by_shape[shape_by_part_type[t]]+=part_type.mandatory_stack_count;
        }
        if(remaining_area<0)return;
        for(std::size_t i=count;i-->0;) {
            const auto& part_type=data.part_types[group[i]];
            const int upper=static_cast<int>(std::min<long long>(part_type.candidate_optional_stack_count,remaining_area/footprint_areas[i]));
            auto& values=optional_count_choices[i];
            for(int r=part_type.mandatory_stack_count>0?0:1;r<=upper;++r)values.push_back(r);
            if(values.empty())return;
            std::stable_sort(values.begin(),values.end(),[&](int a,int b){
                return optional_value_at_count(part_type,a)>optional_value_at_count(part_type,b);
            });
            remaining_optional_value_bound[i]=checked_add_int64(remaining_optional_value_bound[i+1],optional_value_at_count(part_type,values.front()));
        }
        auto best_pattern=pattern_pool.find(group);
        const bool existing=best_pattern!=pattern_pool.end();
        bool tried=false,upgraded=false;
        const auto visit=[&](const auto& self,std::size_t i,long long remaining_area,long long optional_value)->void {
            evaluator.check_deadline();
            if(best_pattern!=pattern_pool.end()&&checked_add_int64(optional_value,remaining_optional_value_bound[i])<=best_pattern->second.optional_value)return;
            if(i==count) {
                if(existing&&!tried)++stats.retried_groups;
                tried=true;
                const auto& geometry=find_verified_geometry(group,optional_counts,footprint_counts_by_shape);
                if(!geometry)return;
                auto layout=assign_type_labels(*geometry,group,optional_counts,optional_value);
                best_pattern=pattern_pool.insert_or_assign(group,std::move(layout)).first;
                ++stats.improvements;
                if(existing&&!upgraded)++stats.upgraded_groups;
                upgraded=true;
                return;
            }
            const int t=group[i];
            for(int r:optional_count_choices[i]) {
                const long long used=r*footprint_areas[i];
                if(used>remaining_area)continue;
                optional_counts[t]=r;
                footprint_counts_by_shape[shape_by_part_type[t]]+=r;
                self(self,i+1,remaining_area-used,checked_add_int64(optional_value,optional_value_at_count(data.part_types[t],r)));
                footprint_counts_by_shape[shape_by_part_type[t]]-=r;
            }
        };
        visit(visit,0,remaining_area,0);
    }

    bool reject_minimum_group(const pallet::PalletGroup& group) {
        std::vector<int> signature(shape_count);
        for(int t:group)signature[shape_by_part_type[t]]+=std::max(1,data.part_types[t].mandatory_stack_count);
        const auto found=minimum_group_infeasibility_cache.find(signature);
        if(found!=minimum_group_infeasibility_cache.end())return found->second;
        ++stats.static_bound_checks;
        std::vector<StackFootprint> mandatory_footprints;
        for(int t:group) {
            const auto& part_type=data.part_types[t];
            StackFootprint rectangle{};
            rectangle.length=part_type.w;
            rectangle.width=part_type.l;
            rectangle.shorter_side=std::min(part_type.w,part_type.l);
            for(int r=0;r<std::max(1,part_type.mandatory_stack_count);++r)mandatory_footprints.push_back(rectangle);
        }
        std::string reason;
        const bool rejected=mandatory_loading_bounds_certify_infeasibility(mandatory_footprints,data.pallet_width,data.pallet_length,&reason)
                            &&reason!="lower bound preprocessing exception";
        minimum_group_infeasibility_cache.emplace(std::move(signature),rejected);
        return rejected;
    }

public:
    PalletPatternGenerator(const pallet::LoadingInstance& input,pallet::IntegratedPackingEvaluator& packing_evaluator_input,std::uint64_t base_seed,
                    PatternGenerationMetrics& metrics)
        :data(input),evaluator(packing_evaluator_input),seed(base_seed),stats(metrics),transposed_instance(input) {
        std::swap(transposed_instance.pallet_width,transposed_instance.pallet_length);
        std::map<std::pair<int,int>,int> ids;
        for(const auto& part_type:data.part_types) {
            auto [it,inserted]=ids.emplace(std::minmax(part_type.w,part_type.l),static_cast<int>(ids.size()));
            shape_by_part_type.push_back(it->second);
        }
        shape_count=ids.size();
    }

    void generate_and_improve_pool(std::map<pallet::PalletGroup,PalletPackingResult>& pattern_pool,std::size_t limit) {
        generate_patterns(pattern_pool,limit);
        improve_existing_patterns(pattern_pool);
    }

private:
    void generate_patterns(std::map<pallet::PalletGroup,PalletPackingResult>& pattern_pool,std::size_t limit) {
        if(pattern_pool.size()>=limit)return;
        for(const auto& item:pattern_pool) {
            evaluator.check_deadline();
            std::vector<int> signature(shape_count);
            for(const auto& rectangle:item.second.placed_rects)++signature[shape_by_part_type[rectangle.part_type_index]];
            geometry_cache.try_emplace(std::move(signature),item.second.placed_rects);
        }
        const long long pallet_area=1LL*data.pallet_width*data.pallet_length;
        pallet::PalletGroup group;
        const auto visit=[&](const auto& self,int first,long long remaining_area,bool has_mandatory_type)->void {
            evaluator.check_deadline();
            if(int(group.size())==data.max_part_types_per_pallet)return;
            for(int t=first;t<int(data.part_types.size())&&pattern_pool.size()<limit;++t) {
                const auto& part_type=data.part_types[t];
                if(!part_type.mandatory_stack_count&&!part_type.candidate_optional_stack_count)continue;
                const long long used=1LL*part_type.w*part_type.l*std::max(1,part_type.mandatory_stack_count);
                if(used>remaining_area)continue;
                ++stats.prefix_bound_checks;
                if(!evaluator.permits_part_type_insertion(group,t)) {
                    ++stats.prefix_bound_rejects;
                    continue;
                }
                group.push_back(t);
                if(reject_minimum_group(group)) {
                    ++stats.static_bound_rejects;
                    group.pop_back();
                    continue;
                }
                const bool contains_mandatory_type=has_mandatory_type||part_type.mandatory_stack_count>0;
                if(contains_mandatory_type) {
                    if(pattern_pool.find(group)!=pattern_pool.end()) {

                        ++stats.skipped_existing_groups;
                        existing_groups_to_improve.push_back(group);
                    } else {
                        ++stats.groups;
                        optimize_optional_counts(group,pattern_pool,pallet_area);
                    }
                }
                if(pattern_pool.size()<limit)self(self,t+1,remaining_area-used,contains_mandatory_type);
                group.pop_back();
            }
        };
        visit(visit,0,pallet_area,false);
        stats.completed=pattern_pool.size()<limit;
    }

    void improve_existing_patterns(std::map<pallet::PalletGroup,PalletPackingResult>& pattern_pool) {
        const auto start=std::chrono::steady_clock::now();
        const int earlier_checks=stats.skyline_checks;
        const auto pallet_area=1LL*data.pallet_width*data.pallet_length;
        try {
            for(const auto& group:existing_groups_to_improve) {
                evaluator.check_deadline();
                if(pallet::pallet_optional_value_upper_bound(data,group)<=pattern_pool.at(group).optional_value)continue;
                optimize_optional_counts(group,pattern_pool,pallet_area);
            }
            stats.retry_completed=true;
        } catch(const MPLHHDeadline&) {}
        stats.retry_skyline_checks=stats.skyline_checks-earlier_checks;
        stats.retry_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    }

};
}
