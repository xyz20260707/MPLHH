#pragma once
#include "skyline.hpp"
#include "loading_bounds.hpp"
#include <chrono>
#include "search_config.hpp"

namespace pallet {
using PalletGroup=std::vector<int>;
using PalletAssignment=std::vector<PalletGroup>;
struct LoadingInstance {
    int pallet_width=0,pallet_length=0,max_part_types_per_pallet=0;
    std::vector<std::string> part_type_ids;
    std::vector<PartTypeData> part_types;
};
inline PalletGroup canonical_part_type_set(PalletGroup part_type_set) {std::sort(part_type_set.begin(),part_type_set.end());part_type_set.erase(std::unique(part_type_set.begin(),part_type_set.end()),part_type_set.end());return part_type_set;}
inline bool is_part_type_subset(const PalletGroup& subset,const PalletGroup& superset) {return std::includes(superset.begin(),superset.end(),subset.begin(),subset.end());}
inline long long mandatory_footprint_area(const PartTypeData& part_type_data) {return 1LL*part_type_data.w*part_type_data.l*part_type_data.mandatory_stack_count;}
inline long long pallet_optional_value_upper_bound(const LoadingInstance& instance_data,const PalletGroup& part_type_set) {return optional_value_upper_bound(instance_data.part_types,part_type_set);}
inline bool lexicographically_better(int pallet_count,long long optional_value,int incumbent_pallet_count,long long incumbent_optional_value) {return pallet_count<incumbent_pallet_count || (pallet_count==incumbent_pallet_count && optional_value>incumbent_optional_value);}
struct IndexedNogoodPool {
    std::vector<PalletGroup> sets;
    std::map<int,std::vector<std::size_t>> index;
    bool matches(const PalletGroup& key) const {
        std::set<std::size_t> candidates;
        for(int t:key){auto it=index.find(t);if(it!=index.end())candidates.insert(it->second.begin(),it->second.end());}
        for(auto i:candidates)if(is_part_type_subset(sets[i],key))return true;
        return false;
    }
    void insert(PalletGroup key) {
        key=canonical_part_type_set(std::move(key));if(key.empty()||matches(key))return;
        sets.erase(std::remove_if(sets.begin(),sets.end(),[&](const PalletGroup& b){return is_part_type_subset(key,b);}),sets.end());
        sets.push_back(std::move(key));std::sort(sets.begin(),sets.end());index.clear();
        for(std::size_t i=0;i<sets.size();++i)for(int t:sets[i])index[t].push_back(i);
    }
};
struct PackingEvaluationStats {
    long long candidates=0,accepted=0,count_rejected=0,bound_rejected=0,cache_hits=0,normal_skyline_calls=0,deep_skyline_calls=0,nogood_hits=0,dff_checks=0,dff_rejected=0;
    long long feedback_trials=0,feedback_steps=0,feedback_successes=0,mandatory_calls=0,optional_count_trials=0,certified_infeasible_optional_count_targets=0;
};
struct PackingWitness {bool feasible=false;long long total_optional_value=0;std::vector<PalletPackingResult> pallets;};
class IntegratedPackingEvaluator {
    const LoadingInstance& instance_data;
    std::vector<mplhh::dff_capacity_bounds::DffCapacityProfile> dff_profiles;
    struct CachedLayout {PalletPackingResult value;std::uint64_t used=0;bool mandatory_only=false;};
    std::map<PalletGroup,CachedLayout> verified_layout_cache;
    std::map<PalletGroup,PalletPackingResult> mandatory_layout_cache;
    std::map<PalletGroup,std::set<std::vector<int>>> certified_optional_count_targets;
    std::uint64_t layout_cache_tick=0;
    bool exceeds_dff_capacity(const PalletGroup& part_type_set,const mplhh::dff_capacity_bounds::DffCapacityProfile& profile) const {
        std::int64_t sum=0;
        for(int t:part_type_set){auto demand=profile.transformed_demand_by_part_type.at(t);if(demand>profile.capacity-sum)return true;sum+=demand;}
        return false;
    }
    bool reject_by_dff_bounds(PalletGroup part_type_set) {
        check_deadline();++stats.dff_checks;
        for(const auto& profile:dff_profiles)if(exceeds_dff_capacity(part_type_set,profile)){
            ++stats.dff_rejected;part_type_set=canonical_part_type_set(std::move(part_type_set));
            for(std::size_t i=0;i<part_type_set.size()&&part_type_set.size()>1;){PalletGroup trial=part_type_set;trial.erase(trial.begin()+i);if(exceeds_dff_capacity(trial,profile))part_type_set=std::move(trial);else ++i;}
            nogoods.insert(std::move(part_type_set));return true;
        }
        return false;
    }
    bool certify_mandatory_infeasibility(const PalletGroup& part_type_set) {
        auto data=build_pallet_packing_data(instance_data.part_types,part_type_set);std::string infeasibility_reason;
        return mandatory_loading_bounds_certify_infeasibility(data.mandatory_footprints,instance_data.pallet_width,instance_data.pallet_length,&infeasibility_reason) && infeasibility_reason!="lower bound preprocessing exception";
    }
    void learn_nogood(PalletGroup part_type_set) {
        part_type_set.erase(std::remove_if(part_type_set.begin(),part_type_set.end(),[&](int t){return instance_data.part_types[t].mandatory_stack_count==0;}),part_type_set.end());
        nogoods.insert(part_type_set);
        for(std::size_t i=0;i<part_type_set.size()&&part_type_set.size()>1;){PalletGroup trial=part_type_set;trial.erase(trial.begin()+i);if(certify_mandatory_infeasibility(trial)){part_type_set=std::move(trial);nogoods.insert(part_type_set);i=0;}else ++i;}
    }
    static std::uint64_t seed_for(const PalletGroup& key,std::uint64_t base_seed) {
        auto group_seed=base_seed+0x9e3779b97f4a7c15ULL;
        for(int t:key){group_seed^=std::uint64_t(t+1)+0x9e3779b97f4a7c15ULL+(group_seed<<6)+(group_seed>>2);}return group_seed;
    }
public:
    PackingEvaluationStats stats;
    MPLHHConfig config;
    std::chrono::steady_clock::time_point start=std::chrono::steady_clock::now();
    double phase_deadline_seconds=0;
    std::map<int,long long> destruction_counts;
    void check_deadline() const {if(phase_deadline_seconds>0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>=phase_deadline_seconds)throw MPLHHDeadline{};}
    IndexedNogoodPool nogoods;
    explicit IntegratedPackingEvaluator(const LoadingInstance& input):instance_data(input){
        mplhh::dff_capacity_bounds::MandatoryFootprintsByPartType rectangles;
        for(int t=0;t<int(instance_data.part_types.size());++t){rectangles.part_type_indices.push_back(t);auto& rs=rectangles.mandatory_footprints_by_part_type[t];for(int k=0;k<instance_data.part_types[t].mandatory_stack_count;++k)rs.emplace_back(instance_data.part_types[t].w,instance_data.part_types[t].l);}
        dff_profiles=mplhh::dff_capacity_bounds::build_fixed_dff_profiles(instance_data.pallet_width,instance_data.pallet_length,rectangles);
    }
    std::size_t dff_profile_count() const {return dff_profiles.size();}
    template<class Visitor>
    void visit_verified_cached_layouts(Visitor&& visit) const {
        for(const auto& [group,entry]:verified_layout_cache)visit(group,entry.value);
    }
    void expand_compound_blocks(const PalletGroup& part_type_set,PalletPackingResult& packing_result,const std::vector<PartTypeData>* source_types=nullptr) const {
        auto data=build_pallet_packing_data(source_types?*source_types:instance_data.part_types,part_type_set);std::vector<EvaluatedFootprintBlock> atomic;std::set<int> seen_ids;
        std::vector<int> ranks(instance_data.part_types.size());
        for(const auto& block:packing_result.placed_rects){
            if(block.footprint_ids.empty())throw std::runtime_error("Missing compound IDs");
            bool done=false;
            for(int axis=0;axis<2&&!done;++axis){std::vector<EvaluatedFootprintBlock> trial;int cursor=0;bool valid=true;
                for(int id:block.footprint_ids){if(id<=0||id>=int(data.part_type_by_footprint.size())||seen_ids.count(id)){valid=false;break;}int t=data.part_type_by_footprint[id];const auto& s=instance_data.part_types[t];int common=axis?block.h:block.w;int extent=s.w==common?s.l:(s.l==common?s.w:-1);if(extent<0){valid=false;break;}
                    EvaluatedFootprintBlock r;r.part_type_index=t;r.x=block.x+(axis?cursor:0);r.y=block.y+(axis?0:cursor);r.w=axis?extent:common;r.h=axis?common:extent;r.footprint_ids={id};trial.push_back(r);cursor+=extent;
                }
                if(valid&&cursor==(axis?block.w:block.h)){for(auto& r:trial){int rank=ranks[r.part_type_index]++;r.is_optional=rank>=packing_result.loaded_mandatory_count_by_part_type[r.part_type_index];seen_ids.insert(r.footprint_ids[0]);atomic.push_back(std::move(r));}done=true;}
            }
            if(!done)throw std::runtime_error("Cannot expand returned compound strip using its original IDs");
        }
        packing_result.placed_rects=std::move(atomic);
    }
    void project_best_optional_counts(const PalletGroup& part_type_set,PalletPackingResult& packing_result) const {

        auto limits=packing_result.loaded_optional_count_by_part_type;std::vector<int> seen(instance_data.part_types.size());
        long long optional_value=0;
        for(int t:part_type_set){limits[t]=best_optional_count_within_limit(instance_data.part_types[t],limits[t]);optional_value=checked_add_int64(optional_value,optional_value_at_count(instance_data.part_types[t],limits[t]));}
        auto& ps=packing_result.placed_rects;
        ps.erase(std::remove_if(ps.begin(),ps.end(),[&](EvaluatedFootprintBlock& p){
            if(!p.is_optional)return false;
            int rank=seen[p.part_type_index]++;
            if(rank>=limits[p.part_type_index])return true;
            return false;
        }),ps.end());
        if(optional_value!=packing_result.optional_value)throw std::runtime_error("Skyline optional value projection mismatch");
        packing_result.loaded_optional_count_by_part_type=std::move(limits);
    }
    bool permits_part_type_insertion(PalletGroup part_type_set,int incoming_part_type) {
        if(std::find(part_type_set.begin(),part_type_set.end(),incoming_part_type)!=part_type_set.end()||int(part_type_set.size())>=instance_data.max_part_types_per_pallet)return false;
        long long used=mandatory_footprint_area(instance_data.part_types[incoming_part_type]);for(int t:part_type_set)used+=mandatory_footprint_area(instance_data.part_types[t]);
        if(used>1LL*instance_data.pallet_width*instance_data.pallet_length)return false;
        part_type_set.push_back(incoming_part_type);if(reject_by_dff_bounds(part_type_set))return false;return !nogoods.matches(canonical_part_type_set(std::move(part_type_set)));
    }
    void validate_pallet_layout(const PalletGroup& part_type_set,const PalletPackingResult& packing_result) const {
        if(!packing_result.feasible)throw std::runtime_error("Cannot validate infeasible witness");
        std::vector<int> mandatory_counts(instance_data.part_types.size()),optional_counts(instance_data.part_types.size());
        for(const auto& r:packing_result.placed_rects) {
            if(!std::binary_search(part_type_set.begin(),part_type_set.end(),r.part_type_index))throw std::runtime_error("Witness type mismatch");
            const auto& t=instance_data.part_types[r.part_type_index];
            if(!((r.w==t.w&&r.h==t.l)||(r.w==t.l&&r.h==t.w)) || r.x<0 || r.y<0 || 1LL*r.x+r.w>instance_data.pallet_width || 1LL*r.y+r.h>instance_data.pallet_length)throw std::runtime_error("Invalid footprint geometry");
            (r.is_optional?optional_counts:mandatory_counts)[r.part_type_index]++;
        }
        for(std::size_t i=0;i<packing_result.placed_rects.size();++i)for(std::size_t j=i+1;j<packing_result.placed_rects.size();++j){const auto& a=packing_result.placed_rects[i];const auto& b=packing_result.placed_rects[j];if(std::min(a.x+a.w,b.x+b.w)>std::max(a.x,b.x)&&std::min(a.y+a.h,b.y+b.h)>std::max(a.y,b.y))throw std::runtime_error("Footprints overlap");}
        long long optional_value=0;
        for(int t:part_type_set){if(mandatory_counts[t]!=instance_data.part_types[t].mandatory_stack_count||optional_counts[t]>instance_data.part_types[t].candidate_optional_stack_count)throw std::runtime_error("Demand count mismatch");optional_value=checked_add_int64(optional_value,optional_value_at_count(instance_data.part_types[t],optional_counts[t]));if(packing_result.loaded_mandatory_count_by_part_type[t]!=mandatory_counts[t]||packing_result.loaded_optional_count_by_part_type[t]!=optional_counts[t])throw std::runtime_error("Witness count mismatch");}
        if(optional_value!=packing_result.optional_value)throw std::runtime_error("Witness optional value mismatch");
    }
    PalletPackingResult retain_verified_layout(PalletGroup part_type_set,const PalletPackingResult& packing_result) {
        part_type_set=canonical_part_type_set(std::move(part_type_set));validate_pallet_layout(part_type_set,packing_result);auto found=verified_layout_cache.find(part_type_set);
        if(found!=verified_layout_cache.end()&&found->second.value.optional_value>=packing_result.optional_value)return found->second.value;
        if(found==verified_layout_cache.end()&&verified_layout_cache.size()>=std::size_t(config.cache_entry_limit)){auto victim=std::min_element(verified_layout_cache.begin(),verified_layout_cache.end(),[](const auto& left_entry,const auto& right_entry){return left_entry.second.used<right_entry.second.used;});verified_layout_cache.erase(victim);}
        verified_layout_cache[part_type_set]={packing_result,++layout_cache_tick};return packing_result;
    }
    void retain_mandatory_layout(const PalletGroup& part_type_set,const PalletPackingResult& layout) {
        if(verified_layout_cache.find(part_type_set)!=verified_layout_cache.end())return;
        retain_verified_layout(part_type_set,layout);
        verified_layout_cache.at(part_type_set).mandatory_only=true;
    }
    PalletPackingResult evaluate_mandatory_loading(PalletGroup part_type_set,std::uint64_t seed,bool allow_optional_layout_cache=true) {
        check_deadline();part_type_set=canonical_part_type_set(std::move(part_type_set));
        if(allow_optional_layout_cache){auto full=verified_layout_cache.find(part_type_set);if(full!=verified_layout_cache.end())return full->second.value;}
        auto known=mandatory_layout_cache.find(part_type_set);if(known!=mandatory_layout_cache.end())return known->second;
        if(nogoods.matches(part_type_set)||reject_by_dff_bounds(part_type_set))return {};
        auto types=instance_data.part_types;for(auto& t:types){t.candidate_optional_stack_count=0;t.cumulative_optional_values={0};}
        PythonCompatibleRng rng(std::to_string(seed_for(part_type_set,seed)));++stats.mandatory_calls;
        auto packing_result=evaluate_mandatory_skyline(types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.normal_mutation_limit,config.footprint_order_swap_ratio,rng);
        if(!packing_result.feasible&&packing_result.static_lb_infeasible){learn_nogood(part_type_set);return packing_result;}
        if(!packing_result.feasible){PackingEvaluationOptions options;options.run_static_precheck=false;PythonCompatibleRng deep(std::to_string(seed_for(part_type_set,seed^0xe7037ed1a0b428dbULL)));++stats.mandatory_calls;packing_result=evaluate_mandatory_skyline(types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.deep_mutation_limit,config.footprint_order_swap_ratio,deep,options);}
        if(packing_result.feasible){expand_compound_blocks(part_type_set,packing_result,&types);validate_pallet_layout(part_type_set,packing_result);if(mandatory_layout_cache.size()>=std::size_t(config.cache_entry_limit))mandatory_layout_cache.erase(mandatory_layout_cache.begin());mandatory_layout_cache[part_type_set]=packing_result;}
        return packing_result;
    }
    bool has_certified_infeasible_optional_counts(PalletGroup part_type_set,const std::vector<int>& optional_counts) const {
        auto it=certified_optional_count_targets.find(canonical_part_type_set(std::move(part_type_set)));return it!=certified_optional_count_targets.end()&&it->second.count(optional_counts);
    }
    PalletPackingResult evaluate_fixed_optional_counts(PalletGroup part_type_set,const std::vector<int>& optional_counts,std::uint64_t seed) {
        check_deadline();part_type_set=canonical_part_type_set(std::move(part_type_set));if(optional_counts.size()!=instance_data.part_types.size())throw std::runtime_error("Invalid target count-vector size");
        auto types=instance_data.part_types;long long fixed_footprint_area=0;
        for(int t=0;t<int(types.size());++t){bool active=std::binary_search(part_type_set.begin(),part_type_set.end(),t);if(optional_counts[t]<0||optional_counts[t]>types[t].candidate_optional_stack_count||(!active&&optional_counts[t]))throw std::runtime_error("Invalid target count");if(optional_counts[t]>INT_MAX-types[t].mandatory_stack_count)throw std::runtime_error("Target quantity overflow");types[t].mandatory_stack_count+=optional_counts[t];types[t].candidate_optional_stack_count=0;types[t].cumulative_optional_values={0};if(active){long long each=1LL*types[t].w*types[t].l;if(types[t].mandatory_stack_count>0&&each>(LLONG_MAX-fixed_footprint_area)/types[t].mandatory_stack_count)throw std::runtime_error("Target area overflow");fixed_footprint_area+=each*types[t].mandatory_stack_count;}}
        if(has_certified_infeasible_optional_counts(part_type_set,optional_counts))return {};
        ++stats.optional_count_trials;
        auto certify=[&](){if(certified_optional_count_targets[part_type_set].insert(optional_counts).second)++stats.certified_infeasible_optional_count_targets;};
        if(fixed_footprint_area>1LL*instance_data.pallet_width*instance_data.pallet_length){certify();return {};}
        PythonCompatibleRng rng(std::to_string(seed_for(part_type_set,seed)));auto packing_result=evaluate_mandatory_skyline(types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.normal_mutation_limit,config.footprint_order_swap_ratio,rng);
        if(!packing_result.feasible&&packing_result.static_lb_infeasible){certify();return packing_result;}
        if(!packing_result.feasible){PackingEvaluationOptions options;options.run_static_precheck=false;PythonCompatibleRng deep(std::to_string(seed_for(part_type_set,seed^0x8ebc6af09c88c6e3ULL)));packing_result=evaluate_mandatory_skyline(types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.deep_mutation_limit,config.footprint_order_swap_ratio,deep,options);}
        if(!packing_result.feasible)return packing_result;
        for(int t:part_type_set)if(packing_result.loaded_mandatory_count_by_part_type[t]!=types[t].mandatory_stack_count||packing_result.loaded_optional_count_by_part_type[t])throw std::runtime_error("Fixed target not fully loaded");
        expand_compound_blocks(part_type_set,packing_result,&types);std::vector<int> ranks(types.size());packing_result.optional_value=0;
        for(int t:part_type_set){packing_result.loaded_mandatory_count_by_part_type[t]=instance_data.part_types[t].mandatory_stack_count;packing_result.loaded_optional_count_by_part_type[t]=optional_counts[t];packing_result.optional_value=checked_add_int64(packing_result.optional_value,optional_value_at_count(instance_data.part_types[t],optional_counts[t]));}
        for(auto& r:packing_result.placed_rects){int rank=ranks[r.part_type_index]++;r.is_optional=rank>=instance_data.part_types[r.part_type_index].mandatory_stack_count;}
        validate_pallet_layout(part_type_set,packing_result);return packing_result;
    }
    PalletPackingResult evaluate_pallet(PalletGroup part_type_set,std::uint64_t seed,bool cached_only=false) {
        if(!cached_only)check_deadline();part_type_set=canonical_part_type_set(std::move(part_type_set));
        auto found=verified_layout_cache.find(part_type_set);
        if(found!=verified_layout_cache.end()){
            found->second.used=++layout_cache_tick;++stats.cache_hits;
            if(cached_only||found->second.value.optional_value>=pallet_optional_value_upper_bound(instance_data,part_type_set))return found->second.value;
        }
        if(cached_only)return {};
        if(nogoods.matches(part_type_set)){++stats.nogood_hits;PalletPackingResult packing_result;packing_result.static_lb_infeasible=true;return packing_result;}
        if(reject_by_dff_bounds(part_type_set)){PalletPackingResult packing_result;packing_result.static_lb_infeasible=true;return packing_result;}
        PackingEvaluationOptions options;options.run_static_precheck=found==verified_layout_cache.end();
        PythonCompatibleRng rng(std::to_string(seed_for(part_type_set,seed)));++stats.normal_skyline_calls;
        auto packing_result=evaluate_integrated_skyline_packing(instance_data.part_types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.normal_mutation_limit,config.footprint_order_swap_ratio,rng,options);
        if(!packing_result.feasible && packing_result.static_lb_infeasible){learn_nogood(part_type_set);return packing_result;}

        if(!packing_result.feasible && found!=verified_layout_cache.end()&&!found->second.mandatory_only)return found->second.value;
        if(!packing_result.feasible){PythonCompatibleRng deep(std::to_string(seed_for(part_type_set,seed^0xd1b54a32d192ed03ULL)));options.run_static_precheck=false;++stats.deep_skyline_calls;packing_result=evaluate_integrated_skyline_packing(instance_data.part_types,part_type_set,instance_data.pallet_width,instance_data.pallet_length,config.deep_mutation_limit,config.footprint_order_swap_ratio,deep,options);}
        if(!packing_result.feasible&&found!=verified_layout_cache.end())return found->second.value;
        if(packing_result.feasible){expand_compound_blocks(part_type_set,packing_result);project_best_optional_counts(part_type_set,packing_result);validate_pallet_layout(part_type_set,packing_result);if(found!=verified_layout_cache.end()&&found->second.value.optional_value>=packing_result.optional_value){found->second.mandatory_only=false;return found->second.value;}
            if(found==verified_layout_cache.end()&&verified_layout_cache.size()>=std::size_t(config.cache_entry_limit)){auto victim=std::min_element(verified_layout_cache.begin(),verified_layout_cache.end(),[](const auto& left_entry,const auto& right_entry){return left_entry.second.used<right_entry.second.used;});verified_layout_cache.erase(victim);}
            verified_layout_cache[part_type_set]={packing_result,++layout_cache_tick};
        }
        return packing_result;
    }
    PackingWitness evaluate_assignment(const PalletAssignment& pallet_assignment,std::uint64_t seed,bool cached_only=false,
                 const std::vector<PalletPackingResult>* mandatory_layouts=nullptr) {
        if(mandatory_layouts&&mandatory_layouts->size()!=pallet_assignment.size())
            throw std::logic_error("Primary layouts do not match the number of pallets");
        PackingWitness packing_witness;packing_witness.feasible=true;std::vector<int> seen(instance_data.part_types.size());
        for(const auto& part_type_set:pallet_assignment){bool mandatory=false;if(part_type_set.empty()||int(part_type_set.size())>instance_data.max_part_types_per_pallet)return {};
            for(int t:part_type_set){if(t<0||t>=int(instance_data.part_types.size())||seen[t]++)return {};mandatory|=instance_data.part_types[t].mandatory_stack_count>0;}if(!mandatory)return {};
            if(mandatory_layouts)retain_mandatory_layout(canonical_part_type_set(part_type_set),(*mandatory_layouts)[packing_witness.pallets.size()]);
            auto packing_result=evaluate_pallet(part_type_set,seed,cached_only);if(!packing_result.feasible)return {};packing_witness.total_optional_value+=packing_result.optional_value;packing_witness.pallets.push_back(std::move(packing_result));}
        for(std::size_t t=0;t<seen.size();++t)if(instance_data.part_types[t].mandatory_stack_count>0&&!seen[t])return {};
        return packing_witness;
    }
};
inline void normalize_mandatory_assignment(PalletAssignment& pallet_assignment,const LoadingInstance& instance_data) {pallet_assignment.erase(std::remove_if(pallet_assignment.begin(),pallet_assignment.end(),[&](const PalletGroup& part_type_set){return std::none_of(part_type_set.begin(),part_type_set.end(),[&](int t){return instance_data.part_types[t].mandatory_stack_count>0;});}),pallet_assignment.end());}
template<class RNG> inline void shuffle(std::vector<int>& v,RNG& rng) {for(int i=int(v.size())-1;i>0;--i)std::swap(v[i],v[rng.randrange(i+1)]);}
template<class RNG> inline bool complete_type_assignment(PalletAssignment& pallet_assignment,const LoadingInstance& instance_data,IntegratedPackingEvaluator& packing_evaluator,int assignment_completion_mode,RNG& rng,bool allow_new_pallet) {
    packing_evaluator.check_deadline();normalize_mandatory_assignment(pallet_assignment,instance_data);std::vector<int> seen(instance_data.part_types.size()),pending;
    for(const auto& b:pallet_assignment)for(int t:b)seen[t]=1;
    for(int t=0;t<int(instance_data.part_types.size());++t)if(instance_data.part_types[t].mandatory_stack_count>0&&!seen[t])pending.push_back(t);
    shuffle(pending,rng);
    for(int t:pending){packing_evaluator.check_deadline();std::vector<int> eligible;for(int b=0;b<int(pallet_assignment.size());++b)if(packing_evaluator.permits_part_type_insertion(pallet_assignment[b],t))eligible.push_back(b);
        int chosen=-1;if(!eligible.empty()){chosen=eligible.front();if(assignment_completion_mode==1){auto used=[&](int b){long long a=0;for(int x:pallet_assignment[b])a+=mandatory_footprint_area(instance_data.part_types[x]);return a;};for(int b:eligible)if(used(b)>used(chosen))chosen=b;}else if(assignment_completion_mode==2)chosen=eligible[rng.randrange(int(eligible.size()))];}
        if(chosen<0){if(!allow_new_pallet||!packing_evaluator.permits_part_type_insertion({},t))return false;pallet_assignment.push_back({t});}else pallet_assignment[chosen].push_back(t);
    }
    std::fill(seen.begin(),seen.end(),0);for(const auto& b:pallet_assignment)for(int t:b)seen[t]=1;
    pending.clear();for(int t=0;t<int(instance_data.part_types.size());++t)if(!seen[t]&&instance_data.part_types[t].mandatory_stack_count==0&&instance_data.part_types[t].candidate_optional_stack_count>0)pending.push_back(t);shuffle(pending,rng);
    for(int t:pending)for(auto& b:pallet_assignment)if(packing_evaluator.permits_part_type_insertion(b,t)){b.push_back(t);break;}
    return true;
}
struct LoadingTraceEvent {double elapsed_seconds;std::string phase;int pallet_count;long long optional_demand_value;};
struct MPLHHSolution {PalletAssignment pallet_assignment;PackingWitness witness;std::vector<std::pair<int,long long>> trace;std::vector<LoadingTraceEvent> time_trace;};
inline void record_loading_event(MPLHHSolution& solution,const IntegratedPackingEvaluator& evaluator,const std::string& phase) {
    if(evaluator.config.record_time_trace&&solution.witness.feasible)
        solution.time_trace.push_back({std::chrono::duration<double>(std::chrono::steady_clock::now()-evaluator.start).count(),phase,int(solution.pallet_assignment.size()),solution.witness.total_optional_value});
}
inline void record_solution_objective(MPLHHSolution& solution,const IntegratedPackingEvaluator& evaluator,const std::string& phase) {
    solution.trace.push_back({int(solution.pallet_assignment.size()),solution.witness.total_optional_value});
    record_loading_event(solution,evaluator,phase);
}
inline bool repair_packing_feedback(PalletAssignment& source_assignment,const LoadingInstance& instance_data,IntegratedPackingEvaluator& packing_evaluator,int incumbent_pallet_count,std::uint64_t seed,bool allow_singleton_pallet=true) {
    if(!packing_evaluator.config.enable_packing_feedback_repair)return false;
    PalletAssignment pallet_assignment=source_assignment;normalize_mandatory_assignment(pallet_assignment,instance_data);if(int(pallet_assignment.size())>incumbent_pallet_count)return false;
    auto find_failed_pallets=[&](const PalletAssignment& candidate_assignment){packing_evaluator.check_deadline();std::vector<int> failed_pallets;for(int b=0;b<int(candidate_assignment.size());++b)if(!packing_evaluator.evaluate_mandatory_loading(candidate_assignment[b],seed).feasible)failed_pallets.push_back(b);return failed_pallets;};
    auto failed_pallets=find_failed_pallets(pallet_assignment);
    struct RepairCandidate {PalletAssignment pallet_assignment;std::vector<int> failed_pallets;};
    while(!failed_pallets.empty()){
        std::vector<int> failed_mandatory_types;for(int b:failed_pallets)for(int t:pallet_assignment[b])if(instance_data.part_types[t].mandatory_stack_count>0)failed_mandatory_types.push_back(t);
        std::sort(failed_mandatory_types.begin(),failed_mandatory_types.end(),[&](int a,int b){return mandatory_footprint_area(instance_data.part_types[a])!=mandatory_footprint_area(instance_data.part_types[b])?mandatory_footprint_area(instance_data.part_types[a])>mandatory_footprint_area(instance_data.part_types[b]):a<b;});
        auto failed_type_pallet=[&](int t){for(int b:failed_pallets)if(std::find(pallet_assignment[b].begin(),pallet_assignment[b].end(),t)!=pallet_assignment[b].end())return b;return -1;};
        auto evaluate_repair_move=[&](PalletAssignment candidate_assignment)->std::optional<RepairCandidate>{packing_evaluator.check_deadline();normalize_mandatory_assignment(candidate_assignment,instance_data);if(int(candidate_assignment.size())>incumbent_pallet_count)return {};++packing_evaluator.stats.feedback_trials;auto f=find_failed_pallets(candidate_assignment);if(f.size()>=failed_pallets.size())return {};return RepairCandidate{std::move(candidate_assignment),std::move(f)};};
        auto relocate_type=[&]()->std::optional<RepairCandidate>{for(int t:failed_mandatory_types){int a=failed_type_pallet(t);for(int b=0;b<int(pallet_assignment.size());++b){if(a==b)continue;if(!packing_evaluator.permits_part_type_insertion(pallet_assignment[b],t))continue;PalletAssignment candidate_assignment=pallet_assignment;candidate_assignment[a].erase(std::find(candidate_assignment[a].begin(),candidate_assignment[a].end(),t));candidate_assignment[b].push_back(t);auto v=evaluate_repair_move(std::move(candidate_assignment));if(v)return v;}}return {};};
        auto exchange_types=[&]()->std::optional<RepairCandidate>{for(int t:failed_mandatory_types){int a=failed_type_pallet(t);for(int b=0;b<int(pallet_assignment.size());++b){if(a==b)continue;for(int u:pallet_assignment[b]){if(mandatory_footprint_area(instance_data.part_types[u])>=mandatory_footprint_area(instance_data.part_types[t]))continue;PalletGroup aa=pallet_assignment[a],bb=pallet_assignment[b];aa.erase(std::find(aa.begin(),aa.end(),t));bb.erase(std::find(bb.begin(),bb.end(),u));if(!packing_evaluator.permits_part_type_insertion(aa,u)||!packing_evaluator.permits_part_type_insertion(bb,t))continue;aa.push_back(u);bb.push_back(t);PalletAssignment candidate_assignment=pallet_assignment;candidate_assignment[a]=std::move(aa);candidate_assignment[b]=std::move(bb);auto v=evaluate_repair_move(std::move(candidate_assignment));if(v)return v;}}}return {};};
        auto move_to_singleton_pallet=[&]()->std::optional<RepairCandidate>{if(!allow_singleton_pallet)return {};for(int t:failed_mandatory_types){int a=failed_type_pallet(t);if(pallet_assignment[a].size()<=1||!packing_evaluator.permits_part_type_insertion({},t))continue;PalletAssignment candidate_assignment=pallet_assignment;candidate_assignment[a].erase(std::find(candidate_assignment[a].begin(),candidate_assignment[a].end(),t));candidate_assignment.push_back({t});auto v=evaluate_repair_move(std::move(candidate_assignment));if(v)return v;}return {};};
        auto selected_move=relocate_type();auto other=exchange_types();if(other&&(!selected_move||other->failed_pallets.size()<selected_move->failed_pallets.size()||(other->failed_pallets.size()==selected_move->failed_pallets.size()&&other->pallet_assignment.size()<selected_move->pallet_assignment.size())))selected_move=std::move(other);
        if(!selected_move)selected_move=move_to_singleton_pallet();if(!selected_move)break;pallet_assignment=std::move(selected_move->pallet_assignment);failed_pallets=std::move(selected_move->failed_pallets);++packing_evaluator.stats.feedback_steps;
    }
    if(!failed_pallets.empty())return false;
    source_assignment=std::move(pallet_assignment);++packing_evaluator.stats.feedback_successes;return true;
}
}
