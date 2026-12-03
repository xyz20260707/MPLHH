#include "solver.hpp"
#if defined(MPLHH_LNS)
#include "lns_search.hpp"
#elif defined(MPLHH_GDA)
#include "gda_search.hpp"
#elif defined(MPLHH_BRKGA)
#include "brkga_search.hpp"
#else
#error Select MPLHH_LNS, MPLHH_GDA or MPLHH_BRKGA.
#endif

#include <fstream>
#include <filesystem>

namespace {
#if defined(MPLHH_LNS)
constexpr const char* solver_mode="MPLHH-LNS";
constexpr const char* assignment_search_policy="wang_xu_yang";
#elif defined(MPLHH_GDA)
constexpr const char* solver_mode="MPLHH-GDA";
constexpr const char* assignment_search_policy="wei_goal_driven";
#elif defined(MPLHH_BRKGA)
constexpr const char* solver_mode="MPLHH-BRKGA";
constexpr const char* assignment_search_policy="goncalves_resende_brkga";
#endif

std::string json_quote(const std::string& text) {
    std::ostringstream out;
    out<<'"';
    for(unsigned char ch:text) {
        if(ch=='"'||ch=='\\')out<<'\\'<<char(ch);
        else if(ch<32)out<<"\\u"<<std::hex<<std::setw(4)<<std::setfill('0')<<int(ch)<<std::dec;
        else out<<char(ch);
    }
    out<<'"';
    return out.str();
}

long long checked_subtract_int64(long long a,long long b) {
    if((b>0 && a<LLONG_MIN+b)||(b<0 && a>LLONG_MAX+b))
        throw overflow_error("Optional value arithmetic overflow");
    return a-b;
}
struct InstanceInput {
    pallet::LoadingInstance input;
    std::string optional_value_input_mode;
    long long optional_value_baseline=0;
};

InstanceInput read_loading_instance(std::istream& in) {
    InstanceInput instance;
    auto& instance_data=instance.input;
    auto& input_value_mode=instance.optional_value_input_mode;
    std::string header, first_token;
    std::getline(in,header);
    std::istringstream prefix(header);
    prefix>>first_token;
    if(first_token=="TOTAL"||first_token=="MARGINAL") {
        input_value_mode=first_token;
        std::getline(prefix,header);
    }
    std::istringstream fields(header);
    std::vector<int> values;
    for(int value;fields>>value;)values.push_back(value);
    if(!fields.eof()||(values.size()!=4&&values.size()!=6))throw std::runtime_error("Invalid header");
    const int n=values[0];
    instance_data.pallet_width=values[1];
    instance_data.pallet_length=values[2];
    instance_data.max_part_types_per_pallet=values[3];
    if(n<0||instance_data.pallet_width<=0||instance_data.pallet_length<=0||instance_data.max_part_types_per_pallet<=0||(values.size()==6&&(values[4]<0||values[5]<=0)))
        throw std::runtime_error("Invalid header");

    std::set<std::string> ids;
    long long magnitude_budget=0;
    for(int i=0;i<n;++i) {
        std::string id;
        PartTypeData t;
        if(!(in>>id>>t.w>>t.l>>t.mandatory_stack_count>>t.candidate_optional_stack_count)||!ids.insert(id).second||
           t.w<=0||t.l<=0||t.mandatory_stack_count<0||t.candidate_optional_stack_count<0)
            throw std::runtime_error("Invalid type");
        if(input_value_mode=="TOTAL") {
            if(!(in>>t.optional_value_baseline))throw std::runtime_error("Missing V(0)");
            for(int r=1;r<=t.candidate_optional_stack_count;++r) {
                long long value;
                if(!(in>>value))throw std::runtime_error("Invalid total optional value");
                t.cumulative_optional_values.push_back(checked_subtract_int64(value,t.optional_value_baseline));
            }
        } else {
            std::vector<long long> marginal_optional_values;
            for(int r=0;r<t.candidate_optional_stack_count;++r) {
                long long value;
                if(!(in>>value)||(input_value_mode.empty()&&value<0))throw std::runtime_error("Invalid marginal optional value");
                marginal_optional_values.push_back(value);
            }
            if(input_value_mode.empty())std::sort(marginal_optional_values.rbegin(),marginal_optional_values.rend());
            for(auto value:marginal_optional_values)t.cumulative_optional_values.push_back(checked_add_int64(t.cumulative_optional_values.back(),value));
        }
        long long magnitude=0;
        for(auto value:t.cumulative_optional_values) {
            if(value==LLONG_MIN)throw std::runtime_error("Optional value magnitude too large");
            magnitude=std::max(magnitude,value<0?-value:value);
        }
        magnitude_budget=checked_add_int64(magnitude_budget,magnitude);
        if(magnitude_budget>LLONG_MAX/4)throw std::runtime_error("Optional value magnitude budget exceeded");
        instance.optional_value_baseline=checked_add_int64(instance.optional_value_baseline,t.optional_value_baseline);
        instance_data.part_type_ids.push_back(std::move(id));
        instance_data.part_types.push_back(std::move(t));
    }
    std::string extra;
    if(in>>extra)throw std::runtime_error("Unexpected input");
    return instance;
}

void write_solution_json(std::ostream& out,const InstanceInput& instance,const pallet::MPLHHSolution& result,
                  const pallet::IntegratedPackingEvaluator& evaluator,double runtime_seconds) {
    const auto& instance_data=instance.input;
    const auto& s=evaluator.stats;
    const auto& c=evaluator.config;
    const bool feasible=result.witness.feasible;
    const auto count=result.pallet_assignment.size();
    const auto optional_value=result.witness.total_optional_value;
    const char* stop_reason="no_feasible_initial_solution";
    if(feasible) {
        if(mplhh::trace.assignment_search_time_limit)stop_reason="time_limit";
        else if(result.pallet_assignment.empty())stop_reason="no_mandatory_demand";
#if defined(MPLHH_GDA)
        else stop_reason="unique_mandatory_partition";
#elif !defined(MPLHH_BRKGA)
        else stop_reason="iteration_limit";
#endif
    }
    out<<std::setprecision(17)<<"{\"method\":"<<json_quote(solver_mode)<<",\"feasible\":"<<(feasible?"true":"false")
       <<",\"pallet_count\":"<<count<<",\"optional_demand_value\":"<<optional_value<<",\"objective\":";
    if(feasible)out<<'['<<count<<','<<optional_value<<']';
    else out<<"null";
    out<<",\"runtime_seconds\":"<<runtime_seconds<<",\"stop_reason\":"<<json_quote(stop_reason)
       <<",\"validation_ok\":"<<(feasible?"true":"false")<<",\"pallets\":[";
    for(std::size_t b=0;b<count;++b) {
        if(b)out<<',';
        out<<'[';
        for(std::size_t i=0;i<result.pallet_assignment[b].size();++i) {
            if(i)out<<',';
            out<<json_quote(instance_data.part_type_ids[result.pallet_assignment[b][i]]);
        }
        out<<']';
    }
    out<<"],\"layout\":[";
    bool first=true;
    for(std::size_t b=0;b<result.witness.pallets.size();++b) {
        for(const auto& p:result.witness.pallets[b].placed_rects) {
            if(!first)out<<',';
            first=false;
            out<<"{\"pallet\":"<<b<<",\"part_type_id\":"<<json_quote(instance_data.part_type_ids[p.part_type_index])
               <<",\"optional\":"<<(p.is_optional?"true":"false")
               <<",\"x\":"<<p.x<<",\"y\":"<<p.y<<",\"width\":"<<p.w<<",\"length\":"<<p.h<<'}';
        }
    }
    out<<"],\"accepted_objectives\":[";
    for(std::size_t i=0;i<result.trace.size();++i) {
        if(i)out<<',';
        const auto [pallets,optional_value]=result.trace[i];
        out<<'['<<pallets<<','<<optional_value<<']';
    }
    out<<"],\"time_trace\":[";
    for(std::size_t i=0;i<result.time_trace.size();++i) {
        if(i)out<<',';
        const auto& event=result.time_trace[i];
        out<<"{\"elapsed_seconds\":"<<event.elapsed_seconds<<",\"phase\":"<<json_quote(event.phase)
           <<",\"pallet_count\":"<<event.pallet_count<<",\"optional_demand_value\":"<<event.optional_demand_value<<'}';
    }
    out<<"],\"statistics\":{\"candidates\":"<<s.candidates<<",\"accepted\":"<<s.accepted
       <<",\"count_rejected\":"<<s.count_rejected<<",\"bound_rejected\":"<<s.bound_rejected
       <<",\"cache_hits\":"<<s.cache_hits<<",\"normal_calls\":"<<s.normal_skyline_calls
       <<",\"deep_calls\":"<<s.deep_skyline_calls<<",\"nogood_hits\":"<<s.nogood_hits
       <<",\"nogoods\":"<<evaluator.nogoods.sets.size()<<'}'
       <<",\"optional_value_input_mode\":"<<json_quote(instance.optional_value_input_mode.empty()?"LEGACY_MARGINAL_SORTED":instance.optional_value_input_mode)
       <<",\"optional_value_baseline\":"<<instance.optional_value_baseline
       <<",\"total_optional_demand_value\":"<<checked_add_int64(instance.optional_value_baseline,optional_value)
       <<",\"assignment_search_policy\":"<<json_quote(assignment_search_policy)
       <<",\"enable_packing_feedback_repair\":"<<(c.enable_packing_feedback_repair?"true":"false")
       <<",\"destruction_counts\":{";
    first=true;
    for(const auto& [size,occurrences]:evaluator.destruction_counts) {
        if(!first)out<<',';
        first=false;
        out<<'"'<<size<<"\":"<<occurrences;
    }
    out<<"},\"dff_dimensions\":"<<evaluator.dff_profile_count()
       <<",\"dff_checks\":"<<s.dff_checks<<",\"dff_rejected\":"<<s.dff_rejected
       <<",\"feedback_trials\":"<<s.feedback_trials<<",\"feedback_steps\":"<<s.feedback_steps
       <<",\"feedback_successes\":"<<s.feedback_successes<<",\"mandatory_calls\":"<<s.mandatory_calls
       <<",\"optional_count_trials\":"<<s.optional_count_trials<<",\"certified_infeasible_optional_count_targets\":"<<s.certified_infeasible_optional_count_targets<<"}\n";
}

void write_metrics_json(std::ostream& out,const MPLHHConfig& config) {
    const auto& t=mplhh::trace;
    const auto& m=pallet_patterns::metrics;
    const auto& g=m.generation;
    out<<std::setprecision(17)<<"{\"method\":"<<json_quote(solver_mode)
       <<",\"enable_packing_feedback_repair\":"<<(config.enable_packing_feedback_repair?"true":"false")
       <<",\"initial_pallet_count\":"<<t.initial_pallet_count<<",\"initial_optional_demand_value\":"<<t.initial_optional_value
       <<",\"initial_seconds\":"<<t.initial_seconds<<",\"evaluated\":"<<t.evaluated
       <<",\"assignment_search_seconds\":"<<t.assignment_search_seconds<<",\"assignment_search_pallet_count\":"<<t.assignment_search_pallets
       <<",\"assignment_search_optional_demand_value\":"<<t.assignment_search_optional_value
       <<",\"assignment_search_time_limit\":"<<(t.assignment_search_time_limit?"true":"false")
       <<",\"accepted_fewer_pallets\":"<<t.accepted_fewer_pallets<<",\"accepted_higher_optional_demand_value\":"<<t.accepted_higher_optional_value
       <<",\"pattern_generation_time_fraction\":"<<config.pattern_generation_time_fraction
       <<",\"pallet_count_objective_time_fraction\":"<<config.pallet_count_objective_time_fraction
       <<",\"cached_layouts\":"<<m.cached_layouts<<",\"incumbent_patterns\":"<<m.incumbent_patterns
       <<",\"seeded_patterns\":"<<m.seeded_patterns<<",\"patterns\":"<<m.patterns
       <<",\"pattern_pool_limit\":"<<config.pattern_pool_limit
       <<",\"pool_limit_reached\":"<<(m.pool_limit_reached?"true":"false")
       <<",\"generated_groups\":"<<g.groups<<",\"skipped_existing_groups\":"<<g.skipped_existing_groups
       <<",\"retried_groups\":"<<g.retried_groups<<",\"upgraded_groups\":"<<g.upgraded_groups
       <<",\"skyline_checks\":"<<g.skyline_checks<<",\"axis_fallbacks\":"<<g.axis_fallbacks
       <<",\"geometry_cache_hits\":"<<g.geometry_hits<<",\"retry_skyline_checks\":"<<g.retry_skyline_checks
       <<",\"prefix_bound_checks\":"<<g.prefix_bound_checks<<",\"prefix_bound_rejects\":"<<g.prefix_bound_rejects
       <<",\"static_bound_checks\":"<<g.static_bound_checks<<",\"static_bound_rejects\":"<<g.static_bound_rejects
       <<",\"pattern_updates\":"<<g.improvements
       <<",\"generation_complete\":"<<(g.completed?"true":"false")
       <<",\"retry_completed\":"<<(g.retry_completed?"true":"false")
       <<",\"optional_demand_value_before\":"<<m.optional_value_before<<",\"optional_demand_value_gain\":"<<m.optional_value_gain
       <<",\"strengthening_seconds\":"<<m.strengthening_seconds<<",\"generation_seconds\":"<<m.generation_seconds
       <<",\"retry_seconds\":"<<g.retry_seconds<<",\"model_build_seconds\":"<<m.model_build_seconds
       <<",\"pallets_before_recombination\":"<<m.pallets_before
       <<",\"pallets_after_first_objective\":"<<m.pallets_after_first
       <<",\"pallet_time_limit\":"<<m.pallet_time_limit<<",\"optional_value_time_limit\":"<<m.optional_value_time_limit
       <<",\"pallet_solver_seconds\":"<<m.pallet_solver_seconds<<",\"optional_value_solver_seconds\":"<<m.optional_value_solver_seconds
       <<",\"pallet_status\":"<<m.pallet_status<<",\"pallet_solutions\":"<<m.pallet_solutions
       <<",\"pattern_status\":"<<m.optional_value_status<<",\"pattern_solutions\":"<<m.optional_value_solutions
       <<",\"lex_proven\":"<<((m.pallet_status==GRB_OPTIMAL&&m.optional_value_status==GRB_OPTIMAL)?"true":"false")
       <<",\"pallet_bound\":";
    if(m.pallet_bound)out<<*m.pallet_bound;
    else out<<"null";
    out<<",\"pattern_bound\":";
    if(m.optional_value_bound)out<<*m.optional_value_bound;
    else out<<"null";
#if defined(MPLHH_LNS)
    out<<",\"insertion_calls\":"<<t.insertion_calls<<",\"reassignment_calls\":"<<t.reassignment_calls
       <<",\"complement_calls\":"<<t.complement_calls;
#elif defined(MPLHH_GDA)
    out<<",\"gda_rounds\":"<<t.gda_rounds<<",\"gda_targets\":"<<t.gda_targets
       <<",\"gda_exchanges\":"<<t.gda_exchanges<<",\"gda_squeezes\":"<<t.gda_squeezes
       <<",\"gda_fixed_rounds\":"<<t.gda_fixed_rounds
       <<",\"gda_fixed_complete\":"<<t.gda_fixed_complete;
#elif defined(MPLHH_BRKGA)
    out<<",\"brkga_generations\":"<<t.brkga_generations<<",\"brkga_population\":"<<t.brkga_population
       <<",\"brkga_decoded\":"<<t.brkga_decoded;
#endif
    out<<"}\n";
}
}

int main(int argc,char** argv) {
    try {
        if(argc<2||argc>6||(argc==6&&std::string(argv[5])!="--trace"))throw std::runtime_error(std::string("Usage: ")+solver_mode+" INPUT.txt [OUTPUT.json] [SEED] [CONFIG.ini] [--trace]");
        std::ifstream input(argv[1]);
        if(!input)throw std::runtime_error("Cannot open input");
        const auto instance=read_loading_instance(input);
        MPLHHConfig config;
        config.load(argc>=5?argv[4]:(std::filesystem::path(argv[0]).parent_path()/"config"/"mplhh.ini").string());
        config.record_time_trace=argc==6;
        const std::string seed=argc>=4?argv[3]:config.seed;
        PythonCompatibleRng rng(seed);
        std::uint64_t base_seed=1469598103934665603ULL;
        for(unsigned char c:seed)base_seed=(base_seed^c)*1099511628211ULL;
        const auto start=std::chrono::steady_clock::now();
        pallet::IntegratedPackingEvaluator evaluator(instance.input);
        evaluator.start=start;
        evaluator.config=config;
#if defined(MPLHH_LNS)
        const auto result=mplhh::solve_mplhh(instance.input,evaluator,rng,base_seed,mplhh::search_assignments_lns<PythonCompatibleRng>);
#elif defined(MPLHH_GDA)
        const auto result=mplhh::solve_mplhh(instance.input,evaluator,rng,base_seed,mplhh::search_assignments_gda<PythonCompatibleRng>);
#elif defined(MPLHH_BRKGA)
        const auto result=mplhh::solve_mplhh(instance.input,evaluator,rng,base_seed,mplhh::search_assignments_brkga<PythonCompatibleRng>);
#endif
        if(result.witness.feasible) {
            for(std::size_t b=0;b<result.pallet_assignment.size();++b)
                evaluator.validate_pallet_layout(pallet::canonical_part_type_set(result.pallet_assignment[b]),result.witness.pallets[b]);
        }
        const double runtime_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        if(argc>=3) {
            std::ofstream out(argv[2]);
            if(!out)throw std::runtime_error("Cannot open result output");
            write_solution_json(out,instance,result,evaluator,runtime_seconds);
            out.close();
            if(!out)throw std::runtime_error("Incomplete result output");
            std::ofstream metrics(std::string(argv[2])+".metrics.json");
            if(!metrics)throw std::runtime_error("Cannot open metrics output");
            write_metrics_json(metrics,config);
            metrics.close();
            if(!metrics)throw std::runtime_error("Incomplete metrics output");
        } else {
            write_solution_json(std::cout,instance,result,evaluator,runtime_seconds);
        }
        return result.witness.feasible?0:3;
    } catch(const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 2;
    }
}
