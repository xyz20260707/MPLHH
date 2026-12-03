#include <gurobi_c++.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct PartType {
    std::string part_type_id;
    double footprint_length=0,footprint_width=0,container_height=0,optional_demand_time=0;
    int mandatory_stack_count=0,candidate_optional_stack_count=0,max_stack_layers=0,full_pallet_count=0,prefilled_optional_container_count=0;
    int mandatory_container_count=0,optional_container_count=0,remaining_mandatory_container_count=0,remaining_optional_container_count=0;
    std::vector<double> marginal_optional_values;
    std::vector<double> cumulative_optional_values{0};
    double optional_value_baseline=0;
};
struct Stack {int part_type_index=0;bool is_optional=false;};
struct StackPlacement {int stack_index=0,part_type_index=0,pallet_index=0;bool is_optional=false;double lower_left_x=0,lower_left_y=0,footprint_length=0,footprint_width=0;int stack_layers=0;};
struct FullPalletFootprint {double lower_left_x=0,lower_left_y=0,footprint_length=0,footprint_width=0;};
struct FullPalletRecord {int part_type_index=0,full_pallet_count=0,stacks_per_pallet=0,solver_status=0;bool is_optimal=false;std::vector<FullPalletFootprint> footprint_layout;};
struct LoadingInstance {double pallet_length=0,pallet_width=0,max_stacking_height=0;int max_mixed_pallet_count=0,max_part_types_per_pallet=5;bool is_raw_input=false;std::string optional_value_input_mode="LEGACY_MARGINAL_SORTED";std::vector<PartType> part_types;};
struct ObjectivePassRecord {int completed_objective_count=0,solver_status=0;double minimization_incumbent=0,minimization_bound=0,callback_runtime_seconds=0;};
class ObjectivePassTrace:public GRBCallback {
public:
    std::vector<ObjectivePassRecord> objective_passes;
    std::string callback_error;
protected:
    void callback() override {
        if(where!=GRB_CB_MULTIOBJ)return;
        try {
            objective_passes.push_back({getIntInfo(GRB_CB_MULTIOBJ_OBJCNT),getIntInfo(GRB_CB_MULTIOBJ_STATUS),
                getDoubleInfo(GRB_CB_MULTIOBJ_OBJBST),getDoubleInfo(GRB_CB_MULTIOBJ_OBJBND),getDoubleInfo(GRB_CB_MULTIOBJ_RUNTIME)});
        }catch(const GRBException& ex) {callback_error=ex.getMessage();}
    }
};
std::string json_quote(const std::string& s) {
    std::ostringstream out;out<<'"';
    for(unsigned char c:s) {
        if(c=='"'||c=='\\')out<<'\\'<<char(c);
        else if(c<32)out<<"\\u"<<std::hex<<std::setw(4)<<std::setfill('0')<<int(c)<<std::dec;
        else out<<char(c);
    }
    out<<'"';return out.str();
}
int ceil_stack_count(int container_count,int max_stack_layers) {return container_count/max_stack_layers+(container_count%max_stack_layers!=0);}
bool is_positive_finite(double value) {return std::isfinite(value)&&value>0;}
void configure_model(GRBModel& model,double model_time_limit_seconds) {
    model.set(GRB_IntParam_OutputFlag,0);
    model.set(GRB_IntParam_Threads,1);
    model.set(GRB_DoubleParam_MIPGap,0);
    model.set(GRB_DoubleParam_MIPGapAbs,0);
    model.set(GRB_DoubleParam_FeasibilityTol,1e-9);
    model.set(GRB_DoubleParam_IntFeasTol,1e-9);
    if(model_time_limit_seconds>0)model.set(GRB_DoubleParam_TimeLimit,model_time_limit_seconds);
}
LoadingInstance read_loading_instance(const std::string& path,int max_mixed_pallet_override) {
    std::ifstream in(path);
    if(!in)throw std::runtime_error("Cannot open input");
    LoadingInstance instance;std::string first;
    if(!(in>>first))throw std::runtime_error("Empty input");
    int part_type_count;
    if(first=="RAW") {
        instance.is_raw_input=true;
        if(!(in>>instance.pallet_length>>instance.pallet_width>>instance.max_stacking_height>>instance.max_mixed_pallet_count>>instance.max_part_types_per_pallet>>part_type_count))throw std::runtime_error("Invalid RAW header");
    } else {
        if(first=="TOTAL"||first=="MARGINAL") {instance.optional_value_input_mode=first;if(!(in>>first))throw std::runtime_error("Missing type count");}
        std::size_t used=0;part_type_count=std::stoi(first,&used);if(used!=first.size())throw std::runtime_error("Invalid type count");
        std::string rest;std::getline(in,rest);std::istringstream header(rest);
        if(!(header>>instance.pallet_width>>instance.pallet_length>>instance.max_part_types_per_pallet))throw std::runtime_error("Invalid footprint header");
        header>>std::ws;
        if(header.peek()!=std::char_traits<char>::eof()){
            int ignored_legacy_outer,ignored_legacy_inner;
            if(!(header>>ignored_legacy_outer>>ignored_legacy_inner)||ignored_legacy_outer<0||ignored_legacy_inner<=0)throw std::runtime_error("Invalid legacy footprint header");
            header>>std::ws;if(header.peek()!=std::char_traits<char>::eof())throw std::runtime_error("Trailing footprint header data");
        }
    }
    if(max_mixed_pallet_override>0)instance.max_mixed_pallet_count=max_mixed_pallet_override;
    if(part_type_count<0||instance.max_mixed_pallet_count<0||instance.max_part_types_per_pallet<=0||!is_positive_finite(instance.pallet_length)||!is_positive_finite(instance.pallet_width)||(instance.is_raw_input&&!is_positive_finite(instance.max_stacking_height)))throw std::runtime_error("Invalid pallet parameters");
    std::set<std::string> part_type_ids;
    for(int part_type_index=0;part_type_index<part_type_count;++part_type_index) {
        PartType part_type;
        if(instance.is_raw_input) {
            if(!(in>>part_type.part_type_id>>part_type.footprint_length>>part_type.footprint_width>>part_type.container_height>>part_type.mandatory_container_count>>part_type.optional_container_count>>part_type.optional_demand_time))throw std::runtime_error("Invalid raw part row");
            if(!is_positive_finite(part_type.container_height)||part_type.mandatory_container_count<0||part_type.optional_container_count<0||(part_type.optional_container_count>0&&!is_positive_finite(part_type.optional_demand_time)))throw std::runtime_error("Invalid quantity, height or optional demand time");
            part_type.remaining_mandatory_container_count=part_type.mandatory_container_count;part_type.remaining_optional_container_count=part_type.optional_container_count;
        } else {
            if(!(in>>part_type.part_type_id>>part_type.footprint_width>>part_type.footprint_length>>part_type.mandatory_stack_count>>part_type.candidate_optional_stack_count)||part_type.mandatory_stack_count<0||part_type.candidate_optional_stack_count<0)throw std::runtime_error("Invalid footprint type row");
            if(instance.optional_value_input_mode=="TOTAL") {
                if(!(in>>part_type.optional_value_baseline)||!std::isfinite(part_type.optional_value_baseline))throw std::runtime_error("Invalid V(0)");
                for(int r=1;r<=part_type.candidate_optional_stack_count;++r){double value;if(!(in>>value)||!std::isfinite(value)||!std::isfinite(value-part_type.optional_value_baseline))throw std::runtime_error("Invalid total optional value");part_type.cumulative_optional_values.push_back(value-part_type.optional_value_baseline);}
                for(int r=1;r<=part_type.candidate_optional_stack_count;++r)part_type.marginal_optional_values.push_back(part_type.cumulative_optional_values[r]-part_type.cumulative_optional_values[r-1]);
            }else{
                for(int r=0;r<part_type.candidate_optional_stack_count;++r) {double value;if(!(in>>value)||!std::isfinite(value)||(instance.optional_value_input_mode=="LEGACY_MARGINAL_SORTED"&&value<0))throw std::runtime_error("Invalid optional marginal optional value");part_type.marginal_optional_values.push_back(value);}
                if(instance.optional_value_input_mode=="LEGACY_MARGINAL_SORTED")std::sort(part_type.marginal_optional_values.begin(),part_type.marginal_optional_values.end(),std::greater<double>());
                for(double v:part_type.marginal_optional_values){double total=part_type.cumulative_optional_values.back()+v;if(!std::isfinite(total))throw std::runtime_error("Optional value overflow");part_type.cumulative_optional_values.push_back(total);}
            }
        }
        if(!is_positive_finite(part_type.footprint_length)||!is_positive_finite(part_type.footprint_width)||!part_type_ids.insert(part_type.part_type_id).second)throw std::runtime_error("Invalid dimensions or duplicate type ID");
        instance.part_types.push_back(std::move(part_type));
    }
    std::string extra;if(in>>extra)throw std::runtime_error("Trailing input data");
    return instance;
}
FullPalletRecord solve_full_pallet_layout(GRBEnv& gurobi_environment,int part_type_index,const PartType& part_type,const LoadingInstance& instance,double model_time_limit_seconds) {
    FullPalletRecord full_pallet_result;full_pallet_result.part_type_index=part_type_index;
    const int max_stack_count=int(std::floor(instance.pallet_length*instance.pallet_width/(part_type.footprint_length*part_type.footprint_width)));
    if(max_stack_count<=0)throw std::runtime_error("Part cannot fit pallet: "+part_type.part_type_id);
    GRBModel model(gurobi_environment);configure_model(model,model_time_limit_seconds>0?std::min(model_time_limit_seconds,200.0):200.0);
    std::vector<GRBVar> stack_used,lower_left_x,lower_left_y,original_orientation,oriented_footprint_length,oriented_footprint_width;
    for(int i=0;i<max_stack_count;++i) {
        stack_used.push_back(model.addVar(0,1,0,GRB_BINARY));lower_left_x.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));lower_left_y.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));
        original_orientation.push_back(model.addVar(0,1,0,GRB_BINARY));oriented_footprint_length.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));oriented_footprint_width.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));
        model.addConstr(oriented_footprint_length[i]==part_type.footprint_length*original_orientation[i]+part_type.footprint_width*(1-original_orientation[i]));model.addConstr(oriented_footprint_width[i]==part_type.footprint_width*original_orientation[i]+part_type.footprint_length*(1-original_orientation[i]));
        model.addConstr(lower_left_x[i]+oriented_footprint_length[i]<=instance.pallet_length);model.addConstr(lower_left_y[i]+oriented_footprint_width[i]<=instance.pallet_width);
    }
    GRBLinExpr stack_count=0;for(auto v:stack_used)stack_count+=v;
    model.addConstr(stack_count*part_type.footprint_length*part_type.footprint_width<=instance.pallet_length*instance.pallet_width);
    for(int i=0;i<max_stack_count;++i)for(int j=i+1;j<max_stack_count;++j) {
        auto left_separation_ij=model.addVar(0,1,0,GRB_BINARY),left_separation_ji=model.addVar(0,1,0,GRB_BINARY),below_separation_ij=model.addVar(0,1,0,GRB_BINARY),below_separation_ji=model.addVar(0,1,0,GRB_BINARY);
        auto both_stacks_used=model.addVar(0,1,0,GRB_BINARY);
        model.addConstr(both_stacks_used<=stack_used[i]);model.addConstr(both_stacks_used<=stack_used[j]);model.addConstr(both_stacks_used>=stack_used[i]+stack_used[j]-1);
        model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji<=2*both_stacks_used);model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji>=stack_used[i]+stack_used[j]-1);
        model.addConstr(left_separation_ij+left_separation_ji<=1);model.addConstr(below_separation_ij+below_separation_ji<=1);
        model.addConstr(lower_left_x[i]-lower_left_x[j]+instance.pallet_length*left_separation_ij<=instance.pallet_length-oriented_footprint_length[i]);model.addConstr(lower_left_x[j]-lower_left_x[i]+instance.pallet_length*left_separation_ji<=instance.pallet_length-oriented_footprint_length[j]);
        model.addConstr(lower_left_y[i]-lower_left_y[j]+instance.pallet_width*below_separation_ij<=instance.pallet_width-oriented_footprint_width[i]);model.addConstr(lower_left_y[j]-lower_left_y[i]+instance.pallet_width*below_separation_ji<=instance.pallet_width-oriented_footprint_width[j]);
    }
    model.setObjective(stack_count,GRB_MAXIMIZE);model.optimize();full_pallet_result.solver_status=model.get(GRB_IntAttr_Status);full_pallet_result.is_optimal=full_pallet_result.solver_status==GRB_OPTIMAL;
    if(!model.get(GRB_IntAttr_SolCount))throw std::runtime_error("Full-pallet model has no incumbent: "+part_type.part_type_id+", status="+std::to_string(full_pallet_result.solver_status));
    for(int i=0;i<max_stack_count;++i)if(stack_used[i].get(GRB_DoubleAttr_X)>0.5)full_pallet_result.footprint_layout.push_back({lower_left_x[i].get(GRB_DoubleAttr_X),lower_left_y[i].get(GRB_DoubleAttr_X),oriented_footprint_length[i].get(GRB_DoubleAttr_X),oriented_footprint_width[i].get(GRB_DoubleAttr_X)});
    full_pallet_result.stacks_per_pallet=int(full_pallet_result.footprint_layout.size());if(full_pallet_result.stacks_per_pallet<=0)throw std::runtime_error("Full-pallet model loaded no item: "+part_type.part_type_id);
    for(const auto& first_footprint:full_pallet_result.footprint_layout) {
        if(first_footprint.lower_left_x < -1e-6 || first_footprint.lower_left_y < -1e-6 || first_footprint.lower_left_x+first_footprint.footprint_length>instance.pallet_length+1e-6 || first_footprint.lower_left_y+first_footprint.footprint_width>instance.pallet_width+1e-6)throw std::runtime_error("Invalid full-pallet boundary");
    }
    for(std::size_t i=0;i<full_pallet_result.footprint_layout.size();++i)for(std::size_t j=i+1;j<full_pallet_result.footprint_layout.size();++j) {
        const auto& first_footprint=full_pallet_result.footprint_layout[i];const auto& second_footprint=full_pallet_result.footprint_layout[j];
        if(std::min(first_footprint.lower_left_x+first_footprint.footprint_length,second_footprint.lower_left_x+second_footprint.footprint_length)-std::max(first_footprint.lower_left_x,second_footprint.lower_left_x)>1e-6 && std::min(first_footprint.lower_left_y+first_footprint.footprint_width,second_footprint.lower_left_y+second_footprint.footprint_width)-std::max(first_footprint.lower_left_y,second_footprint.lower_left_y)>1e-6)throw std::runtime_error("Overlapping full-pallet footprints");
    }
    return full_pallet_result;
}
std::vector<FullPalletRecord> preprocess_stack_demands(GRBEnv& gurobi_environment,LoadingInstance& instance,double model_time_limit_seconds) {
    std::vector<FullPalletRecord> full_pallet_records;
    if(!instance.is_raw_input)return full_pallet_records;
    for(auto& part_type:instance.part_types) {
        part_type.max_stack_layers=int(std::floor(instance.max_stacking_height/part_type.container_height));
        if(part_type.max_stack_layers<=0)throw std::runtime_error("Part exceeds maximum stacking height: "+part_type.part_type_id);
        const int mandatory_stack_remainder=part_type.remaining_mandatory_container_count%part_type.max_stack_layers;
        if(mandatory_stack_remainder>0) {part_type.prefilled_optional_container_count=std::min(part_type.max_stack_layers-mandatory_stack_remainder,part_type.remaining_optional_container_count);part_type.remaining_mandatory_container_count+=part_type.prefilled_optional_container_count;part_type.remaining_optional_container_count-=part_type.prefilled_optional_container_count;}
    }
    for(int part_type_index=0;part_type_index<int(instance.part_types.size());++part_type_index) {
        auto& part_type=instance.part_types[part_type_index];
        if(part_type.mandatory_container_count==0)continue;
        auto full_pallet_record=solve_full_pallet_layout(gurobi_environment,part_type_index,part_type,instance,model_time_limit_seconds);
        const int full_pallet_container_capacity=full_pallet_record.stacks_per_pallet*part_type.max_stack_layers;
        part_type.full_pallet_count=part_type.remaining_mandatory_container_count/full_pallet_container_capacity;part_type.remaining_mandatory_container_count%=full_pallet_container_capacity;full_pallet_record.full_pallet_count=part_type.full_pallet_count;
        full_pallet_records.push_back(std::move(full_pallet_record));
    }
    double inverse_optional_demand_time_sum=0;
    for(const auto& part_type:instance.part_types)if(part_type.remaining_optional_container_count>0)inverse_optional_demand_time_sum+=1/part_type.optional_demand_time;
    for(auto& part_type:instance.part_types) {
        part_type.mandatory_stack_count=ceil_stack_count(part_type.remaining_mandatory_container_count,part_type.max_stack_layers);
        part_type.candidate_optional_stack_count=ceil_stack_count(part_type.remaining_optional_container_count,part_type.max_stack_layers);
        const double optional_container_value_weight=part_type.candidate_optional_stack_count>0?(1/part_type.optional_demand_time)/inverse_optional_demand_time_sum:0;
        for(int r=1;r<=part_type.candidate_optional_stack_count;++r) {const int optional_containers_before=std::min((r-1)*part_type.max_stack_layers,part_type.remaining_optional_container_count),optional_containers_after=std::min(r*part_type.max_stack_layers,part_type.remaining_optional_container_count);part_type.marginal_optional_values.push_back((optional_containers_after-optional_containers_before)*optional_container_value_weight);part_type.cumulative_optional_values.push_back(part_type.cumulative_optional_values.back()+part_type.marginal_optional_values.back());}
    }
    return full_pallet_records;
}
void validate_stack_placements(const LoadingInstance& instance,const std::vector<StackPlacement>& stack_placements) {
    std::map<int,int> owning_pallet_by_part_type;std::map<int,std::set<int>> part_types_by_pallet;
    std::vector<int> mandatory_stack_counts(instance.part_types.size()),optional_stack_counts(instance.part_types.size());
    for(const auto& placement:stack_placements) {
        const auto& part_type=instance.part_types[placement.part_type_index];
        if(placement.lower_left_x<-1e-6||placement.lower_left_y<-1e-6||placement.lower_left_x+placement.footprint_length>instance.pallet_length+1e-6||placement.lower_left_y+placement.footprint_width>instance.pallet_width+1e-6)throw std::runtime_error("Output footprint exceeds pallet bounds");
        if(!((std::abs(placement.footprint_length-part_type.footprint_length)<1e-6&&std::abs(placement.footprint_width-part_type.footprint_width)<1e-6)||(std::abs(placement.footprint_length-part_type.footprint_width)<1e-6&&std::abs(placement.footprint_width-part_type.footprint_length)<1e-6)))throw std::runtime_error("Output footprint dimensions mismatch");
        if(owning_pallet_by_part_type.count(placement.part_type_index)&&owning_pallet_by_part_type[placement.part_type_index]!=placement.pallet_index)throw std::runtime_error("A type is split between pallets");
        owning_pallet_by_part_type[placement.part_type_index]=placement.pallet_index;part_types_by_pallet[placement.pallet_index].insert(placement.part_type_index);(placement.is_optional?optional_stack_counts:mandatory_stack_counts)[placement.part_type_index]++;
        if(instance.is_raw_input&&(placement.stack_layers<=0||placement.stack_layers>part_type.max_stack_layers||placement.stack_layers*part_type.container_height>instance.max_stacking_height+1e-6))throw std::runtime_error("Invalid reconstructed stack height");
    }
    for(int part_type_index=0;part_type_index<int(instance.part_types.size());++part_type_index)if(mandatory_stack_counts[part_type_index]!=instance.part_types[part_type_index].mandatory_stack_count||optional_stack_counts[part_type_index]>instance.part_types[part_type_index].candidate_optional_stack_count)throw std::runtime_error("Mandatory/optional count mismatch");
    for(const auto& [pallet_index,part_type_indices]:part_types_by_pallet)if(int(part_type_indices.size())>instance.max_part_types_per_pallet)throw std::runtime_error("Too many types on a pallet");
    for(std::size_t i=0;i<stack_placements.size();++i)for(std::size_t j=i+1;j<stack_placements.size();++j)
        if(stack_placements[i].pallet_index==stack_placements[j].pallet_index&&std::min(stack_placements[i].lower_left_x+stack_placements[i].footprint_length,stack_placements[j].lower_left_x+stack_placements[j].footprint_length)-std::max(stack_placements[i].lower_left_x,stack_placements[j].lower_left_x)>1e-6&&std::min(stack_placements[i].lower_left_y+stack_placements[i].footprint_width,stack_placements[j].lower_left_y+stack_placements[j].footprint_width)-std::max(stack_placements[i].lower_left_y,stack_placements[j].lower_left_y)>1e-6)throw std::runtime_error("Overlapping output footprints");
}
std::string solve_mathematical_model(GRBEnv& gurobi_environment,LoadingInstance instance,double model_time_limit_seconds,const std::string& formulation,
                                   const std::string& objective_stage="lexicographic",int fixed_pallet_count=-1,const std::string& mip_start_path={}) {
    const auto start=std::chrono::steady_clock::now();
    const bool use_paper_formulation=formulation=="minimal";
    auto full_pallet_records=preprocess_stack_demands(gurobi_environment,instance,model_time_limit_seconds);
    if(instance.max_mixed_pallet_count==0)
        instance.max_mixed_pallet_count=static_cast<int>(std::count_if(instance.part_types.begin(),instance.part_types.end(),[](const auto& part_type){return part_type.mandatory_stack_count>0;}));
    std::vector<Stack> stacks;
    std::vector<int> active_part_type_indices;
    for(int part_type_index=0;part_type_index<int(instance.part_types.size());++part_type_index) {
        if(instance.part_types[part_type_index].mandatory_stack_count+instance.part_types[part_type_index].candidate_optional_stack_count>0)active_part_type_indices.push_back(part_type_index);
        for(int i=0;i<instance.part_types[part_type_index].mandatory_stack_count;++i)stacks.push_back({part_type_index,false});
        for(int i=0;i<instance.part_types[part_type_index].candidate_optional_stack_count;++i)stacks.push_back({part_type_index,true});
    }
    const int stack_count=int(stacks.size()),max_mixed_pallet_count=instance.max_mixed_pallet_count;
    int skipped_stack_pair_count=0,shared_part_type_pair_count=0;
    GRBModel model(gurobi_environment);configure_model(model,model_time_limit_seconds);
    std::vector<std::vector<GRBVar>> stack_assignment(stack_count),part_type_assignment(instance.part_types.size());
    std::vector<GRBVar> pallet_active,lower_left_x,lower_left_y,original_orientation,oriented_footprint_length,oriented_footprint_width;
    for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)pallet_active.push_back(model.addVar(0,1,0,GRB_BINARY));
    for(int part_type_index:active_part_type_indices) {
        GRBLinExpr part_type_assignment_count=0;
        for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index) {part_type_assignment[part_type_index].push_back(model.addVar(0,1,0,GRB_BINARY));part_type_assignment_count+=part_type_assignment[part_type_index][pallet_index];model.addConstr(pallet_active[pallet_index]>=part_type_assignment[part_type_index][pallet_index]);}
        if(use_paper_formulation&&instance.part_types[part_type_index].mandatory_stack_count>0)model.addConstr(part_type_assignment_count==1);
        else model.addConstr(part_type_assignment_count<=1);
    }
    for(int i=0;i<stack_count;++i) {
        const auto& part_type=instance.part_types[stacks[i].part_type_index];GRBLinExpr stack_assignment_count=0;
        for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index) {

            if(use_paper_formulation&&!stacks[i].is_optional)stack_assignment[i].push_back(part_type_assignment[stacks[i].part_type_index][pallet_index]);
            else {
                stack_assignment[i].push_back(model.addVar(0,1,0,GRB_BINARY));
                model.addConstr(stack_assignment[i][pallet_index]<=part_type_assignment[stacks[i].part_type_index][pallet_index]);
                if(!stacks[i].is_optional)model.addConstr(part_type_assignment[stacks[i].part_type_index][pallet_index]<=stack_assignment[i][pallet_index]);
            }
            stack_assignment_count+=stack_assignment[i][pallet_index];
        }
        if(stacks[i].is_optional)model.addConstr(stack_assignment_count<=1);
        else if(!use_paper_formulation)model.addConstr(stack_assignment_count==1);
        lower_left_x.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));lower_left_y.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));
        original_orientation.push_back(model.addVar(0,1,0,GRB_BINARY));oriented_footprint_length.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));oriented_footprint_width.push_back(model.addVar(0,GRB_INFINITY,0,GRB_CONTINUOUS));
        model.addConstr(oriented_footprint_length[i]==part_type.footprint_length*original_orientation[i]+part_type.footprint_width*(1-original_orientation[i]));model.addConstr(oriented_footprint_width[i]==part_type.footprint_width*original_orientation[i]+part_type.footprint_length*(1-original_orientation[i]));
        model.addConstr(lower_left_x[i]+oriented_footprint_length[i]<=instance.pallet_length);model.addConstr(lower_left_y[i]+oriented_footprint_width[i]<=instance.pallet_width);
    }

    for(int part_type_index:active_part_type_indices)for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index) {
        if(use_paper_formulation&&instance.part_types[part_type_index].mandatory_stack_count>0)continue;
        GRBLinExpr loaded_stack_count=0;
        for(int i=0;i<stack_count;++i)if(stacks[i].part_type_index==part_type_index)loaded_stack_count+=stack_assignment[i][pallet_index];
        model.addConstr(part_type_assignment[part_type_index][pallet_index]<=loaded_stack_count,"owner_requires_load_"+std::to_string(part_type_index)+"_"+std::to_string(pallet_index));
    }
    for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index) {
        GRBLinExpr part_type_count=0,loaded_footprint_area=0;
        for(int part_type_index:active_part_type_indices)part_type_count+=part_type_assignment[part_type_index][pallet_index];
        for(int i=0;i<stack_count;++i) {const auto& part_type=instance.part_types[stacks[i].part_type_index];loaded_footprint_area+=part_type.footprint_length*part_type.footprint_width*stack_assignment[i][pallet_index];}
        model.addConstr(part_type_count<=instance.max_part_types_per_pallet);
        model.addConstr(loaded_footprint_area<=instance.pallet_length*instance.pallet_width);
        if(use_paper_formulation&&pallet_index>0)model.addConstr(pallet_active[pallet_index-1]>=pallet_active[pallet_index]);
    }
    std::vector<GRBLinExpr> stack_selected(stack_count);
    if(use_paper_formulation)for(int i=0;i<stack_count;++i) {
        if(!stacks[i].is_optional)stack_selected[i]=1;
        else {
            GRBLinExpr stack_assignment_sum=0;for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)stack_assignment_sum+=stack_assignment[i][pallet_index];

            auto optional_stack_selected=model.addVar(0,1,0,GRB_CONTINUOUS);
            model.addConstr(optional_stack_selected==stack_assignment_sum);stack_selected[i]=optional_stack_selected;
        }
    }
    std::map<std::pair<int,int>,GRBVar> shared_separation_activation;
    std::set<std::pair<int,int>> area_incompatible_part_type_pairs;
    if(use_paper_formulation) {
        for(std::size_t u=0;u<active_part_type_indices.size();++u)for(std::size_t v=u+1;v<active_part_type_indices.size();++v) {
            const int part_type_index=active_part_type_indices[u],other_part_type_index=active_part_type_indices[v];const auto key=std::make_pair(part_type_index,other_part_type_index);
            const auto& first_part_type=instance.part_types[part_type_index];const auto& second_part_type=instance.part_types[other_part_type_index];

            const long double minimum_required_area=static_cast<long double>(std::max(1,first_part_type.mandatory_stack_count))*first_part_type.footprint_length*first_part_type.footprint_width
                +static_cast<long double>(std::max(1,second_part_type.mandatory_stack_count))*second_part_type.footprint_length*second_part_type.footprint_width;
            const long double pallet_area=static_cast<long double>(instance.pallet_length)*instance.pallet_width;
            const bool is_area_incompatible=minimum_required_area>pallet_area+1e-9L*std::max(1.0L,pallet_area);
            if(is_area_incompatible) {
                area_incompatible_part_type_pairs.insert(key);
                for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)model.addConstr(part_type_assignment[part_type_index][pallet_index]+part_type_assignment[other_part_type_index][pallet_index]<=1);
            }else {

                auto pair_separation_activation=model.addVar(0,1,0,GRB_CONTINUOUS);shared_separation_activation.emplace(key,pair_separation_activation);++shared_part_type_pair_count;
                for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)model.addConstr(pair_separation_activation>=part_type_assignment[part_type_index][pallet_index]+part_type_assignment[other_part_type_index][pallet_index]-1);
            }
        }

        std::vector<int> previous_optional_stack_index(instance.part_types.size(),-1);
        for(int i=0;i<stack_count;++i)if(stacks[i].is_optional) {
            const int part_type_index=stacks[i].part_type_index;
            if(previous_optional_stack_index[part_type_index]>=0)model.addConstr(stack_selected[previous_optional_stack_index[part_type_index]]>=stack_selected[i]);
            previous_optional_stack_index[part_type_index]=i;
        }
    }
    for(int i=0;i<stack_count;++i)for(int j=i+1;j<stack_count;++j) {
        const int part_type_index=stacks[i].part_type_index,other_part_type_index=stacks[j].part_type_index;
        const auto key=std::make_pair(std::min(part_type_index,other_part_type_index),std::max(part_type_index,other_part_type_index));
        if(use_paper_formulation&&part_type_index!=other_part_type_index&&area_incompatible_part_type_pairs.count(key)) {++skipped_stack_pair_count;continue;}
        auto left_separation_ij=model.addVar(0,1,0,GRB_BINARY),left_separation_ji=model.addVar(0,1,0,GRB_BINARY);
        auto below_separation_ij=model.addVar(0,1,0,GRB_BINARY),below_separation_ji=model.addVar(0,1,0,GRB_BINARY);
        GRBLinExpr same_pallet_indicator_sum=0;
        if(use_paper_formulation) {
            if(part_type_index==other_part_type_index)model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji>=stack_selected[i]+stack_selected[j]-1);
            else model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji>=shared_separation_activation.at(key)+stack_selected[i]+stack_selected[j]-2);
        }else for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index) {
            {auto both_assigned_to_pallet=model.addVar(0,1,0,GRB_BINARY);model.addConstr(both_assigned_to_pallet<=stack_assignment[i][pallet_index]);model.addConstr(both_assigned_to_pallet<=stack_assignment[j][pallet_index]);model.addConstr(both_assigned_to_pallet>=stack_assignment[i][pallet_index]+stack_assignment[j][pallet_index]-1);same_pallet_indicator_sum+=both_assigned_to_pallet;}
            model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji>=stack_assignment[i][pallet_index]+stack_assignment[j][pallet_index]-1);
        }

        if(!use_paper_formulation)model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji<=4*same_pallet_indicator_sum);
        if(use_paper_formulation)model.addConstr(left_separation_ij+left_separation_ji+below_separation_ij+below_separation_ji<=1);
        else {model.addConstr(left_separation_ij+left_separation_ji<=1);model.addConstr(below_separation_ij+below_separation_ji<=1);}
        model.addConstr(lower_left_x[i]-lower_left_x[j]+instance.pallet_length*left_separation_ij<=instance.pallet_length-oriented_footprint_length[i]);
        model.addConstr(lower_left_x[j]-lower_left_x[i]+instance.pallet_length*left_separation_ji<=instance.pallet_length-oriented_footprint_length[j]);
        model.addConstr(lower_left_y[i]-lower_left_y[j]+instance.pallet_width*below_separation_ij<=instance.pallet_width-oriented_footprint_width[i]);
        model.addConstr(lower_left_y[j]-lower_left_y[i]+instance.pallet_width*below_separation_ji<=instance.pallet_width-oriented_footprint_width[j]);
    }
    GRBLinExpr optional_value=0,pallet_count=0;
    for(int part_type_index:active_part_type_indices) {
        if(use_paper_formulation) {
            const auto& part_type=instance.part_types[part_type_index];int optional_stack_rank=0;

            for(int i=0;i<stack_count;++i)if(stacks[i].part_type_index==part_type_index&&stacks[i].is_optional) {
                ++optional_stack_rank;const double marginal_optional_value=part_type.cumulative_optional_values.at(optional_stack_rank)-part_type.cumulative_optional_values.at(optional_stack_rank-1);
                if(!std::isfinite(marginal_optional_value))throw std::runtime_error("Nonfinite optional value difference");
                optional_value+=marginal_optional_value*stack_selected[i];
            }
            continue;
        }
        const auto& part_type=instance.part_types[part_type_index];GRBLinExpr loaded_optional_stack_count=0;
        for(int i=0;i<stack_count;++i)if(stacks[i].part_type_index==part_type_index&&stacks[i].is_optional) {
            for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)loaded_optional_stack_count+=stack_assignment[i][pallet_index];
        }
        GRBLinExpr count_selector_sum=0,selected_optional_stack_count=0,cumulative_optional_value=0;
        for(int r=0;r<=part_type.candidate_optional_stack_count;++r) {auto optional_count_selected=model.addVar(0,1,0,GRB_BINARY);count_selector_sum+=optional_count_selected;selected_optional_stack_count+=r*optional_count_selected;cumulative_optional_value+=part_type.cumulative_optional_values.at(r)*optional_count_selected;}
        model.addConstr(count_selector_sum==1);model.addConstr(loaded_optional_stack_count==selected_optional_stack_count);optional_value+=cumulative_optional_value;
    }
    for(auto v:pallet_active)pallet_count+=v;

    model.setObjectiveN(pallet_count,0,20,1,0,0,"minimize_pallet_count");
    model.setObjectiveN(-optional_value,1,10,1,0,0,"maximize_optional_demand_value");
    model.update();
    const double build_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    const int num_vars=model.get(GRB_IntAttr_NumVars),num_binary=model.get(GRB_IntAttr_NumBinVars),num_constraints=model.get(GRB_IntAttr_NumConstrs);
    ObjectivePassTrace trace;model.setCallback(&trace);
    if(objective_stage!="lexicographic") {
        model.set(GRB_IntAttr_NumObj,0);
        model.update();
        model.setObjective(objective_stage=="pallet_count"?pallet_count:-optional_value,GRB_MINIMIZE);
        if(objective_stage=="optional_demand_value") {
            model.addConstr(pallet_count==fixed_pallet_count,"fixed_pallet_count");
            model.update();
            if(!mip_start_path.empty())model.read(mip_start_path);
        }
    }
    model.optimize();
    const int solver_status=model.get(GRB_IntAttr_Status);const bool feasible=model.get(GRB_IntAttr_SolCount)>0;
    if(objective_stage=="pallet_count"&&feasible&&!mip_start_path.empty())model.write(mip_start_path);
    std::vector<StackPlacement> stack_placements;int mixed_pallet_count=0;double loaded_optional_value=0;
    if(feasible) {
        for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)if(pallet_active[pallet_index].get(GRB_DoubleAttr_X)>0.5)++mixed_pallet_count;
        std::vector<int> loaded_optional_stack_counts(instance.part_types.size()),mandatory_stack_ranks(instance.part_types.size()),optional_stack_ranks(instance.part_types.size());
        for(int i=0;i<stack_count;++i)for(int pallet_index=0;pallet_index<max_mixed_pallet_count;++pallet_index)if(stack_assignment[i][pallet_index].get(GRB_DoubleAttr_X)>0.5) {
            const auto& stack=stacks[i];const auto& part_type=instance.part_types[stack.part_type_index];
            int stack_layers=1;
            if(instance.is_raw_input) {int stack_rank=(stack.is_optional?optional_stack_ranks:mandatory_stack_ranks)[stack.part_type_index]++;int remaining_container_count=stack.is_optional?part_type.remaining_optional_container_count:part_type.remaining_mandatory_container_count;stack_layers=std::min(part_type.max_stack_layers,remaining_container_count-stack_rank*part_type.max_stack_layers);}
            stack_placements.push_back({i,stack.part_type_index,pallet_index,stack.is_optional,lower_left_x[i].get(GRB_DoubleAttr_X),lower_left_y[i].get(GRB_DoubleAttr_X),oriented_footprint_length[i].get(GRB_DoubleAttr_X),oriented_footprint_width[i].get(GRB_DoubleAttr_X),stack_layers});
            if(stack.is_optional)++loaded_optional_stack_counts[stack.part_type_index];
        }
        for(int part_type_index:active_part_type_indices)loaded_optional_value+=instance.part_types[part_type_index].cumulative_optional_values.at(loaded_optional_stack_counts[part_type_index]);
        if(std::abs(loaded_optional_value-optional_value.getValue())>1e-6)throw std::runtime_error("Reconstructed optional value differs from model objective");
        validate_stack_placements(instance,stack_placements);
    }
    int full_pallet_count=0;bool is_full_pallet_preprocessing_optimal=true;
    for(const auto& full_pallet_record:full_pallet_records) {full_pallet_count+=full_pallet_record.full_pallet_count;is_full_pallet_preprocessing_optimal=is_full_pallet_preprocessing_optimal&&full_pallet_record.is_optimal;}
    std::ostringstream out;out<<std::setprecision(17);
    out<<"{\"feasible\":"<<(feasible?"true":"false")<<",\"status\":"<<solver_status<<",\"optimal\":"<<(solver_status==GRB_OPTIMAL?"true":"false")<<",\"preprocessing_optimal\":"<<(is_full_pallet_preprocessing_optimal?"true":"false");
    out<<",\"objective_stage\":"<<json_quote(objective_stage);
    out<<",\"full_pallet_count\":"<<full_pallet_count<<",\"mixed_pallet_count\":"<<mixed_pallet_count<<",\"total_pallet_count\":"<<full_pallet_count+mixed_pallet_count<<",\"optional_demand_value\":"<<loaded_optional_value;
    out<<",\"objective_count\":"<<model.get(GRB_IntAttr_NumObj)<<",\"objective_order\":[";
    if(objective_stage=="lexicographic")out<<"\"minimize_pallet_count\",\"maximize_optional_demand_value\"";
    else out<<json_quote(objective_stage=="pallet_count"?"minimize_pallet_count":"maximize_optional_demand_value");
    out<<']';
    out<<",\"formulation\":"<<json_quote(formulation)<<",\"model_num_vars\":"<<num_vars<<",\"model_num_binary_vars\":"<<num_binary<<",\"model_num_constraints\":"<<num_constraints;
    out<<",\"shared_type_pair_count\":"<<shared_part_type_pair_count<<",\"incompatible_type_pair_count\":"<<area_incompatible_part_type_pairs.size()<<",\"skipped_footprint_pair_count\":"<<skipped_stack_pair_count;
    out<<",\"optional_value_encoding\":"<<json_quote(use_paper_formulation?"ordered_prefix_differences":"quantity_table")<<",\"direction_encoding\":"<<json_quote(use_paper_formulation?"at_most_one":"opposite_pairs");
    out<<",\"placement_integrality\":"<<json_quote("per_pallet_binary");
    out<<",\"build_seconds\":"<<build_seconds<<",\"solver_seconds\":"<<model.get(GRB_DoubleAttr_Runtime);
    bool first_proven=solver_status==GRB_OPTIMAL&&objective_stage!="optional_demand_value",second_proven=solver_status==GRB_OPTIMAL&&objective_stage=="lexicographic";
    for(const auto& pass:trace.objective_passes) {
        if(pass.completed_objective_count==1&&pass.solver_status==GRB_OPTIMAL)first_proven=true;
        if(pass.completed_objective_count==2&&pass.solver_status==GRB_OPTIMAL)second_proven=true;
    }
    out<<",\"first_objective_proven\":"<<(first_proven?"true":"false")<<",\"second_objective_proven\":"<<(first_proven&&second_proven?"true":"false");
    out<<",\"objective_trace_error\":"<<json_quote(trace.callback_error)<<",\"objective_passes\":[";
    auto number=[&out](double value){if(std::isfinite(value)&&std::abs(value)<GRB_INFINITY)out<<value;else out<<"null";};
    for(std::size_t j=0;j<trace.objective_passes.size();++j) {
        if(j)out<<',';const auto& pass=trace.objective_passes[j];
        out<<"{\"completed\":"<<pass.completed_objective_count<<",\"status\":"<<pass.solver_status<<",\"minimization_incumbent\":";number(pass.minimization_incumbent);
        out<<",\"minimization_bound\":";number(pass.minimization_bound);out<<",\"callback_runtime\":";number(pass.callback_runtime_seconds);out<<'}';
    }
    out<<']';
    double optional_value_baseline=0;
    double eligible_optional_value_baseline=0;
    for(const auto& part_type:instance.part_types) {
        optional_value_baseline+=part_type.optional_value_baseline;
        if(part_type.candidate_optional_stack_count>0)eligible_optional_value_baseline+=part_type.optional_value_baseline;
    }
    out<<",\"optional_value_input_mode\":"<<json_quote(instance.is_raw_input?"RAW":instance.optional_value_input_mode)<<",\"optional_value_baseline\":"<<optional_value_baseline<<",\"total_optional_demand_value\":"<<optional_value_baseline+loaded_optional_value;
    out<<",\"unnormalized_optional_demand_value\":";
    const double unnormalized_optional_value=eligible_optional_value_baseline+loaded_optional_value;
    if(feasible&&std::isfinite(unnormalized_optional_value))out<<unnormalized_optional_value;
    else out<<"null";
    out<<",\"runtime_seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<",\"validation_ok\":"<<(feasible?"true":"false")<<",\"part_types\":[";
    for(int part_type_index=0;part_type_index<int(instance.part_types.size());++part_type_index) {if(part_type_index)out<<',';const auto& part_type=instance.part_types[part_type_index];out<<"{\"part_type_id\":"<<json_quote(part_type.part_type_id)<<",\"mandatory_stack_count\":"<<part_type.mandatory_stack_count<<",\"candidate_optional_stack_count\":"<<part_type.candidate_optional_stack_count<<",\"max_containers_per_stack\":"<<part_type.max_stack_layers<<",\"prefilled_optional_containers\":"<<part_type.prefilled_optional_container_count<<",\"full_pallets\":"<<part_type.full_pallet_count<<",\"remaining_mandatory_containers\":"<<part_type.remaining_mandatory_container_count<<",\"remaining_optional_containers\":"<<part_type.remaining_optional_container_count<<",\"marginal_optional_values\":[";for(std::size_t r=0;r<part_type.marginal_optional_values.size();++r){if(r)out<<',';out<<part_type.marginal_optional_values[r];}out<<"]}";}
    out<<"],\"optional_value_tables\":[";
    for(std::size_t part_type_index=0;part_type_index<instance.part_types.size();++part_type_index){if(part_type_index)out<<',';const auto& part_type=instance.part_types[part_type_index];out<<"{\"part_type_id\":"<<json_quote(part_type.part_type_id)<<",\"baseline\":"<<part_type.optional_value_baseline<<",\"normalized_values\":[";for(std::size_t r=0;r<part_type.cumulative_optional_values.size();++r){if(r)out<<',';out<<part_type.cumulative_optional_values[r];}out<<"]}";}
    out<<"],\"full_pallet_layouts\":[";
    for(std::size_t j=0;j<full_pallet_records.size();++j) {if(j)out<<',';const auto& full_pallet_record=full_pallet_records[j];out<<"{\"part_type_id\":"<<json_quote(instance.part_types[full_pallet_record.part_type_index].part_type_id)<<",\"pallet_count\":"<<full_pallet_record.full_pallet_count<<",\"stacks_per_pallet\":"<<full_pallet_record.stacks_per_pallet<<",\"status\":"<<full_pallet_record.solver_status<<",\"optimal\":"<<(full_pallet_record.is_optimal?"true":"false")<<",\"layout\":[";for(std::size_t footprint_index=0;footprint_index<full_pallet_record.footprint_layout.size();++footprint_index){if(footprint_index)out<<',';const auto& footprint=full_pallet_record.footprint_layout[footprint_index];out<<"{\"x\":"<<footprint.lower_left_x<<",\"y\":"<<footprint.lower_left_y<<",\"length\":"<<footprint.footprint_length<<",\"width\":"<<footprint.footprint_width<<"}";}out<<"]}";}
    out<<"],\"layout\":[";
    for(std::size_t i=0;i<stack_placements.size();++i) {if(i)out<<',';const auto& placement=stack_placements[i];out<<"{\"stack_index\":"<<placement.stack_index<<",\"part_type_id\":"<<json_quote(instance.part_types[placement.part_type_index].part_type_id)<<",\"pallet\":"<<placement.pallet_index<<",\"optional\":"<<(placement.is_optional?"true":"false")<<",\"x\":"<<placement.lower_left_x<<",\"y\":"<<placement.lower_left_y<<",\"length\":"<<placement.footprint_length<<",\"width\":"<<placement.footprint_width<<",\"layers\":"<<placement.stack_layers<<"}";}
    out<<"]}";return out.str();
}
int main(int argc,char** argv) {
    try {
        if(argc<3||argc>9)throw std::runtime_error("Usage: pallet_gurobi INPUT.txt OUTPUT.json [TIME_LIMIT_SECONDS] [MAX_MIXED_PALLETS] [FORMULATION] [OBJECTIVE_STAGE] [FIXED_PALLET_COUNT] [MIP_START_PATH]");
        double model_time_limit_seconds=argc>=4?std::stod(argv[3]):0;
        if(!std::isfinite(model_time_limit_seconds)||model_time_limit_seconds<0)throw std::runtime_error("Invalid model time limit");
        int max_mixed_pallet_override=argc>=5?std::stoi(argv[4]):0;
        if(max_mixed_pallet_override<0)throw std::runtime_error("Invalid candidate pallet limit");
        const std::string formulation=argc>=6?argv[5]:"minimal";
        const std::set<std::string> valid={"baseline","minimal"};
        if(!valid.count(formulation))throw std::runtime_error("Invalid formulation");
        const std::string objective_stage=argc>=7?argv[6]:"lexicographic";
        const int fixed_pallet_count=argc>=8?std::stoi(argv[7]):-1;
        const std::string mip_start_path=argc>=9?argv[8]:"";
        if(objective_stage!="lexicographic"&&objective_stage!="pallet_count"&&objective_stage!="optional_demand_value")throw std::runtime_error("Invalid objective stage");
        if(objective_stage=="optional_demand_value"&&fixed_pallet_count<0)throw std::runtime_error("Missing fixed pallet count");
        auto instance=read_loading_instance(argv[1],max_mixed_pallet_override);
        GRBEnv gurobi_environment(true);gurobi_environment.set(GRB_IntParam_OutputFlag,0);gurobi_environment.start();
        auto solution_json=solve_mathematical_model(gurobi_environment,std::move(instance),model_time_limit_seconds,formulation,objective_stage,fixed_pallet_count,mip_start_path);
        std::ofstream out(argv[2]);if(!out)throw std::runtime_error("Cannot open output");out<<solution_json<<'\n';out.close();if(!out)throw std::runtime_error("Incomplete output");
        return 0;
    }catch(const GRBException& e){std::cerr<<"Gurobi "<<e.getErrorCode()<<": "<<e.getMessage()<<'\n';return 2;}
    catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 2;}
}
