#pragma once
#include <climits>
#include <cmath>
#include <fstream>
#include <set>
#include <stdexcept>
#include <string>

struct MPLHHConfig {
    double time_limit_seconds=60,strengthening_time_fraction=.10,footprint_order_swap_ratio=.35;
    double pattern_generation_time_fraction=.50;
    double pallet_count_objective_time_fraction=.50;
    long long assignment_iteration_limit=1000000000;
    int normal_mutation_limit=2,deep_mutation_limit=15,cache_entry_limit=50000;
    int pattern_pool_limit=50000;
    bool enable_packing_feedback_repair=true;
    bool record_time_trace=false;
    std::string seed="42";

    void load(const std::string& path) {
        std::ifstream in(path);
        if(!in)throw std::runtime_error("Cannot open configuration: "+path);
        const auto trim=[](const std::string& text) {
            const auto first=text.find_first_not_of(" \t\r\n");
            if(first==std::string::npos)return std::string();
            return text.substr(first,text.find_last_not_of(" \t\r\n")-first+1);
        };
        std::set<std::string> seen;
        std::string line;
        while(std::getline(in,line)) {
            line=trim(line);
            if(line.empty())continue;
            const auto at=line.find('=');
            if(at==std::string::npos)throw std::runtime_error("Invalid configuration line");
            const auto key=trim(line.substr(0,at));
            const auto value=trim(line.substr(at+1));
            if(!seen.insert(key).second)throw std::runtime_error("Duplicate configuration key: "+key);
            const auto number=[&] {
                std::size_t used=0;
                const double x=std::stod(value,&used);
                if(used!=value.size()||!std::isfinite(x))throw std::runtime_error("Invalid configuration value: "+key);
                return x;
            };
            const auto integer=[&] {
                std::size_t used=0;
                const auto x=std::stoll(value,&used);
                if(used!=value.size())throw std::runtime_error("Invalid integer: "+key);
                return x;
            };
            const auto bounded_int=[&](int minimum) {
                const auto x=integer();
                if(x<minimum||x>INT_MAX)throw std::runtime_error("Integer outside range: "+key);
                return static_cast<int>(x);
            };
            const auto fraction=[&] {
                const auto x=number();
                if(x<=0||x>=1)throw std::runtime_error(key+" must be between 0 and 1");
                return x;
            };
            if(key=="time_limit_seconds")time_limit_seconds=number();
            else if(key=="strengthening_time_fraction")strengthening_time_fraction=number();
            else if(key=="footprint_order_swap_ratio")footprint_order_swap_ratio=number();
            else if(key=="assignment_iteration_limit")assignment_iteration_limit=integer();

            else if(key=="normal_mutation_limit")normal_mutation_limit=bounded_int(0);
            else if(key=="deep_mutation_limit")deep_mutation_limit=bounded_int(0);
            else if(key=="cache_entry_limit")cache_entry_limit=bounded_int(1);
            else if(key=="pattern_pool_limit")pattern_pool_limit=bounded_int(1);
            else if(key=="enable_packing_feedback_repair") {
                if(value=="true"||value=="1")enable_packing_feedback_repair=true;
                else if(value=="false"||value=="0")enable_packing_feedback_repair=false;
                else throw std::runtime_error("enable_packing_feedback_repair must be true, false, 1 or 0");
            }
            else if(key=="pattern_generation_time_fraction")pattern_generation_time_fraction=fraction();
            else if(key=="pallet_count_objective_time_fraction")pallet_count_objective_time_fraction=fraction();
            else if(key=="seed") {
                if(value.empty()||value.find_first_not_of("0123456789")!=std::string::npos)
                    throw std::runtime_error("Invalid seed");
                seed=value;
            }
            else throw std::runtime_error("Unknown configuration key: "+key);
        }
        if(time_limit_seconds<=0||strengthening_time_fraction<0||strengthening_time_fraction>=1||footprint_order_swap_ratio<0||footprint_order_swap_ratio>1||
           assignment_iteration_limit<0)
            throw std::runtime_error("Configuration outside valid range");
    }
};

struct MPLHHDeadline {};
