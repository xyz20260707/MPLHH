#pragma once

#include "assignment_search.hpp"

namespace mplhh {
template<class RNG> class BRKGAAssignmentSearch {
    struct Individual {
        std::vector<double> random_keys;
        std::pair<int,long long> fitness;
    };

    PalletAssignmentSearch<RNG>& assignment_search;
    pallet::IntegratedPackingEvaluator& packing_evaluator;
    RNG& rng;
    const int mandatory_type_count;

    static constexpr int population_per_part_type=30;
    static constexpr double elite_inheritance_probability=0.70;

    void decode_assignment(Individual& individual) {
        packing_evaluator.check_deadline();

        const auto& mandatory_types=assignment_search.mandatory_types;
        std::vector<int> type_priority_order(mandatory_type_count);
        std::iota(type_priority_order.begin(),type_priority_order.end(),0);
        std::stable_sort(type_priority_order.begin(),type_priority_order.end(),[&](int a,int b){
            return individual.random_keys[a]<individual.random_keys[b];
        });
        MandatoryPalletAssignmentList pallets;
        for(int i:type_priority_order) {
            const int part_type=mandatory_types[i];
            auto mandatory_pallet=std::find_if(pallets.begin(),pallets.end(),[&](const auto& p){
                return assignment_search.fits_mandatory_group(p,part_type);
            });
            if(mandatory_pallet==pallets.end()) {
                if(!assignment_search.fits_mandatory_group({},part_type))throw std::logic_error("A mandatory part type cannot fit by itself");
                pallets.emplace_back();
                mandatory_pallet=std::prev(pallets.end());
            }
            assignment_search.assign_part_type(*mandatory_pallet,part_type);
        }
        const auto least_loaded_pallet=std::min_element(pallets.begin(),pallets.end(),[](const auto& a,const auto& b){
            return a.mandatory_area<b.mandatory_area;
        });
        individual.fitness={static_cast<int>(pallets.size()),least_loaded_pallet->mandatory_area};
        ++trace.brkga_decoded;
        ++packing_evaluator.stats.candidates;
        assignment_search.evaluate_assignment_candidate(pallets);
    }

    void randomize_individual(Individual& individual) {
        individual.random_keys.resize(mandatory_type_count);
        for(double& key:individual.random_keys)key=rng.random();
        decode_assignment(individual);
    }

    static void rank_population(std::vector<Individual>& population) {
        std::stable_sort(population.begin(),population.end(),[](const auto& a,const auto& b){
            return a.fitness<b.fitness;
        });
    }

public:
    BRKGAAssignmentSearch(PalletAssignmentSearch<RNG>& search,pallet::IntegratedPackingEvaluator& evaluator,RNG& random_generator)
        :assignment_search(search),packing_evaluator(evaluator),rng(random_generator),mandatory_type_count(static_cast<int>(search.mandatory_types.size())){}

    void run() {
        if(mandatory_type_count==0)return;
        if(mandatory_type_count>INT_MAX/population_per_part_type)throw std::overflow_error("BRKGA population size overflow");
        const int population_size=population_per_part_type*mandatory_type_count;
        const int elite_count=population_size/10;
        const int mutant_count=static_cast<int>(15LL*population_size/100);
        trace.brkga_population=population_size;

        std::vector<Individual> current(population_size),next(population_size);
        for(auto& individual:current)randomize_individual(individual);
        rank_population(current);
        for(;;) {
            packing_evaluator.check_deadline();
            std::copy_n(current.begin(),elite_count,next.begin());
            for(int i=elite_count;i<population_size-mutant_count;++i) {
                packing_evaluator.check_deadline();
                const auto& elite=current[rng.randrange(elite_count)].random_keys;
                const auto& nonelite=current[elite_count+rng.randrange(population_size-elite_count)].random_keys;
                auto& child=next[i];
                child.random_keys.resize(mandatory_type_count);
                for(int k=0;k<mandatory_type_count;++k)child.random_keys[k]=rng.random()<elite_inheritance_probability?elite[k]:nonelite[k];
                decode_assignment(child);
            }
            for(int i=population_size-mutant_count;i<population_size;++i)randomize_individual(next[i]);
            rank_population(next);
            current.swap(next);
            ++trace.brkga_generations;
        }
    }
};

template<class RNG> void search_assignments_brkga(const pallet::LoadingInstance& data,pallet::IntegratedPackingEvaluator& packing_evaluator,RNG& rng,
                                       std::uint64_t seed,const MPLHHSolution& incumbent,CandidateEvaluation<RNG>& candidate_evaluation) {
    PalletAssignmentSearch<RNG> assignment_search(data,packing_evaluator,seed,incumbent,candidate_evaluation);
    BRKGAAssignmentSearch<RNG>(assignment_search,packing_evaluator,rng).run();
}
}
