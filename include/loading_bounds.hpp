#pragma once

#include <cstdint>
#include <map>
#include <utility>
#include <vector>

namespace mplhh::dff_capacity_bounds {

struct MandatoryFootprintsByPartType {
    std::vector<int> part_type_indices;
    std::map<int, std::vector<std::pair<int, int>>> mandatory_footprints_by_part_type;
};

struct DffCapacityProfile {
    std::int64_t capacity = 0;
    std::map<int, std::int64_t> transformed_demand_by_part_type;
};

std::vector<DffCapacityProfile> build_fixed_dff_profiles(
    int pallet_width,
    int pallet_length,
    const MandatoryFootprintsByPartType& mandatory_footprints);

}
