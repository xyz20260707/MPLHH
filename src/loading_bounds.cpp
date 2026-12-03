#include "loading_bounds.hpp"

#include <algorithm>
#include <cstdint>
#include <limits>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>

#ifdef _MSC_VER
#include <intrin.h>
#endif

namespace mplhh::dff_capacity_bounds {
namespace {

using u64 = std::uint64_t;

struct Product128 {
    u64 high = 0;
    u64 low = 0;
};

struct Epsilon {
    int numerator;
    int denominator;
};

enum class DffFunctionKind { Identity, U1, Upsilon, Phi };

struct DffFunctionSpec {
    DffFunctionKind kind;
    int epsilon_index;
};

const std::vector<Epsilon>& fixed_dff_epsilons() {
    static const std::vector<Epsilon> values{{3, 20}, {3, 10}, {9, 20}};
    return values;
}

Product128 exact_product(u64 lhs, u64 rhs) {
#ifdef _MSC_VER
    Product128 out;
    out.low = _umul128(lhs, rhs, &out.high);
    return out;
#else
    const unsigned __int128 product =
        static_cast<unsigned __int128>(lhs) * static_cast<unsigned __int128>(rhs);
    return {static_cast<u64>(product >> 64), static_cast<u64>(product)};
#endif
}

int compare_products(u64 a, u64 b, u64 c, u64 d) {
    const Product128 lhs = exact_product(a, b);
    const Product128 rhs = exact_product(c, d);
    if (lhs.high != rhs.high) return lhs.high < rhs.high ? -1 : 1;
    if (lhs.low != rhs.low) return lhs.low < rhs.low ? -1 : 1;
    return 0;
}

std::int64_t checked_mul(std::int64_t lhs, std::int64_t rhs) {
    if (lhs < 0 || rhs < 0) throw std::invalid_argument("DFF values must be nonnegative");
    const Product128 product = exact_product(static_cast<u64>(lhs), static_cast<u64>(rhs));
    if (product.high != 0
        || product.low > static_cast<u64>(std::numeric_limits<std::int64_t>::max())) {
        throw std::overflow_error("search DFF integer scaling overflow");
    }
    return static_cast<std::int64_t>(product.low);
}

std::int64_t checked_add(std::int64_t lhs, std::int64_t rhs) {
    if (lhs < 0 || rhs < 0
        || lhs > std::numeric_limits<std::int64_t>::max() - rhs) {
        throw std::overflow_error("search DFF demand aggregation overflow");
    }
    return lhs + rhs;
}

const Epsilon& epsilon_for_dff(const DffFunctionSpec& dff_function) {
    const auto& values = fixed_dff_epsilons();
    if (dff_function.epsilon_index < 0
        || dff_function.epsilon_index >= static_cast<int>(values.size())) {
        throw std::invalid_argument("DFF epsilon index is out of range");
    }
    return values[static_cast<std::size_t>(dff_function.epsilon_index)];
}

std::int64_t scaled_dff_denominator(DffFunctionSpec dff_function, int pallet_extent) {
    switch (dff_function.kind) {
        case DffFunctionKind::Identity:
        case DffFunctionKind::Upsilon:
            return pallet_extent;
        case DffFunctionKind::U1:
            return 2;
        case DffFunctionKind::Phi: {
            const auto& epsilon = epsilon_for_dff(dff_function);
            const int m = epsilon.denominator / epsilon.numerator;
            return 2LL * m;
        }
    }
    throw std::invalid_argument("unknown DFF function kind");
}

struct DffProductSpec {
    DffFunctionSpec width_function;
    DffFunctionSpec length_function;
};

std::vector<DffProductSpec> fixed_product_dff_specs() {
    std::vector<DffProductSpec> specs;
    specs.reserve(27);
    const DffFunctionSpec identity{DffFunctionKind::Identity, -1};
    const DffFunctionSpec u1{DffFunctionKind::U1, -1};
    for (int p = 0; p < 3; ++p) {
        const DffFunctionSpec up{DffFunctionKind::Upsilon, p};
        const DffFunctionSpec phip{DffFunctionKind::Phi, p};
        for (const auto& pair : std::vector<std::pair<DffFunctionSpec, DffFunctionSpec>>{
                 {u1, up}, {up, u1}, {u1, phip}, {phip, u1},
                 {identity, up}, {up, identity}}) {
            specs.push_back({pair.first, pair.second});
        }
    }
    for (int p = 0; p < 3; ++p) {
        for (int q = 0; q < 3; ++q) {
            const DffFunctionSpec width_function{DffFunctionKind::Phi, p};
            const DffFunctionSpec length_function{DffFunctionKind::Phi, q};
            specs.push_back({width_function, length_function});
        }
    }
    if (specs.size() != 27) throw std::logic_error("fixed search DFF set is not 27");
    return specs;
}

void gcd_normalize_dff_profile(DffCapacityProfile& profile, const std::vector<int>& part_type_indices) {
    std::int64_t divisor = profile.capacity;
    for (int part_type_index : part_type_indices) {
        divisor = std::gcd(divisor, profile.transformed_demand_by_part_type.at(part_type_index));
    }
    if (divisor <= 1) return;
    profile.capacity /= divisor;
    for (int part_type_index : part_type_indices) profile.transformed_demand_by_part_type[part_type_index] /= divisor;
}

std::int64_t scaled_dff_numerator(DffFunctionSpec dff_function, int footprint_side, int pallet_extent);

std::int64_t orientation_product_dff_numerator(const DffProductSpec& candidate,
                                   int oriented_width,
                                   int pallet_width,
                                   int oriented_length,
                                   int pallet_length) {
    return checked_mul(scaled_dff_numerator(candidate.width_function, oriented_width, pallet_width),
                       scaled_dff_numerator(candidate.length_function, oriented_length, pallet_length));
}

DffCapacityProfile build_product_dff_profile(const DffProductSpec& candidate,
                                        int pallet_width,
                                        int pallet_length,
                                        const MandatoryFootprintsByPartType& mandatory_footprints) {
    DffCapacityProfile profile;
    profile.capacity = checked_mul(
        scaled_dff_denominator(candidate.width_function, pallet_width),
        scaled_dff_denominator(candidate.length_function, pallet_length));
    for (int part_type_index : mandatory_footprints.part_type_indices) {
        std::int64_t transformed_type_demand = 0;
        const auto found = mandatory_footprints.mandatory_footprints_by_part_type.find(part_type_index);
        if (found != mandatory_footprints.mandatory_footprints_by_part_type.end()) {
            for (const auto& [width, length] : found->second) {
                if (width <= 0 || length <= 0) {
                    throw std::invalid_argument("mandatory rectangle has non-positive side");
                }
                const bool original_orientation_fits = width <= pallet_width && length <= pallet_length;
                const bool rotated_orientation_fits = length <= pallet_width && width <= pallet_length;
                if (!original_orientation_fits && !rotated_orientation_fits) {
                    transformed_type_demand = checked_add(transformed_type_demand, checked_add(profile.capacity, 1));
                    continue;
                }
                std::int64_t minimum_orientation_coefficient = std::numeric_limits<std::int64_t>::max();
                if (original_orientation_fits) {
                    minimum_orientation_coefficient = orientation_product_dff_numerator(candidate,
                        width, pallet_width, length, pallet_length);
                }
                if (rotated_orientation_fits) {
                    minimum_orientation_coefficient = std::min(minimum_orientation_coefficient,
                        orientation_product_dff_numerator(candidate,
                            length, pallet_width, width, pallet_length));
                }
                transformed_type_demand = checked_add(transformed_type_demand, minimum_orientation_coefficient);
            }
        }
        profile.transformed_demand_by_part_type[part_type_index] = transformed_type_demand;
    }
    gcd_normalize_dff_profile(profile, mandatory_footprints.part_type_indices);
    return profile;
}

bool dff_profile_is_nonbinding(const DffCapacityProfile& profile, const std::vector<int>& part_type_indices) {
    std::int64_t total = 0;
    for (int part_type_index : part_type_indices) {
        const std::int64_t transformed_type_demand = profile.transformed_demand_by_part_type.at(part_type_index);
        if (transformed_type_demand > profile.capacity - total) return false;
        total += transformed_type_demand;
    }
    return true;
}

std::string canonical_dff_profile_key(const DffCapacityProfile& profile, const std::vector<int>& part_type_indices) {
    std::ostringstream key;
    key << profile.capacity;
    for (int part_type_index : part_type_indices) key << ':' << profile.transformed_demand_by_part_type.at(part_type_index);
    return key.str();
}

bool dff_profile_dominates(const DffCapacityProfile& dominator,
               const DffCapacityProfile& dominated,
               const std::vector<int>& part_type_indices) {
    bool strict = false;
    for (int part_type_index : part_type_indices) {
        const auto lhs = static_cast<u64>(dominator.transformed_demand_by_part_type.at(part_type_index));
        const auto rhs = static_cast<u64>(dominated.transformed_demand_by_part_type.at(part_type_index));
        const int comparison = compare_products(
            lhs, static_cast<u64>(dominated.capacity),
            rhs, static_cast<u64>(dominator.capacity));
        if (comparison < 0) return false;
        if (comparison > 0) strict = true;
    }
    return strict;
}

DffCapacityProfile build_area_capacity_profile(int pallet_width,
                                   int pallet_length,
                                   const MandatoryFootprintsByPartType& mandatory_footprints) {
    DffCapacityProfile area_profile;
    area_profile.capacity = checked_mul(pallet_width, pallet_length);
    for (int part_type_index : mandatory_footprints.part_type_indices) {
        std::int64_t transformed_type_demand = 0;
        const auto found = mandatory_footprints.mandatory_footprints_by_part_type.find(part_type_index);
        if (found != mandatory_footprints.mandatory_footprints_by_part_type.end()) {
            for (const auto& [width, length] : found->second) {
                transformed_type_demand = checked_add(transformed_type_demand, checked_mul(width, length));
            }
        }
        area_profile.transformed_demand_by_part_type[part_type_index] = transformed_type_demand;
    }
    gcd_normalize_dff_profile(area_profile, mandatory_footprints.part_type_indices);
    return area_profile;
}

std::int64_t scaled_dff_numerator(DffFunctionSpec dff_function, int footprint_side, int pallet_extent) {
    if (pallet_extent <= 0 || footprint_side < 0 || footprint_side > pallet_extent) {
        throw std::invalid_argument("DFF argument must satisfy 0 <= side <= extent");
    }
    if (dff_function.kind == DffFunctionKind::Identity) return footprint_side;
    if (dff_function.kind == DffFunctionKind::U1) {
        const std::int64_t twice_side = 2LL * footprint_side;
        if (twice_side < pallet_extent) return 0;
        if (twice_side == pallet_extent) return 1;
        return 2;
    }

    const Epsilon& epsilon = epsilon_for_dff(dff_function);
    if (dff_function.kind == DffFunctionKind::Upsilon) {
        const std::int64_t scaled_side = 1LL * footprint_side * epsilon.denominator;
        const std::int64_t lower = 1LL * pallet_extent * epsilon.numerator;
        const std::int64_t upper = 1LL * pallet_extent
            * (epsilon.denominator - epsilon.numerator);
        if (scaled_side > upper) return pallet_extent;
        if (scaled_side >= lower) return footprint_side;
        return 0;
    }

    if (dff_function.kind == DffFunctionKind::Phi) {
        const int m = epsilon.denominator / epsilon.numerator;
        const std::int64_t twice_side = 2LL * footprint_side;
        if (twice_side == pallet_extent) return m;
        if (twice_side < pallet_extent) {
            const std::int64_t level =
                (1LL * footprint_side * epsilon.denominator)
                / (1LL * pallet_extent * epsilon.numerator);
            return 2LL * level;
        }
        const std::int64_t level =
            (1LL * (pallet_extent - footprint_side) * epsilon.denominator)
            / (1LL * pallet_extent * epsilon.numerator);
        return 2LL * (m - level);
    }
    throw std::invalid_argument("unknown DFF function kind");
}
}

std::vector<DffCapacityProfile> build_fixed_dff_profiles(
    int pallet_width,
    int pallet_length,
    const MandatoryFootprintsByPartType& mandatory_footprints) {
    if (pallet_width <= 0 || pallet_length <= 0) {
        throw std::invalid_argument("pallet floor dimensions must be positive");
    }
    std::set<std::string> duplicate_keys;
    std::vector<DffCapacityProfile> unique;
    for (const auto& candidate : fixed_product_dff_specs()) {
        auto profile = build_product_dff_profile(candidate, pallet_width, pallet_length, mandatory_footprints);
        if (dff_profile_is_nonbinding(profile, mandatory_footprints.part_type_indices)) continue;
        if (duplicate_keys.insert(canonical_dff_profile_key(profile, mandatory_footprints.part_type_indices)).second) {
            unique.push_back(std::move(profile));
        }
    }

    const DffCapacityProfile area_profile = build_area_capacity_profile(
        pallet_width, pallet_length, mandatory_footprints);
    std::vector<bool> dominated(unique.size(), false);
    for (std::size_t p = 0; p < unique.size(); ++p) {
        if (dff_profile_dominates(area_profile, unique[p], mandatory_footprints.part_type_indices)) {
            dominated[p] = true;
            continue;
        }
        for (std::size_t q = 0; q < unique.size(); ++q) {
            if (p != q && dff_profile_dominates(unique[q], unique[p], mandatory_footprints.part_type_indices)) {
                dominated[p] = true;
                break;
            }
        }
    }
    std::vector<DffCapacityProfile> result;
    for (std::size_t i = 0; i < unique.size(); ++i)
        if (!dominated[i]) result.push_back(std::move(unique[i]));
    return result;
}

}
