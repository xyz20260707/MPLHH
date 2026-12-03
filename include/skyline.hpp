#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <list>
#include <iterator>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <iomanip>
#include <climits>
#include <functional>
#ifdef _MSC_VER
#include <intrin.h>
#endif

using namespace std;

static constexpr int INF = 1000000007;

static thread_local const std::function<void()>* skyline_stop_callback = nullptr;

struct SkylineStopCallbackScope {
    const std::function<void()>* previous_callback = nullptr;
    explicit SkylineStopCallbackScope(const std::function<void()>& callback)
        : previous_callback(skyline_stop_callback) {
        if (callback) skyline_stop_callback = &callback;
    }
    ~SkylineStopCallbackScope() { skyline_stop_callback = previous_callback; }
};

static inline void check_skyline_stop() {
    if (skyline_stop_callback && *skyline_stop_callback) {
        (*skyline_stop_callback)();
    }
}

static long long py_round_nonneg(double x){
    double fl_d=floor(x); long long fl=(long long)fl_d; double frac=x-fl_d;
    if(frac>0.5) return fl+1;
    if(frac<0.5) return fl;
    return (fl%2==0) ? fl : fl+1;
}

struct StackFootprint {
    int id{};
    int length{};
    int width{};
    int shorter_side{};
};

struct SkylinePlacement {
    vector<int> footprint_ids;
    int w = -1;
    int l = -1;
    int placement_side = 0;
    bool found = false;
};

struct PlacedFootprintBlock {
    int x = 0;
    int y = 0;
    int w = 0;
    int h = 0;
    vector<int> footprint_ids;
};

struct SkylineSegment {
    int id = -1;
    int x = 0;
    int width = 0;
    int y = 0;
    bool alive = true;
};

struct LowestSkylineGap {
    int segment_id = -1;
    int left_segment_id = -1;
    int right_segment_id = -1;
    int hl = INF;
    int hr = INF;
    int gap_width = 0;
    int available_length = 0;
    bool area_pruning_triggered = false;
};

class Skyline {
public:
    int next_segment_id = 0;

    vector<SkylineSegment> segments;
    list<int> active_segments;
    vector<list<int>::iterator> active_list_position_by_segment;
    vector<int> lowest_segment_heap;
    vector<size_t> heap_position_by_segment;
    unordered_map<int,int> left_endpoint_to_segment;
    unordered_map<int,int> right_endpoint_to_segment;
    map<pair<int,int>,int> segments_ordered_by_x;
    long long active_segment_width_sum = 0;
    long long width_weighted_level_sum = 0;

    Skyline() = default;
    Skyline(const Skyline& other)
        : next_segment_id(other.next_segment_id), segments(other.segments),
          active_segments(other.active_segments), active_list_position_by_segment(segments.size()),
          lowest_segment_heap(other.lowest_segment_heap), heap_position_by_segment(other.heap_position_by_segment),
          left_endpoint_to_segment(other.left_endpoint_to_segment), right_endpoint_to_segment(other.right_endpoint_to_segment),
          segments_ordered_by_x(other.segments_ordered_by_x), active_segment_width_sum(other.active_segment_width_sum),
          width_weighted_level_sum(other.width_weighted_level_sum) {

        for (auto it=active_segments.begin(); it!=active_segments.end(); ++it)
            active_list_position_by_segment[*it]=it;
    }
    Skyline& operator=(const Skyline& other) {
        if (this != &other) { Skyline copy(other); *this=std::move(copy); }
        return *this;
    }

    Skyline(Skyline&& other) : Skyline() { swap_state(other); }
    Skyline& operator=(Skyline&& other) {
        if (this != &other) {
            Skyline moved(std::move(other));
            swap_state(moved);
        }
        return *this;
    }

    bool empty() const { return lowest_segment_heap.empty(); }

    int add_segment(int x, int width, int y) {
        int id = next_segment_id++;
        if ((int)segments.size() <= id) segments.resize(id + 1);
        segments[id] = SkylineSegment{id, x, width, y, true};
        active_list_position_by_segment.resize(segments.size());
        heap_position_by_segment.resize(segments.size(), no_heap_position);

        auto position=active_segments.end();
        auto left=right_endpoint_to_segment.find(x);
        auto right=left_endpoint_to_segment.find(x+width);
        if (left!=right_endpoint_to_segment.end() && alive(left->second)
            && segments[left->second].x < x) {
            position=std::next(active_list_position_by_segment[left->second]);
        } else if (right!=left_endpoint_to_segment.end() && alive(right->second)
                   && x < segments[right->second].x) {
            position=active_list_position_by_segment[right->second];
        } else {
            auto successor=segments_ordered_by_x.lower_bound({x,id});
            if (successor!=segments_ordered_by_x.end()) position=active_list_position_by_segment[successor->second];
        }
        active_list_position_by_segment[id]=active_segments.insert(position,id);
        segments_ordered_by_x.emplace(make_pair(x,id),id);
        active_segment_width_sum += width;
        width_weighted_level_sum += 1LL * width * y;
        heap_position_by_segment[id]=lowest_segment_heap.size();
        lowest_segment_heap.push_back(id);
        sift_up(lowest_segment_heap.size()-1);
        left_endpoint_to_segment[x] = id;
        right_endpoint_to_segment[x + width] = id;
        return id;
    }

    bool alive(int id) const { return id >= 0 && id < (int)segments.size() && segments[id].alive; }

    void remove_segment(int id) {
        if (!alive(id)) return;
        auto &s = segments[id];
        remove_from_heap(id);
        active_segments.erase(active_list_position_by_segment[id]);
        active_list_position_by_segment[id]=list<int>::iterator{};
        segments_ordered_by_x.erase({s.x,id});
        active_segment_width_sum -= s.width;
        width_weighted_level_sum -= 1LL * s.width * s.y;
        auto itx = left_endpoint_to_segment.find(s.x);
        if (itx != left_endpoint_to_segment.end() && itx->second == id) left_endpoint_to_segment.erase(itx);
        auto itxw = right_endpoint_to_segment.find(s.x + s.width);
        if (itxw != right_endpoint_to_segment.end() && itxw->second == id) right_endpoint_to_segment.erase(itxw);
        s.alive = false;
    }

    optional<LowestSkylineGap> extract_lowest_gap() {
        if (lowest_segment_heap.empty()) return nullopt;
        int id=lowest_segment_heap.front();
        auto s = segments[id];
        int left = -1, right = -1;
        auto lit = right_endpoint_to_segment.find(s.x);
        if (lit != right_endpoint_to_segment.end() && alive(lit->second)) left = lit->second;
        auto rit = left_endpoint_to_segment.find(s.x + s.width);
        if (rit != left_endpoint_to_segment.end() && alive(rit->second)) right = rit->second;
        int hl = left >= 0 ? segments[left].y - s.y : INF;
        int hr = right >= 0 ? segments[right].y - s.y : INF;
        remove_segment(id);
        return LowestSkylineGap{id, left, right, hl, hr, s.width, 0, false};
    }

    long long free_area_above_skyline(int placement_length_limit) const {

        return 1LL * placement_length_limit * active_segment_width_sum - width_weighted_level_sum;
    }

private:
    void swap_state(Skyline& other) noexcept {
        std::swap(next_segment_id,other.next_segment_id);
        segments.swap(other.segments);
        active_segments.swap(other.active_segments);
        active_list_position_by_segment.swap(other.active_list_position_by_segment);
        lowest_segment_heap.swap(other.lowest_segment_heap);
        heap_position_by_segment.swap(other.heap_position_by_segment);
        left_endpoint_to_segment.swap(other.left_endpoint_to_segment);
        right_endpoint_to_segment.swap(other.right_endpoint_to_segment);
        segments_ordered_by_x.swap(other.segments_ordered_by_x);
        std::swap(active_segment_width_sum,other.active_segment_width_sum);
        std::swap(width_weighted_level_sum,other.width_weighted_level_sum);
    }
    static constexpr size_t no_heap_position=std::numeric_limits<size_t>::max();
    bool heap_less(int a,int b) const {
        const auto& x=segments[a]; const auto& y=segments[b];
        return std::tie(x.y,x.x,x.id)<std::tie(y.y,y.x,y.id);
    }
    void swap_heap(size_t a,size_t b) {
        std::swap(lowest_segment_heap[a],lowest_segment_heap[b]);
        heap_position_by_segment[lowest_segment_heap[a]]=a;
        heap_position_by_segment[lowest_segment_heap[b]]=b;
    }
    void sift_up(size_t i) {
        while (i>0) {
            size_t p=(i-1)/2;
            if (!heap_less(lowest_segment_heap[i],lowest_segment_heap[p])) break;
            swap_heap(i,p); i=p;
        }
    }
    void sift_down(size_t i) {
        while (2*i+1<lowest_segment_heap.size()) {
            size_t child=2*i+1;
            if (child+1<lowest_segment_heap.size() && heap_less(lowest_segment_heap[child+1],lowest_segment_heap[child])) ++child;
            if (!heap_less(lowest_segment_heap[child],lowest_segment_heap[i])) break;
            swap_heap(i,child); i=child;
        }
    }
    void remove_from_heap(int id) {
        size_t i=heap_position_by_segment[id],last=lowest_segment_heap.size()-1;
        if (i!=last) swap_heap(i,last);
        lowest_segment_heap.pop_back();
        heap_position_by_segment[id]=no_heap_position;
        if (i<lowest_segment_heap.size()) {
            if (i>0 && heap_less(lowest_segment_heap[i],lowest_segment_heap[(i-1)/2])) sift_up(i);
            else sift_down(i);
        }
    }
};

struct PrioritySegmentTree {
    int leaf_capacity = 0, entry_count = 0;
    vector<pair<int,int>> tree;
    PrioritySegmentTree() = default;
    explicit PrioritySegmentTree(const vector<pair<int,int>>& data) { build(data); }
    void build(const vector<pair<int,int>>& data) {
        entry_count = (int)data.size();
        leaf_capacity = 1; while (leaf_capacity < max(1, entry_count)) leaf_capacity <<= 1;
        tree.assign(2*leaf_capacity, {INF, -1});
        for (int i = 0; i < entry_count; ++i) tree[leaf_capacity+i] = data[i];
        for (int i = leaf_capacity-1; i >= 1; --i) tree[i] = min(tree[2*i], tree[2*i+1]);
    }
    void update_priority(int entry_position, int priority_rank, int footprint_id) {
        if (entry_position < 0 || entry_position >= entry_count) return;
        int i = leaf_capacity + entry_position;
        tree[i] = {priority_rank, footprint_id};
        for (i >>= 1; i >= 1; i >>= 1) {
            tree[i] = min(tree[2*i], tree[2*i+1]);
            if (i == 1) break;
        }
    }
    pair<int,int> query_min_priority(int first_position, int last_position) const {
        if (first_position > last_position || first_position < 0 || last_position >= entry_count || entry_count == 0) return {INF, -1};
        first_position += leaf_capacity; last_position += leaf_capacity;
        pair<int,int> minimum_priority = {INF, -1};
        while (first_position <= last_position) {
            if (first_position & 1) minimum_priority = min(minimum_priority, tree[first_position++]);
            if (!(last_position & 1)) minimum_priority = min(minimum_priority, tree[last_position--]);
            first_position >>= 1; last_position >>= 1;
        }
        return minimum_priority;
    }
};

static int first_descending_side_within_limit(const vector<int>& ordered_dimensions, int dimension_limit) {
    int lo = 0, hi = (int)ordered_dimensions.size();
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (ordered_dimensions[mid] <= dimension_limit) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}
static int first_shorter_side_at_least(const vector<tuple<int,int,int>>& ordered_dimensions, int dimension_limit) {
    int lo = 0, hi = (int)ordered_dimensions.size();
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (get<0>(ordered_dimensions[mid]) >= dimension_limit) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

struct DimensionPairHash {
    size_t operator()(const pair<int,int>& key) const noexcept {

        const uint64_t mixed=uint64_t(uint32_t(key.first))*0x9e3779b185ebca87ULL
                            ^ uint32_t(key.second);
        return static_cast<size_t>(mixed^(mixed>>32));
    }
};

class DimensionPairIndexD1 {
public:
    unordered_map<pair<int,int>, vector<int>, DimensionPairHash> data;
    unordered_set<int> placed_footprints;
    mutable unordered_map<pair<int,int>, size_t, DimensionPairHash> cursors;
    int unplaced_footprint_count = 0;

    void build(const vector<StackFootprint>& footprints) {
        data.clear(); placed_footprints.clear(); cursors.clear(); unplaced_footprint_count = (int)footprints.size();
        for (const auto &it : footprints) {
            pair<int,int> original{it.length, it.width};
            pair<int,int> rev{it.width, it.length};
            pair<int,int> key = data.count(rev) ? rev : original;
            data[key].push_back(it.id);
        }
    }
    optional<int> first_unplaced_footprint(pair<int,int> key) const {
        auto it = data.find(key);
        if (it == data.end()) return nullopt;
        if (!it->second.empty() && !placed_footprints.count(it->second.front())) return it->second.front();
        auto& p=cursors[key];
        while (p<it->second.size() && placed_footprints.count(it->second[p])) ++p;
        if (p<it->second.size()) return it->second[p];
        return nullopt;
    }
    void mark_footprint_placed(int id) {
        if (placed_footprints.insert(id).second) --unplaced_footprint_count;
    }
};

class EdgeDimensionIndexD2 {
public:
    struct DimInfo {
        vector<int> footprint_ids;
        vector<int> other_side_lengths;
        PrioritySegmentTree priority_tree;
        map<int,int> position_by_footprint;
    };
    map<int, DimInfo> data;
    map<long long,int> position_by_side_and_footprint;
    map<int, StackFootprint> footprint_by_id;
    static long long key(int dim, int id) { return (static_cast<long long>(dim) << 32) ^ (unsigned)id; }

    void build(const vector<StackFootprint>& footprints, const map<int,int>& sequence_priority_rank) {
        data.clear(); position_by_side_and_footprint.clear(); footprint_by_id.clear();
        map<int, vector<tuple<int,int,int>>> groups;
        for (auto &it : footprints) {
            footprint_by_id[it.id] = it;
            unordered_set<int> seen;
            vector<pair<int,int>> dims{{it.length,it.width},{it.width,it.length}};
            for (auto [dim, other] : dims) {
                if (seen.insert(dim).second) groups[dim].push_back({it.id, other, sequence_priority_rank.at(it.id)});
            }
        }
        for (auto &kv : groups) {
            int dim = kv.first;
            auto group = kv.second;
            sort(group.begin(), group.end(), [](auto &a, auto &b){
                if (get<1>(a) != get<1>(b)) return get<1>(a) > get<1>(b);
                return get<2>(a) < get<2>(b);
            });
            DimInfo info;
            vector<pair<int,int>> st_data;
            for (int i=0;i<(int)group.size();++i) {
                int id=get<0>(group[i]), other=get<1>(group[i]), orig=get<2>(group[i]);
                info.footprint_ids.push_back(id); info.other_side_lengths.push_back(other); info.position_by_footprint[id]=i;
                st_data.push_back({orig,id});
                position_by_side_and_footprint[key(dim,id)] = i;
            }
            info.priority_tree.build(st_data);
            data[dim] = std::move(info);
        }
    }
    bool has_side_length(int dim) const { return data.find(dim) != data.end(); }
    optional<int> first_eligible_footprint(int matching_side, int other_side_limit) {
        auto it = data.find(matching_side); if (it == data.end()) return nullopt;
        DimInfo &info = it->second;
        int p = first_descending_side_within_limit(info.other_side_lengths, other_side_limit);
        if (p == (int)info.other_side_lengths.size()) return nullopt;
        auto [val,id] = info.priority_tree.query_min_priority(p, (int)info.footprint_ids.size()-1);
        if (val >= INF) return nullopt;
        return id;
    }
    vector<pair<int,int>> first_k_eligible_footprints(int matching_side, int other_side_limit, int candidate_limit=20) {
        vector<pair<int,int>> ans;
        auto it = data.find(matching_side); if (it == data.end()) return ans;
        DimInfo &info = it->second;
        int p = first_descending_side_within_limit(info.other_side_lengths, other_side_limit);
        if (p == (int)info.other_side_lengths.size()) return ans;
        vector<tuple<int,int,int>> removed;
        int end = (int)info.footprint_ids.size()-1;
        for (int c=0;c<candidate_limit;++c) {
            auto [val,id] = info.priority_tree.query_min_priority(p,end);
            if (val >= INF || id < 0) break;
            int idx = info.position_by_footprint[id];
            ans.push_back({id, info.other_side_lengths[idx]});
            info.priority_tree.update_priority(idx, INF, id);
            removed.push_back({idx,val,id});
        }
        for (auto [idx,val,id] : removed) info.priority_tree.update_priority(idx,val,id);
        return ans;
    }
    void mark_footprint_placed(int id) {
        auto im = footprint_by_id.find(id); if (im == footprint_by_id.end()) return;
        vector<int> dims{im->second.length}; if(im->second.width != im->second.length) dims.push_back(im->second.width);
        for (int dim : dims) {
            auto dit = data.find(dim); if (dit == data.end()) continue;
            auto pit = position_by_side_and_footprint.find(key(dim,id)); if (pit == position_by_side_and_footprint.end()) continue;
            int idx = pit->second;
            dit->second.priority_tree.update_priority(idx, INF, id);
            position_by_side_and_footprint.erase(pit);
        }
    }
};

class FeasibleFootprintIndexD3 {
public:
    vector<tuple<int,int,int>> footprints_by_shorter_side;
    map<int,bool> placed_footprints;
    map<int,int> position_by_footprint;
    map<int, StackFootprint> footprint_by_id;
    PrioritySegmentTree priority_tree;
    int unused_shorter_side_cursor = 0;
    int minimum_unused_shorter_side = INF;

    struct Orientation { int width, length, id, priority_rank; };
    vector<Orientation> orientations;
    vector<int> length_order;
    map<int,array<int,2>> orientation_positions;
    PrioritySegmentTree orientation_tree;
    size_t invalid_length_prefix = 0;
    bool orientation_index_ready = false;

    void build(const vector<StackFootprint>& footprints, const map<int,int>& sequence_priority_rank) {
        footprints_by_shorter_side.clear(); placed_footprints.clear(); position_by_footprint.clear(); footprint_by_id.clear();
        unused_shorter_side_cursor = 0; minimum_unused_shorter_side = INF;
        orientations.clear(); length_order.clear(); orientation_positions.clear();
        invalid_length_prefix = 0; orientation_index_ready = false;
        orientation_tree = PrioritySegmentTree{};
        for (auto &it : footprints) {
            footprints_by_shorter_side.push_back({it.shorter_side, it.id, sequence_priority_rank.at(it.id)});
            placed_footprints[it.id] = false; footprint_by_id[it.id] = it;
        }
        sort(footprints_by_shorter_side.begin(), footprints_by_shorter_side.end(), [](auto &a, auto &b){
            if (get<0>(a) != get<0>(b)) return get<0>(a) < get<0>(b);
            return get<2>(a) < get<2>(b);
        });
        vector<pair<int,int>> stdata;
        for (int i=0;i<(int)footprints_by_shorter_side.size();++i) {
            int id=get<1>(footprints_by_shorter_side[i]), priority_rank=get<2>(footprints_by_shorter_side[i]);
            position_by_footprint[id]=i; stdata.push_back({priority_rank,id});
        }
        priority_tree.build(stdata); advance_minimum_unused_shorter_side();
    }
    void build_orientation_index() {

        for (auto [md,id,priority_rank]:footprints_by_shorter_side) {
            const auto& it=footprint_by_id.at(id);
            orientations.push_back({it.width,it.length,it.id,priority_rank});
            orientations.push_back({it.length,it.width,it.id,priority_rank});
        }
        sort(orientations.begin(),orientations.end(),[](const auto& a,const auto& b) {
            return tie(a.width,a.length,a.id)<tie(b.width,b.length,b.id);
        });
        vector<pair<int,int>> oriented_data;
        for (int i=0;i<(int)orientations.size();++i) {
            const auto& o=orientations[i];
            auto [p,added]=orientation_positions.emplace(o.id,array<int,2>{i,-1});
            if (!added) p->second[1]=i;
            length_order.push_back(i);
            oriented_data.push_back({is_footprint_placed(o.id)?INF:o.priority_rank,o.id});
        }
        sort(length_order.begin(),length_order.end(),[&](int a,int b) {
            if (orientations[a].length!=orientations[b].length)
                return orientations[a].length>orientations[b].length;
            return a<b;
        });
        orientation_tree.build(oriented_data);
        orientation_index_ready = true;
    }
    void advance_minimum_unused_shorter_side() {
        minimum_unused_shorter_side = INF;
        while (unused_shorter_side_cursor < (int)footprints_by_shorter_side.size()) {
            int md=get<0>(footprints_by_shorter_side[unused_shorter_side_cursor]), id=get<1>(footprints_by_shorter_side[unused_shorter_side_cursor]);
            if (!placed_footprints[id]) { minimum_unused_shorter_side = md; break; }
            ++unused_shorter_side_cursor;
        }
    }
    int minimum_shorter_side() const { return minimum_unused_shorter_side; }

    bool fits_available_rectangle(const StackFootprint& footprint, int gap_width, int available_length) const {
        int first_side=footprint.length, second_side=footprint.width, longer_side=max(first_side,second_side);
        if (longer_side > gap_width) return longer_side <= available_length;
        return first_side <= available_length || second_side <= available_length;
    }
    optional<int> first_feasible_footprint(int gap_width, int available_length) {
        int short_end=first_shorter_side_at_least(footprints_by_shorter_side,gap_width+1);
        if (short_end==0) return nullopt;
        auto [first_priority_rank,first_id]=priority_tree.query_min_priority(0,short_end-1);
        if (first_priority_rank>=INF || first_id<0) return nullopt;
        if (fits_available_rectangle(footprint_by_id.at(first_id),gap_width,available_length)) return first_id;
        if (!orientation_index_ready) build_orientation_index();

        while (invalid_length_prefix>0 &&
               orientations[length_order[invalid_length_prefix-1]].length<=available_length) {
            int p=length_order[--invalid_length_prefix];
            const auto& o=orientations[p];
            if (!is_footprint_placed(o.id)) orientation_tree.update_priority(p,o.priority_rank,o.id);
        }
        while (invalid_length_prefix<length_order.size() &&
               orientations[length_order[invalid_length_prefix]].length>available_length) {
            int p=length_order[invalid_length_prefix++];
            orientation_tree.update_priority(p,INF,orientations[p].id);
        }
        auto end=upper_bound(orientations.begin(),orientations.end(),gap_width,
            [](int width,const Orientation& o){return width<o.width;});
        if (end==orientations.begin()) return nullopt;
        auto [priority_rank,id]=orientation_tree.query_min_priority(0,int(end-orientations.begin())-1);
        if (priority_rank>=INF || id<0) return nullopt;
        return id;
    }
    void mark_footprint_placed(int id) {
        auto it=placed_footprints.find(id); if (it==placed_footprints.end() || it->second) return;
        it->second = true;
        int p = position_by_footprint[id];
        priority_tree.update_priority(p, INF, id);
        if (orientation_index_ready) {
            auto oriented=orientation_positions.find(id);
            if (oriented!=orientation_positions.end())
                for (int pos:oriented->second) if (pos>=0) orientation_tree.update_priority(pos,INF,id);
        }
        if (minimum_unused_shorter_side != INF && unused_shorter_side_cursor < (int)footprints_by_shorter_side.size() && get<1>(footprints_by_shorter_side[unused_shorter_side_cursor]) == id) advance_minimum_unused_shorter_side();
    }
    bool is_footprint_placed(int id) const { auto it=placed_footprints.find(id); return it!=placed_footprints.end() && it->second; }
};

static optional<vector<pair<int,int>>> find_exact_dimensional_subset(const vector<pair<int,int>>& candidates, int target_dimension) {
    if (target_dimension <= 0 || candidates.empty()) return nullopt;
    long long sum = 0; for (auto &p: candidates) sum += p.second;
    if (sum < target_dimension) return nullopt;
    if (sum == target_dimension) return candidates;
    vector<int> dp(target_dimension+1, -1); dp[0] = -2;
    for (int i=0;i<(int)candidates.size();++i) {
        int candidate_side = candidates[i].second;
        for (int j=target_dimension;j>=candidate_side;--j) {
            if (dp[j-candidate_side] != -1 && dp[j] == -1) {
                dp[j] = i;
                if (j == target_dimension) break;
            }
        }
        if (dp[target_dimension] != -1) break;
    }
    if (dp[target_dimension] == -1) return nullopt;
    vector<pair<int,int>> matched_footprints;
    int cur=target_dimension;
    while(cur>0) { int idx=dp[cur]; matched_footprints.push_back(candidates[idx]); cur -= candidates[idx].second; }
    return matched_footprints;
}

struct SkylineConstructionState {
    vector<StackFootprint> footprints;
    vector<int> footprint_key_order;
    map<int, StackFootprint> footprint_by_id;
    map<int,int> priority_rank_by_footprint;
    map<int,int> rotation_choices;
    map<int,int> placement_side_choices;
    DimensionPairIndexD1 D1;
    EdgeDimensionIndexD2 D2;
    FeasibleFootprintIndexD3 D3;
};

static SkylinePlacement find_single_footprint_fitness3(int hl, int gap_width, DimensionPairIndexD1 &D1) {
    SkylinePlacement r;
    if (hl >= INF) return r;
    if (auto id = D1.first_unplaced_footprint({gap_width,hl})) { r.footprint_ids={*id}; r.w=gap_width; r.l=hl; r.found=true; return r; }
    if (auto id = D1.first_unplaced_footprint({hl,gap_width})) { r.footprint_ids={*id}; r.w=gap_width; r.l=hl; r.found=true; return r; }
    return r;
}
static SkylinePlacement find_single_footprint_fitness2(int hl,int hr,int gap_width,DimensionPairIndexD1 &D1,const map<int,int>& sequence_priority_rank) {
    auto get=[&](int h)->SkylinePlacement{ SkylinePlacement r; if (h>=INF) return r; if(auto id=D1.first_unplaced_footprint({h,gap_width})) {r.footprint_ids={*id}; r.w=gap_width;r.l=h;r.found=true;return r;} if(auto id=D1.first_unplaced_footprint({gap_width,h})) {r.footprint_ids={*id}; r.w=gap_width;r.l=h;r.found=true;return r;} return r; };
    SkylinePlacement a=get(hl), b=get(hr);
    if (a.found && b.found) return sequence_priority_rank.at(a.footprint_ids[0]) < sequence_priority_rank.at(b.footprint_ids[0]) ? a : b;
    if (a.found) return a; return b;
}
static SkylinePlacement compose_vertical_compound_block_to_height(int hl,int hr,int gap_width,EdgeDimensionIndexD2& D2,int candidate_limit=20) {
    vector<pair<int,int>> targets;
    if (hl == hr) { if (hl < INF) targets.push_back({hl,0}); }
    else {
        if (hl < INF) targets.push_back({hl,0}); if (hr < INF) targets.push_back({hr,1});
        sort(targets.begin(), targets.end(), [](auto&a,auto&b){return a.first>b.first;});
    }
    for (auto [target,placement_side] : targets) {
        auto cand = D2.first_k_eligible_footprints(gap_width,target,candidate_limit);
        auto sub = find_exact_dimensional_subset(cand,target);
        if (sub) { SkylinePlacement r; for(auto&p:*sub) r.footprint_ids.push_back(p.first); r.w=gap_width;r.l=target;r.placement_side=placement_side;r.found=true; return r; }
    }
    return {};
}
static SkylinePlacement compose_horizontal_compound_block_to_width(int hl,int hr,int gap_width,EdgeDimensionIndexD2& D2,int candidate_limit=20) {
    vector<int> targets;
    if (hl == hr) { if (hl < INF) targets.push_back(hl); }
    else { if (hl < INF) targets.push_back(hl); if (hr < INF) targets.push_back(hr); sort(targets.rbegin(), targets.rend()); }
    for (int target : targets) {
        auto cand = D2.first_k_eligible_footprints(target,gap_width,candidate_limit);
        auto sub = find_exact_dimensional_subset(cand,gap_width);
        if (sub) { SkylinePlacement r; for(auto&p:*sub) r.footprint_ids.push_back(p.first); r.w=gap_width;r.l=target;r.found=true; return r; }
    }
    return {};
}

static SkylinePlacement find_single_footprint_fitness1_unequal_neighbors(int gap_width,int hl,int hr,EdgeDimensionIndexD2& D2,const map<int,StackFootprint>& footprint_by_id,const map<int,int>& sequence_priority_rank,int available_length) {

    map<int, SkylinePlacement> cand;
    optional<pair<int,SkylinePlacement>> item1;
    if (D2.has_side_length(gap_width)) if (auto id=D2.first_eligible_footprint(gap_width,available_length)) {
        auto it=footprint_by_id.at(*id); SkylinePlacement r; r.footprint_ids={*id}; r.w=gap_width; r.l=(it.length==gap_width?it.width:it.length); r.placement_side=0; r.found=true; item1=make_pair(*id,r);
    }
    if (hl < INF && D2.has_side_length(hl)) if (auto id=D2.first_eligible_footprint(hl,gap_width)) {
        auto it=footprint_by_id.at(*id); SkylinePlacement r; r.footprint_ids={*id}; r.w=(it.length==hl?it.width:it.length); r.l=hl; r.placement_side=0; r.found=true; cand[*id]=r;
    }
    if (hr < INF && D2.has_side_length(hr)) if (auto id=D2.first_eligible_footprint(hr,gap_width)) {
        auto it=footprint_by_id.at(*id); SkylinePlacement r; r.footprint_ids={*id}; r.w=(it.length==hr?it.width:it.length); r.l=hr; r.placement_side=1; r.found=true; cand[*id]=r;
    }
    if(item1) cand[item1->first]=item1->second;
    if (cand.empty()) return {};
    int best=-1; for(auto &kv:cand){ if(best<0 || sequence_priority_rank.at(kv.first)<sequence_priority_rank.at(best)) best=kv.first; }
    return cand[best];
}
static SkylinePlacement find_single_footprint_fitness1_equal_neighbors(int gap_width,int hl,EdgeDimensionIndexD2& D2,const map<int,StackFootprint>& footprint_by_id,const map<int,int>& sequence_priority_rank,int available_length) {

    SkylinePlacement fit0, fit1;
    if (D2.has_side_length(gap_width)) if (auto id=D2.first_eligible_footprint(gap_width,available_length)) { auto it=footprint_by_id.at(*id); fit1.footprint_ids={*id}; fit1.w=gap_width; fit1.l=(it.length==gap_width?it.width:it.length); fit1.placement_side=0; fit1.found=true; }
    if (hl < INF && D2.has_side_length(hl)) if (auto id=D2.first_eligible_footprint(hl,gap_width)) { auto it=footprint_by_id.at(*id); fit0.footprint_ids={*id}; fit0.w=(it.length==hl?it.width:it.length); fit0.l=hl; fit0.placement_side=0; fit0.found=true; }
    if(!fit0.found && !fit1.found) return {};
    if(fit0.found && fit1.found) {
        int id0=fit0.footprint_ids[0], id1=fit1.footprint_ids[0];
        if(sequence_priority_rank.at(id0) <= sequence_priority_rank.at(id1)) return fit0;
        return fit1;
    }
    return fit0.found ? fit0 : fit1;
}
static SkylinePlacement compose_fallback_compound_block(int hl,int hr,int gap_width,EdgeDimensionIndexD2& D2,FeasibleFootprintIndexD3& D3,const map<int,StackFootprint>& footprint_by_id,int available_length) {
    auto fid = D3.first_feasible_footprint(gap_width,available_length);
    if (!fid) return {};
    auto item=footprint_by_id.at(*fid);
    vector<int> heights{max(item.length,item.width), min(item.length,item.width)};
    for (int h : heights) {
        auto cand=D2.first_k_eligible_footprints(h,gap_width,20);
        auto sub=find_exact_dimensional_subset(cand,gap_width);
        if (sub) { SkylinePlacement r; for(auto&p:*sub) r.footprint_ids.push_back(p.first); r.w=gap_width; r.l=h; r.placement_side=0; r.found=true; return r; }
    }
    vector<int> v; for(int h:heights) if(h<=gap_width) v.push_back(h); sort(v.begin(),v.end());
    for(int h:v) { auto r=compose_vertical_compound_block_to_height(hl,hr,h,D2); if(r.found) return r; }
    return {};
}
static SkylinePlacement choose_single_footprint_fitness0_orientation(int chosen_id,int gap_width,const map<int,StackFootprint>& footprint_by_id,const map<int,int>& rotation_choices,const map<int,int>& placement_side_choices,int placement_side,int available_length) {
    SkylinePlacement r; r.placement_side=placement_side;
    auto itm_it = footprint_by_id.find(chosen_id);
    if (itm_it == footprint_by_id.end()) return r;
    auto item=itm_it->second; int width=item.width, length=item.length;
    int rot=rotation_choices.at(chosen_id);
    if (rot==1) {
        if (length<=gap_width && width<=available_length) { r.w=length; r.l=width; }
        else { r.w=width; r.l=length; }
    } else {
        if (width<=gap_width && length<=available_length) { r.w=width; r.l=length; }
        else { r.w=length; r.l=width; }
    }
    if (placement_side_choices.at(chosen_id)==0) r.placement_side=1;
    r.footprint_ids={chosen_id}; r.found=true; return r;
}

static void raise_and_merge_skyline_gap(Skyline& skyline, const LowestSkylineGap& g) {
    const int mid = g.segment_id, lid = g.left_segment_id, rid = g.right_segment_id;
    const SkylineSegment minseg = skyline.segments[mid];
    bool hasL = skyline.alive(lid), hasR = skyline.alive(rid);
    if (hasL && hasR) {
        auto L=skyline.segments[lid], R=skyline.segments[rid];
        if (L.y < R.y) { skyline.remove_segment(lid); skyline.add_segment(L.x, L.width + minseg.width, L.y); }
        else if (L.y > R.y) { skyline.remove_segment(rid); skyline.add_segment(minseg.x, minseg.width + R.width, R.y); }
        else { skyline.remove_segment(lid); skyline.remove_segment(rid); skyline.add_segment(L.x, L.width + minseg.width + R.width, L.y); }
    } else if (hasL) { auto L=skyline.segments[lid]; skyline.remove_segment(lid); skyline.add_segment(L.x, L.width + minseg.width, L.y); }
    else if (hasR) { auto R=skyline.segments[rid]; skyline.remove_segment(rid); skyline.add_segment(minseg.x, minseg.width + R.width, R.y); }
}

static bool remaining_footprint_area_exceeds_free_skyline_area(const Skyline& skyline, int placement_length_limit, long long remaining_footprint_area) {
    return remaining_footprint_area > skyline.free_area_above_skyline(placement_length_limit);
}

static optional<LowestSkylineGap> select_admissible_lowest_gap(Skyline& skyline, FeasibleFootprintIndexD3& D3, int length_limit, long long remaining_footprint_area, bool prune_by_remaining_area) {
    while (true) {
        auto opt = skyline.extract_lowest_gap(); if(!opt) return nullopt;
        auto g = *opt;
        g.available_length = length_limit - skyline.segments[g.segment_id].y;
        if (g.gap_width < D3.minimum_shorter_side()) {
            raise_and_merge_skyline_gap(skyline,g);
            if (prune_by_remaining_area && remaining_footprint_area_exceeds_free_skyline_area(skyline, length_limit, remaining_footprint_area)) { g.area_pruning_triggered=true; return g; }
        } else return g;
    }
}

static long long apply_skyline_placement(SkylineConstructionState& construction_state, Skyline& skyline, const LowestSkylineGap& gap, const SkylinePlacement& placement, vector<int>& footprint_order, long long remaining_footprint_area, bool track_remaining_area=true, vector<PlacedFootprintBlock>* placed_rects=nullptr) {
    for (int id : placement.footprint_ids) {
        footprint_order.push_back(id);
        construction_state.D1.mark_footprint_placed(id); construction_state.D2.mark_footprint_placed(id); construction_state.D3.mark_footprint_placed(id);
    }
    if (track_remaining_area) remaining_footprint_area -= 1LL * placement.w * placement.l;
    const SkylineSegment minseg = skyline.segments[gap.segment_id];
    int placement_top_y = minseg.y + placement.l;
    int rem_w = minseg.width - placement.w;
    bool place_on_left = (placement.placement_side == 0);
    int left_x = place_on_left ? minseg.x : (minseg.x + rem_w);
    int bottom_y = minseg.y;
    if (placed_rects != nullptr) {
        PlacedFootprintBlock r; r.x=left_x; r.y=bottom_y; r.w=placement.w; r.h=placement.l; r.footprint_ids=placement.footprint_ids;
        placed_rects->push_back(std::move(r));
    }
    if (rem_w > 0) {
        int x_remain = place_on_left ? minseg.x + placement.w : minseg.x;
        skyline.add_segment(x_remain, rem_w, minseg.y);
    }
    bool hasL=skyline.alive(gap.left_segment_id), hasR=skyline.alive(gap.right_segment_id);
    if (hasL && hasR && placement_top_y == skyline.segments[gap.left_segment_id].y && placement_top_y == skyline.segments[gap.right_segment_id].y && rem_w == 0) {
        auto L=skyline.segments[gap.left_segment_id], R=skyline.segments[gap.right_segment_id]; skyline.remove_segment(gap.left_segment_id); skyline.remove_segment(gap.right_segment_id); skyline.add_segment(L.x, L.width + placement.w + R.width, L.y);
    } else if (hasL && placement_top_y == skyline.segments[gap.left_segment_id].y && rem_w > 0 && place_on_left) {
        auto L=skyline.segments[gap.left_segment_id]; skyline.remove_segment(gap.left_segment_id); skyline.add_segment(L.x, L.width + placement.w, L.y);
    } else if (hasR && placement_top_y == skyline.segments[gap.right_segment_id].y && rem_w > 0 && !place_on_left) {
        auto R=skyline.segments[gap.right_segment_id]; skyline.remove_segment(gap.right_segment_id); skyline.add_segment(minseg.x + rem_w, placement.w + skyline.segments[gap.right_segment_id].width, R.y);
    } else {
        int x_above = place_on_left ? minseg.x : minseg.x + rem_w;
        skyline.add_segment(x_above, placement.w, placement_top_y);
    }
    return remaining_footprint_area;
}

struct SkylineConstructionResult { bool feasible=false; int used_length=0; vector<int> footprint_order; vector<int> loaded_footprint_ids; vector<PlacedFootprintBlock> placed_rects; };

static Skyline rebuild_skyline_from_placed_blocks(int pallet_width, const vector<PlacedFootprintBlock>& placed_blocks) {
    Skyline out;
    if (placed_blocks.empty()) { out.add_segment(0,pallet_width,0); return out; }
    vector<int> xs; xs.push_back(0); xs.push_back(pallet_width);
    struct Ev { int x; int typ; int h; };
    vector<Ev> events;
    for (const auto& r: placed_blocks) {
        int x=max(0,min(pallet_width,r.x));
        int xr=max(0,min(pallet_width,r.x+r.w));
        if (xr<=x) continue;
        int top=r.y+r.h;
        xs.push_back(x); xs.push_back(xr);
        events.push_back({x,1,top});
        events.push_back({xr,0,top});
    }
    sort(xs.begin(), xs.end()); xs.erase(unique(xs.begin(), xs.end()), xs.end());
    sort(events.begin(), events.end(), [](const Ev&a,const Ev&b){ if(a.x!=b.x) return a.x<b.x; return a.typ<b.typ; });
    priority_queue<int> pq; pq.push(0);
    map<int,int> removed;
    int ei=0, ne=(int)events.size();
    vector<tuple<int,int,int>> segments;
    for(size_t i=0;i+1<xs.size();++i){
        int a=xs[i], b=xs[i+1]; if(b<=a) continue;
        while(ei<ne && events[ei].x<=a){
            auto e=events[ei++];
            if(e.typ==1) pq.push(e.h);
            else removed[e.h]++;
        }
        while(!pq.empty()){
            int h=pq.top(); auto it=removed.find(h);
            if(it!=removed.end() && it->second>0){ pq.pop(); if(--it->second==0) removed.erase(it); }
            else break;
        }
        int h=pq.empty()?0:pq.top();
        segments.emplace_back(a,b-a,h);
    }
    vector<tuple<int,int,int>> merged;
    for(auto [x,w,y]:segments){
        if(!merged.empty() && get<2>(merged.back())==y && get<0>(merged.back())+get<1>(merged.back())==x){
            get<1>(merged.back()) += w;
        } else merged.emplace_back(x,w,y);
    }
    for(auto [x,w,y]:merged) out.add_segment(x,w,y);
    if(out.empty()) out.add_segment(0,pallet_width,0);
    return out;
}

template<class RNG>
static SkylinePlacement choose_skyline_placement(int gap_width, int hl, int hr, int pallet_width, int available_length, SkylineConstructionState& construction_state, RNG& rng){
    SkylinePlacement p; int placement_side=0;
    auto try_single_fitness3=[&](){ return find_single_footprint_fitness3(hl,gap_width,construction_state.D1); };
    auto try_single_fitness2=[&](){ return find_single_footprint_fitness2(hl,hr,gap_width,construction_state.D1,construction_state.priority_rank_by_footprint); };
    auto try_vertical_compound_block=[&](){ return compose_vertical_compound_block_to_height(hl,hr,gap_width,construction_state.D2); };
    auto try_horizontal_compound_block=[&](){ return compose_horizontal_compound_block_to_width(hl,hr,gap_width,construction_state.D2); };
    auto try_single_unequal_neighbors=[&](){ return find_single_footprint_fitness1_unequal_neighbors(gap_width,hl,hr,construction_state.D2,construction_state.footprint_by_id,construction_state.priority_rank_by_footprint,available_length); };
    auto try_single_equal_neighbors=[&](){ return find_single_footprint_fitness1_equal_neighbors(gap_width,hl,construction_state.D2,construction_state.footprint_by_id,construction_state.priority_rank_by_footprint,available_length); };
    auto try_fallback_compound_block=[&](){ return compose_fallback_compound_block(hl,hr,gap_width,construction_state.D2,construction_state.D3,construction_state.footprint_by_id,available_length); };

    auto try_single_fitness0=[&](){
        int candidate_gap_width = gap_width;
        auto footprint_id = construction_state.D3.first_feasible_footprint(candidate_gap_width,available_length);
        if(!footprint_id) { SkylinePlacement r; r.placement_side=placement_side; return r; }
        (void)rng.random();
        return choose_single_footprint_fitness0_orientation(*footprint_id,candidate_gap_width,construction_state.footprint_by_id,construction_state.rotation_choices,construction_state.placement_side_choices,placement_side,available_length);
    };

    if (hl != hr && gap_width != pallet_width) {
        p=try_single_fitness2();
        if(!p.found) p=try_vertical_compound_block();
        if(!p.found) p=try_horizontal_compound_block();
        if(!p.found) p=try_single_unequal_neighbors();

        if(!p.found) p=try_fallback_compound_block();
        if(!p.found) p=try_single_fitness0();
    } else if (hl == hr && gap_width != pallet_width) {
        p=try_single_fitness3();
        if(!p.found) p=try_vertical_compound_block();
        if(!p.found) p=try_horizontal_compound_block();
        if(!p.found) p=try_single_equal_neighbors();

        if(!p.found) p=try_fallback_compound_block();
        if(!p.found) p=try_single_fitness0();
    } else if (gap_width == pallet_width) {
        p=try_fallback_compound_block();
        if(!p.found) p=try_single_fitness0();
    }
    return p;
}

template<class RNG>
static SkylineConstructionResult construct_skyline_layout(SkylineConstructionState& construction_state, int pallet_width, Skyline skyline, int initial_used_length, int length_limit, long long total_footprint_area, RNG& rng, bool prune_by_remaining_area=false, vector<PlacedFootprintBlock>* placed_rects=nullptr) {
    vector<int> footprint_order;
    int used_length = initial_used_length; long long remaining_footprint_area = total_footprint_area;
    bool feasible = true;
    while (construction_state.D1.unplaced_footprint_count > 0) {
        check_skyline_stop();

        SkylinePlacement p;
        auto optg = select_admissible_lowest_gap(skyline, construction_state.D3, length_limit, remaining_footprint_area, prune_by_remaining_area);
        if (!optg) { feasible=false; break; }
        auto g=*optg;
        if (g.area_pruning_triggered) break;
        int gap_width = g.gap_width, available_length = g.available_length, hl = g.hl, hr = g.hr;
        p = choose_skyline_placement(gap_width,hl,hr,pallet_width,available_length,construction_state,rng);

        if (p.found && p.l > available_length) p.found=false;
        if (p.found) {
            const SkylineSegment minseg = skyline.segments[g.segment_id];
            int placement_top_length = minseg.y + p.l;
            if (placement_top_length > length_limit) break;
            used_length = max(used_length, placement_top_length);
            remaining_footprint_area = apply_skyline_placement(construction_state, skyline, g, p, footprint_order, remaining_footprint_area, true, placed_rects);
        } else if (!p.found && gap_width == pallet_width) {
            break;
        } else {
            raise_and_merge_skyline_gap(skyline,g);
            if (prune_by_remaining_area && remaining_footprint_area_exceeds_free_skyline_area(skyline, length_limit, remaining_footprint_area)) break;
        }
    }
    vector<int> loaded_footprint_ids = footprint_order;

    if ((int)footprint_order.size() != (int)construction_state.priority_rank_by_footprint.size()) {
        feasible=false;
        for (int pid : construction_state.footprint_key_order) if (!construction_state.D3.is_footprint_placed(pid)) footprint_order.push_back(pid);
    }
    SkylineConstructionResult sr; sr.feasible=feasible; sr.used_length=used_length; sr.footprint_order=std::move(footprint_order); sr.loaded_footprint_ids=std::move(loaded_footprint_ids);
    if(placed_rects) sr.placed_rects=*placed_rects;
    return sr;
}

template<class RNG>
static SkylineConstructionResult construct_fresh_skyline_layout(SkylineConstructionState& construction_state, int pallet_width, int length_limit, long long total_footprint_area, RNG& rng, bool prune_by_remaining_area=false, vector<PlacedFootprintBlock>* placed_rects=nullptr) {

    Skyline skyline; skyline.add_segment(0,pallet_width,0);
    return construct_skyline_layout(construction_state,pallet_width,std::move(skyline),0,length_limit,total_footprint_area,rng,prune_by_remaining_area,placed_rects);
}

static bool all_footprints_rotation_equivalent(const vector<StackFootprint>& footprints){

    if(footprints.empty()) return true;
    int a=min(footprints[0].length, footprints[0].width), b=max(footprints[0].length, footprints[0].width);
    for(const auto& it: footprints){
        if(min(it.length,it.width)!=a || max(it.length,it.width)!=b) return false;
    }
    return true;
}

static vector<StackFootprint> sort_footprints_for_initial_sequence(const vector<StackFootprint>& footprints, int initial_sequence_rule){
    vector<StackFootprint> sorted=footprints;
    stable_sort(sorted.begin(), sorted.end(), [&](const StackFootprint& a, const StackFootprint& b){
        long long ka=0,kb=0;
        switch(initial_sequence_rule){
            case 0: ka=1LL*a.length*a.width; kb=1LL*b.length*b.width; break;
            case 1: ka=1LL*a.length*a.length + 1LL*a.width*a.width; kb=1LL*b.length*b.length + 1LL*b.width*b.width; break;
            case 2: ka=max(a.length,a.width); kb=max(b.length,b.width); break;
            case 3: ka=2LL*(a.length+a.width); kb=2LL*(b.length+b.width); break;
            case 4: ka=a.length; kb=b.length; break;
            default: ka=a.width; kb=b.width; break;
        }
        if(ka!=kb) return ka>kb;
        return a.id<b.id;
    });
    return sorted;
}

struct PartTypeData {
    int w=0,l=0,mandatory_stack_count=0,candidate_optional_stack_count=0;
    vector<long long> cumulative_optional_values{0};
    long long optional_value_baseline=0;
};

static long long checked_add_int64(long long a,long long b) {
    if((b>0 && a>LLONG_MAX-b)||(b<0 && a<LLONG_MIN-b))
        throw overflow_error("Optional value arithmetic overflow");
    return a+b;
}
static long long optional_value_at_count(const PartTypeData& part_type,int optional_count) {
    if(optional_count<0||optional_count>part_type.candidate_optional_stack_count||part_type.cumulative_optional_values.size()!=size_t(part_type.candidate_optional_stack_count)+1)
        throw runtime_error("Invalid optional value table or optional count");
    return part_type.cumulative_optional_values[optional_count];
}
static int best_optional_count_within_limit(const PartTypeData& part_type,int optional_count_limit) {
    if(optional_count_limit<0||optional_count_limit>part_type.candidate_optional_stack_count)throw runtime_error("Invalid optional value count limit");
    int best=0;
    for(int optional_count=1;optional_count<=optional_count_limit;++optional_count)if(optional_value_at_count(part_type,optional_count)>=optional_value_at_count(part_type,best))best=optional_count;
    return best;
}

struct EvaluatedFootprintBlock {
    int part_type_index = -1;
    bool is_optional = false;
    int x = 0;
    int y = 0;
    int w = 0;
    int h = 0;
    vector<int> footprint_ids;
};

struct PackingEvaluationOptions {
    bool run_static_precheck = true;
};

struct PalletPackingResult {
    bool feasible=false;
    long long optional_value=0;
    vector<int> loaded_mandatory_count_by_part_type;
    vector<int> loaded_optional_count_by_part_type;
    vector<EvaluatedFootprintBlock> placed_rects;
    bool static_lb_infeasible=false;
};

static vector<EvaluatedFootprintBlock> convert_blocks_to_evaluated_layout(
    const vector<PlacedFootprintBlock>& placed_blocks,
    const vector<PartTypeData>& part_types,
    const vector<int>& part_type_by_footprint,
    bool split_by_type_mandatory_count,
    bool fixed_optional_flag)
{
    vector<EvaluatedFootprintBlock> out;
    vector<int> seen(part_types.size(), 0);
    for (const auto& r : placed_blocks) {
        if (r.footprint_ids.empty()) continue;
        int id = r.footprint_ids.front();
        int part_type_index = (id >= 0 && id < (int)part_type_by_footprint.size()) ? part_type_by_footprint[id] : -1;
        EvaluatedFootprintBlock pr;
        pr.part_type_index = part_type_index;
        pr.x = r.x; pr.y = r.y; pr.w = r.w; pr.h = r.h;
        pr.footprint_ids = r.footprint_ids;
        if (part_type_index >= 0 && part_type_index < (int)part_types.size()) {
            const int rank = seen[part_type_index]++;
            pr.is_optional = split_by_type_mandatory_count ? (rank >= part_types[part_type_index].mandatory_stack_count) : fixed_optional_flag;
        } else {
            pr.is_optional = fixed_optional_flag;
        }
        out.push_back(std::move(pr));
    }
    return out;
}

static vector<int> count_loaded_footprints_by_part_type(const vector<int>& loaded_footprint_ids, const vector<int>& part_type_by_footprint, size_t part_type_count) {
    vector<int> loaded_counts(part_type_count, 0);
    for (int id : loaded_footprint_ids) {
        if (id >= 0 && id < (int)part_type_by_footprint.size()) {
            int part_type_index = part_type_by_footprint[id];
            if (part_type_index >= 0 && part_type_index < (int)part_type_count) loaded_counts[part_type_index]++;
        }
    }
    return loaded_counts;
}

struct PythonCompatibleRng {
    static constexpr int N = 624;
    static constexpr int M = 397;
    static constexpr uint32_t MATRIX_A = 0x9908b0dfU;
    static constexpr uint32_t UPPER_MASK = 0x80000000U;
    static constexpr uint32_t LOWER_MASK = 0x7fffffffU;
    array<uint32_t, N> mt{};
    int index = N + 1;

    explicit PythonCompatibleRng(const string& seed_text) { seed_from_decimal_string(seed_text); }

    void init_genrand(uint32_t s) {
        mt[0] = s & 0xffffffffU;
        for (index = 1; index < N; ++index) {
            mt[index] = (uint32_t)(1812433253U * (mt[index-1] ^ (mt[index-1] >> 30)) + index);
            mt[index] &= 0xffffffffU;
        }
    }

    void init_by_array(const vector<uint32_t>& init_key) {
        init_genrand(19650218U);
        int i = 1, j = 0;
        int key_length = (int)init_key.size();
        int k = (N > key_length ? N : key_length);
        for (; k; --k) {
            uint32_t prev = mt[i-1];
            mt[i] = (uint32_t)((mt[i] ^ ((prev ^ (prev >> 30)) * 1664525U)) + init_key[j] + (uint32_t)j);
            mt[i] &= 0xffffffffU;
            ++i; ++j;
            if (i >= N) { mt[0] = mt[N-1]; i = 1; }
            if (j >= key_length) j = 0;
        }
        for (k = N - 1; k; --k) {
            uint32_t prev = mt[i-1];
            mt[i] = (uint32_t)((mt[i] ^ ((prev ^ (prev >> 30)) * 1566083941U)) - (uint32_t)i);
            mt[i] &= 0xffffffffU;
            ++i;
            if (i >= N) { mt[0] = mt[N-1]; i = 1; }
        }
        mt[0] = 0x80000000U;
    }

    static string trim_seed_string(string s) {
        size_t a = 0, b = s.size();
        while (a < b && isspace((unsigned char)s[a])) ++a;
        while (b > a && isspace((unsigned char)s[b-1])) --b;
        return s.substr(a, b-a);
    }

    static vector<uint32_t> decimal_abs_to_le32(string s) {
        s = trim_seed_string(s);
        if (s.empty()) return {0U};
        if (s[0] == '+' || s[0] == '-') s.erase(s.begin());
        size_t p = 0;
        while (p < s.size() && s[p] == '0') ++p;
        s = (p == s.size()) ? string("0") : s.substr(p);
        for (char c : s) if (!isdigit((unsigned char)c)) throw runtime_error("invalid seed integer");
        vector<uint32_t> limbs;
        if (s == "0") return {0U};
        const uint64_t BASE = 4294967296ULL;
        while (s != "0") {
            string q; q.reserve(s.size());
            uint64_t rem = 0;
            for (char c : s) {
                uint64_t cur = rem * 10ULL + (uint64_t)(c - '0');
                uint64_t digit = cur / BASE;
                rem = cur % BASE;
                if (!q.empty() || digit != 0) q.push_back((char)('0' + digit));
            }
            limbs.push_back((uint32_t)rem);
            s = q.empty() ? string("0") : q;
        }
        return limbs;
    }

    void seed_from_decimal_string(const string& seed_text) {
        vector<uint32_t> key = decimal_abs_to_le32(seed_text);
        init_by_array(key);
    }

    uint32_t genrand_uint32() {
        static const uint32_t mag01[2] = {0x0U, MATRIX_A};
        uint32_t y;
        if (index >= N) {
            int kk;
            if (index == N + 1) init_genrand(5489U);
            for (kk = 0; kk < N - M; ++kk) {
                y = (mt[kk] & UPPER_MASK) | (mt[kk+1] & LOWER_MASK);
                mt[kk] = mt[kk+M] ^ (y >> 1) ^ mag01[y & 0x1U];
            }
            for (; kk < N - 1; ++kk) {
                y = (mt[kk] & UPPER_MASK) | (mt[kk+1] & LOWER_MASK);
                mt[kk] = mt[kk+(M-N)] ^ (y >> 1) ^ mag01[y & 0x1U];
            }
            y = (mt[N-1] & UPPER_MASK) | (mt[0] & LOWER_MASK);
            mt[N-1] = mt[M-1] ^ (y >> 1) ^ mag01[y & 0x1U];
            index = 0;
        }
        y = mt[index++];
        y ^= (y >> 11);
        y ^= (y << 7) & 0x9d2c5680U;
        y ^= (y << 15) & 0xefc60000U;
        y ^= (y >> 18);
        return y;
    }

    double random() {
        uint32_t a = genrand_uint32() >> 5;
        uint32_t b = genrand_uint32() >> 6;
        return ((double)a * 67108864.0 + (double)b) * (1.0 / 9007199254740992.0);
    }
    double uniform(double a, double b) { return a + (b - a) * random(); }

    uint64_t getrandbits(int k) {
        if (k <= 0) return 0;
        if (k <= 32) return (uint64_t)(genrand_uint32() >> (32 - k));
        uint64_t result = 0;
        int bits = 0;
        while (k > 0) {
            int take = min(32, k);
            uint32_t word = genrand_uint32();
            if (take < 32) word >>= (32 - take);
            result |= ((uint64_t)word) << bits;
            bits += take;
            k -= take;
        }
        return result;
    }

    int bit_length_u64(uint64_t n) {
        if (n == 0) return 0;
#if defined(_MSC_VER)
        unsigned long idx = 0;
        _BitScanReverse64(&idx, n);
        return (int)idx + 1;
#elif defined(__GNUC__) || defined(__clang__)
        return 64 - __builtin_clzll(n);
#else
        int bits = 0;
        while (n) { ++bits; n >>= 1; }
        return bits;
#endif
    }

    int randrange(int n) {
        if (n <= 0) return 0;
        int k = bit_length_u64((uint64_t)n);
        uint64_t r;
        do { r = getrandbits(k); } while (r >= (uint64_t)n);
        return (int)r;
    }
};

static int py_sample_setsize(int k) {
    int setsize = 21;
    if (k > 5) {
        int x = 3 * k;
        int p = 1;
        while (p < x) p <<= 2;
        setsize += p;
    }
    return setsize;
}

template<class RNG>
static vector<int> rng_sample_ids_exact(const vector<int>& population, int k, RNG& rng){
    const int n = (int)population.size();
    if (k < 0 || k > n) {
        throw runtime_error("Sample larger than population or is negative");
    }
    vector<int> result;
    result.reserve(k);
    if (n <= py_sample_setsize(k)) {
        vector<int> pool = population;
        for (int i = 0; i < k; ++i) {
            check_skyline_stop();
            int j = rng.randrange(n - i);
            result.push_back(pool[j]);
            pool[j] = pool[n - i - 1];
        }
    } else {
        unordered_set<int> selected;
        selected.reserve((size_t)k * 2 + 1);
        for (int i = 0; i < k; ++i) {
            check_skyline_stop();
            int j = rng.randrange(n);
            while (selected.find(j) != selected.end()) j = rng.randrange(n);
            selected.insert(j);
            result.push_back(population[j]);
        }
    }
    return result;
}

template<class RNG>
static vector<int> rng_sample2_ids(const vector<int>& footprint_ids, RNG& rng){
    return rng_sample_ids_exact(footprint_ids, 2, rng);
}

static bool rotation_equivalent_footprints(const StackFootprint& a, const StackFootprint& b){
    return (a.length==b.length && a.width==b.width) || (a.length==b.width && a.width==b.length);
}

static pair<int,int> canonical_footprint_dimensions(const StackFootprint& item){
    return {std::min(item.length, item.width), std::max(item.length, item.width)};
}

template<class RNG>
static void swap_distinct_footprint_priorities(map<int,int>& priority_rank_by_footprint, const vector<int>& footprint_ids, const map<int,StackFootprint>& footprint_by_id, RNG& rng){

    if(footprint_ids.size() < 2) return;

    auto non_equiv = [&](int a, int b) {
        auto ia = footprint_by_id.find(a);
        auto ib = footprint_by_id.find(b);
        return ia != footprint_by_id.end() && ib != footprint_by_id.end()
            && !rotation_equivalent_footprints(ia->second, ib->second);
    };

    bool have_key = false;
    pair<int,int> first_key{0, 0};
    bool has_non_equiv_pair = false;
    for(int id : footprint_ids){
        check_skyline_stop();
        auto it = footprint_by_id.find(id);
        if(it == footprint_by_id.end()) continue;
        auto key = canonical_footprint_dimensions(it->second);
        if(!have_key){
            first_key = key;
            have_key = true;
        } else if(key != first_key){
            has_non_equiv_pair = true;
            break;
        }
    }
    if(!has_non_equiv_pair) return;

    while(true){
        check_skyline_stop();
        auto smp = rng_sample2_ids(footprint_ids, rng);
        int id1 = smp[0], id2 = smp[1];
        if(non_equiv(id1, id2)){
            swap(priority_rank_by_footprint[id1], priority_rank_by_footprint[id2]);
            return;
        }
    }
}

template<class RNG>
static map<int,int> perturb_footprint_priorities_by_swap_ratio(const map<int,int>& original, const vector<int>& footprint_ids, double footprint_order_swap_ratio, const map<int,StackFootprint>& footprint_by_id, RNG& rng){
    map<int,int> out = original;
    int total=(int)footprint_ids.size();
    if(total < 2) return out;
    int swap_footprint_count = max(2, (int)py_round_nonneg(total * footprint_order_swap_ratio));
    swap_footprint_count = min(swap_footprint_count, total);
    int swap_attempt_count = swap_footprint_count / 2;
    for(int i=0;i<swap_attempt_count;++i) { check_skyline_stop(); swap_distinct_footprint_priorities(out, footprint_ids, footprint_by_id, rng); }
    return out;
}

template<class RNG>
static map<int,int> flip_footprint_choice_bits(const map<int,int>& original, const vector<int>& footprint_ids, double flip_ratio, RNG& rng){
    map<int,int> out = original;
    vector<int> shuffled = footprint_ids;
    for(int i=(int)shuffled.size()-1;i>0;--i){ int j=rng.randrange(i+1); swap(shuffled[i], shuffled[j]); }
    int flip_count = (int)py_round_nonneg((double)shuffled.size() * flip_ratio);
    flip_count=max(0,min(flip_count,(int)shuffled.size()));
    for(int i=0;i<flip_count;++i) out[shuffled[i]] = 1 - out[shuffled[i]];
    return out;
}

template<class RNG>
static map<int,int> perturb_footprint_choice_bits(const map<int,int>& original, const vector<int>& footprint_ids, RNG& rng){
    double flip_ratio = rng.uniform(0.0, 1.0);
    return flip_footprint_choice_bits(original, footprint_ids, flip_ratio, rng);
}

static vector<int> collect_footprint_ids(const vector<StackFootprint>& footprints){
    vector<int> footprint_ids; footprint_ids.reserve(footprints.size());
    for(const auto& it:footprints) footprint_ids.push_back(it.id);
    return footprint_ids;
}

static map<int,int> priority_ranks_from_footprint_ids(const vector<int>& footprint_ids){
    map<int,int> result;
    for(int i=0;i<(int)footprint_ids.size();++i) result[footprint_ids[i]]=i;
    return result;
}

static map<int,StackFootprint> index_footprints_by_id(const vector<StackFootprint>& footprints){
    map<int,StackFootprint> result;
    for(auto it:footprints) result[it.id]=it;
    return result;
}

static SkylineConstructionState make_skyline_construction_state(const vector<StackFootprint>& sequence_footprints, const map<int,int>& priority_rank_by_footprint, const vector<int>& footprint_key_order, const map<int,int>& rotation_choices, const map<int,int>& placement_side_choices){
    SkylineConstructionState construction_state;
    construction_state.footprints = sequence_footprints;
    construction_state.footprint_key_order = footprint_key_order;
    construction_state.priority_rank_by_footprint = priority_rank_by_footprint;
    for(auto& it: construction_state.footprints){
        it.shorter_side = min(it.length,it.width);
        construction_state.footprint_by_id[it.id] = it;
    }
    construction_state.rotation_choices = rotation_choices;
    construction_state.placement_side_choices = placement_side_choices;
    construction_state.D1.build(construction_state.footprints);
    construction_state.D2.build(construction_state.footprints, construction_state.priority_rank_by_footprint);
    construction_state.D3.build(construction_state.footprints, construction_state.priority_rank_by_footprint);
    return construction_state;
}

static map<int,int> initial_rotation_choices(const vector<StackFootprint>& footprints){
    map<int,int> out;
    for(const auto& it:footprints) out[it.id] = (it.length > it.width ? 1 : 0);
    return out;
}
static map<int,int> initial_placement_side_choices(const vector<int>& footprint_ids){
    map<int,int> out;
    for(int id:footprint_ids) out[id] = 1;
    return out;
}

struct LowerBoundFootprint { int w=0; int h=0; };
struct PreprocessedFootprintDimensions { int L=0; int W=0; };

static int ceil_div_ll(long long a, long long b){
    if(b<=0) throw runtime_error("ceil_div denominator must be positive");
    if(a>=0) return (int)((a + b - 1) / b);
    return (int)(- ((-a) / b));
}

static int best_subset_sum_excluding_exact(const vector<int>& side_lengths, const vector<int>& rotated_side_lengths, int dimension_limit, int excluded_footprint){
    if(dimension_limit<=0) return 0;
    long long other_side_sum=0;
    int n=(int)side_lengths.size();
    for(int j=0;j<n;++j){
        if(j==excluded_footprint) continue;
        other_side_sum += max(side_lengths[j], rotated_side_lengths[j]);
    }
    if(other_side_sum <= dimension_limit) return (int)other_side_sum;
    vector<unsigned char> dp(dimension_limit+1,0), ndp(dimension_limit+1,0);
    dp[0]=1;
    for(int j=0;j<n;++j){
        if(j==excluded_footprint) continue;
        int w1=side_lengths[j], w2=rotated_side_lengths[j];
        int s1=(w1>0 && w1<=dimension_limit)?w1:0;
        int s2=(w2>0 && w2<=dimension_limit)?w2:0;
        if(!s1 && !s2) continue;
        ndp=dp;
        if(s1){ for(int v=0; v+s1<=dimension_limit; ++v) if(dp[v]) ndp[v+s1]=1; }
        if(s2){ for(int v=0; v+s2<=dimension_limit; ++v) if(dp[v]) ndp[v+s2]=1; }
        dp.swap(ndp);
        if(dp[dimension_limit]) return dimension_limit;
    }
    for(int v=dimension_limit; v>=0; --v) if(dp[v]) return v;
    return 0;
}

static int reduce_effective_pallet_width(const vector<PreprocessedFootprintDimensions>& pieces, int original_pallet_width){
    vector<int> side_lengths, rotated_side_lengths;
    side_lengths.reserve(pieces.size()); rotated_side_lengths.reserve(pieces.size());
    for(const auto& p: pieces){ side_lengths.push_back(p.L); rotated_side_lengths.push_back(p.W); }
    int best_width = best_subset_sum_excluding_exact(side_lengths, rotated_side_lengths, original_pallet_width, -1);
    return (best_width < original_pallet_width) ? best_width : original_pallet_width;
}

static vector<PreprocessedFootprintDimensions> lift_selected_shorter_footprint_sides(const vector<PreprocessedFootprintDimensions>& pieces, int effective_pallet_width, int original_dimension_limit){
    if(effective_pallet_width<=0 || original_dimension_limit<=0) throw runtime_error("invalid width in lower-bound preprocessing");
    vector<PreprocessedFootprintDimensions> updated = pieces;
    int n=(int)updated.size();
    for(int i=0;i<n;++i){
        auto p=updated[i];
        if(p.L <= effective_pallet_width && p.W <= effective_pallet_width) continue;
        int shorter_side = min(p.L, p.W);
        int residual_dimension_limit = original_dimension_limit - shorter_side;
        int other_side_sum=0;
        if(residual_dimension_limit>0){
            vector<int> side_lengths, rotated_side_lengths;
            side_lengths.reserve(n); rotated_side_lengths.reserve(n);
            for(const auto& q: updated){ side_lengths.push_back(q.L); rotated_side_lengths.push_back(q.W); }
            other_side_sum = best_subset_sum_excluding_exact(side_lengths, rotated_side_lengths, residual_dimension_limit, i);
        }
        int lifted_shorter_side = original_dimension_limit - other_side_sum;
        if(p.L <= p.W) updated[i] = {lifted_shorter_side, p.W};
        else updated[i] = {p.L, lifted_shorter_side};
    }
    return updated;
}

static pair<vector<LowerBoundFootprint>, int> preprocess_mandatory_footprints_for_bounds(const vector<LowerBoundFootprint>& footprints, int original_pallet_width){
    if(footprints.empty()) return {footprints, original_pallet_width};
    vector<PreprocessedFootprintDimensions> pieces; pieces.reserve(footprints.size());
    for(const auto& it: footprints) { check_skyline_stop(); pieces.push_back({it.w, it.h}); }
    int effective_pallet_width = reduce_effective_pallet_width(pieces, original_pallet_width);
    vector<PreprocessedFootprintDimensions> processed_pieces = lift_selected_shorter_footprint_sides(pieces, effective_pallet_width, effective_pallet_width);
    vector<LowerBoundFootprint> out; out.reserve(footprints.size());
    for(const auto& p: processed_pieces) { check_skyline_stop(); out.push_back({p.L, p.W}); }
    return {out, effective_pallet_width};
}

static int area_length_lower_bound(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width){
    if(effective_pallet_width<=0) throw runtime_error("Strip width W must be positive");
    long long area=0; for(const auto& it:footprints) { check_skyline_stop(); area += 1LL*it.w*it.h; }
    return ceil_div_ll(area, effective_pallet_width);
}

static int single_footprint_length_lower_bound(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, bool allow_rotation=true){
    int length_bound=0;
    for(const auto& it: footprints){
        check_skyline_stop();
        int minimum_oriented_length=0;
        if(allow_rotation){
            bool first_side_fits = it.w <= effective_pallet_width;
            bool second_side_fits = it.h <= effective_pallet_width;
            if(!first_side_fits && !second_side_fits) throw runtime_error("item larger than strip width in both orientations");
            int long_side=max(it.w,it.h), short_side=min(it.w,it.h);
            minimum_oriented_length = (long_side <= effective_pallet_width) ? short_side : long_side;
        } else {
            if(it.w > effective_pallet_width) throw runtime_error("item width exceeds strip width");
            minimum_oriented_length = it.h;
        }
        length_bound=max(length_bound,minimum_oriented_length);
    }
    return length_bound;
}

static long long fekete_schepers_scaled_numerator(int alpha, int effective_pallet_width, int w){
    long long num=1LL*(alpha+1)*w;
    if(num % effective_pallet_width == 0) return 1LL*w*alpha;
    return (num / effective_pallet_width) * 1LL * effective_pallet_width;
}
static int martello_toth_threshold_value(int alpha, int effective_pallet_width, int w){
    int r=effective_pallet_width-alpha;
    if(w > r) return effective_pallet_width;
    if(w >= alpha) return w;
    return 0;
}
static int carlier_clautiaux_moukrim_discrete_value(int alpha, int effective_pallet_width, int w){
    if(2*w > effective_pallet_width) return 2 * (effective_pallet_width/alpha - (effective_pallet_width-w)/alpha);
    if(2*w == effective_pallet_width) return effective_pallet_width/alpha;
    return 2 * (w/alpha);
}

static vector<int> martello_toth_threshold_breakpoints(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, bool allow_rotation=true){
    set<int> vals;
    for(const auto& it:footprints){
        check_skyline_stop();
        vector<int> sides;
        if(allow_rotation) sides={it.w,it.h}; else sides={it.w};
        for(int side:sides){
            int alpha=min(side,effective_pallet_width-side);
            if(1<=alpha && alpha<=effective_pallet_width/2) vals.insert(alpha);
        }
    }
    return vector<int>(vals.begin(), vals.end());
}

static int fekete_schepers_length_lower_bound(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, bool allow_rotation=true, int pallet_length_cutoff=-1){
    int best=0;
    if(effective_pallet_width<=2) return best;
    const int max_alpha=min(20,effective_pallet_width-2);
    for(int alpha=1; alpha<=max_alpha; ++alpha){
        check_skyline_stop();
        long long sum_num=0;
        for(const auto& it:footprints){
            vector<long long> cand;
            if(!allow_rotation){
                if(it.w > effective_pallet_width) throw runtime_error("item width exceeds strip width");
                cand.push_back(fekete_schepers_scaled_numerator(alpha,effective_pallet_width,it.w) * 1LL * it.h);
            } else {
                if(it.w <= effective_pallet_width) cand.push_back(fekete_schepers_scaled_numerator(alpha,effective_pallet_width,it.w) * 1LL * it.h);
                if(it.h <= effective_pallet_width && it.h != it.w) cand.push_back(fekete_schepers_scaled_numerator(alpha,effective_pallet_width,it.h) * 1LL * it.w);
                if(cand.empty()) throw runtime_error("item infeasible even with rotation");
            }
            sum_num += *min_element(cand.begin(), cand.end());
        }
        const int bound=ceil_div_ll(sum_num, 1LL*alpha*effective_pallet_width);
        if(pallet_length_cutoff>=0 && bound>pallet_length_cutoff) return bound;
        best=max(best,bound);
    }
    return best;
}

static int martello_toth_length_lower_bound(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, const vector<int>& alphas, bool allow_rotation=true, int pallet_length_cutoff=-1){
    int best=0;
    for(int alpha: alphas){
        check_skyline_stop();
        if(alpha<1 || alpha>effective_pallet_width/2) continue;
        long long sum=0;
        for(const auto& it:footprints){
            vector<long long> cand;
            if(!allow_rotation){
                if(it.w > effective_pallet_width) throw runtime_error("item width exceeds strip width");
                cand.push_back(1LL*martello_toth_threshold_value(alpha,effective_pallet_width,it.w)*it.h);
            } else {
                if(it.w <= effective_pallet_width) cand.push_back(1LL*martello_toth_threshold_value(alpha,effective_pallet_width,it.w)*it.h);
                if(it.h <= effective_pallet_width && it.h != it.w) cand.push_back(1LL*martello_toth_threshold_value(alpha,effective_pallet_width,it.h)*it.w);
                if(cand.empty()) throw runtime_error("item infeasible even with rotation");
            }
            sum += *min_element(cand.begin(), cand.end());
        }
        const int bound=ceil_div_ll(sum,effective_pallet_width);
        if(pallet_length_cutoff>=0 && bound>pallet_length_cutoff) return bound;
        best=max(best,bound);
    }
    return best;
}

static int carlier_clautiaux_moukrim_length_lower_bound(const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, bool allow_rotation=true, int pallet_length_cutoff=-1){
    int best=0;
    for(int alpha=1; alpha<=effective_pallet_width/2; ++alpha){
        check_skyline_stop();
        int denom=carlier_clautiaux_moukrim_discrete_value(alpha,effective_pallet_width,effective_pallet_width);
        if(denom<=0) continue;
        long long sum=0;
        for(const auto& it:footprints){
            vector<long long> cand;
            if(!allow_rotation){
                if(it.w > effective_pallet_width) throw runtime_error("item width exceeds strip width");
                cand.push_back(1LL*carlier_clautiaux_moukrim_discrete_value(alpha,effective_pallet_width,it.w)*it.h);
            } else {
                if(it.w <= effective_pallet_width) cand.push_back(1LL*carlier_clautiaux_moukrim_discrete_value(alpha,effective_pallet_width,it.w)*it.h);
                if(it.h <= effective_pallet_width && it.h != it.w) cand.push_back(1LL*carlier_clautiaux_moukrim_discrete_value(alpha,effective_pallet_width,it.h)*it.w);
                if(cand.empty()) throw runtime_error("item infeasible even with rotation");
            }
            sum += *min_element(cand.begin(), cand.end());
        }
        const int bound=ceil_div_ll(sum,denom);
        if(pallet_length_cutoff>=0 && bound>pallet_length_cutoff) return bound;
        best=max(best,bound);
    }
    return best;
}

static tuple<vector<LowerBoundFootprint>,int,int> gcd_normalize_lower_bound_geometry(
    const vector<LowerBoundFootprint>& footprints, int effective_pallet_width, int pallet_length){
    if(effective_pallet_width<=0 || pallet_length<=0)
        throw runtime_error("invalid dimensions in lower-bound GCD normalization");
    int divisor=std::gcd(effective_pallet_width,pallet_length);
    for(const auto& it:footprints){
        divisor=std::gcd(divisor,it.w);
        divisor=std::gcd(divisor,it.h);
    }
    divisor=max(1,divisor);
    vector<LowerBoundFootprint> normalized;
    normalized.reserve(footprints.size());
    for(const auto& it:footprints){
        check_skyline_stop();
        normalized.push_back({it.w/divisor,it.h/divisor});
    }
    return {normalized,effective_pallet_width/divisor,pallet_length/divisor};
}

static bool normal_pattern_length_bound_exceeds_limit(const vector<LowerBoundFootprint>& footprints, int initial_length_bound, int pallet_length_limit){
    if(initial_length_bound>pallet_length_limit) return true;
    vector<unsigned char> reach(pallet_length_limit+1,0), next;
    reach[0]=1;
    map<pair<int,int>, int> groups;
    for(const auto& it:footprints){
        check_skyline_stop();
        int shorter_side=min(it.w,it.h), longer_side=max(it.w,it.h);
        groups[{shorter_side,longer_side}]++;
    }
    for(auto &kv:groups){
        check_skyline_stop();
        int shorter_side=kv.first.first, longer_side=kv.first.second, cnt=kv.second;
        for(int c=0;c<cnt;++c){
            check_skyline_stop();
            next=reach;
            for(int v=0; v<=pallet_length_limit; ++v) { check_skyline_stop(); if(reach[v]){
                if(v+shorter_side<=pallet_length_limit) next[v+shorter_side]=1;
                if(longer_side!=shorter_side && v+longer_side<=pallet_length_limit) next[v+longer_side]=1;
            }}
            reach.swap(next);
        }
    }
    for(int v=initial_length_bound; v<=pallet_length_limit; ++v) { check_skyline_stop(); if(reach[v]) return false; }
    return true;
}

static bool mandatory_loading_bounds_certify_infeasibility(const vector<StackFootprint>& mandatory_footprints, int original_pallet_width, int original_pallet_length, string* reason=nullptr){

    if(mandatory_footprints.empty()) return false;
    vector<LowerBoundFootprint> footprints; footprints.reserve(mandatory_footprints.size());
    for (const auto& it : mandatory_footprints) {
        check_skyline_stop();
#if defined(MPLHH_LNS) || defined(MPLHH_GDA) || defined(MPLHH_BRKGA)
        const bool original_orientation_fits = it.length <= original_pallet_width && it.width <= original_pallet_length;
        const bool rotated_orientation_fits = it.width <= original_pallet_width && it.length <= original_pallet_length;
        if (!original_orientation_fits && !rotated_orientation_fits) {
            if (reason) *reason = "mandatory footprint exceeds pallet dimensions in both orientations";
            return true;
        }
#endif
        footprints.push_back({it.length, it.width});
    }
    try{
        auto pre = preprocess_mandatory_footprints_for_bounds(footprints, original_pallet_width);
        auto normalized = gcd_normalize_lower_bound_geometry(pre.first,pre.second,original_pallet_length);
        const auto& processed_items = std::get<0>(normalized);
        const int effective_pallet_width = std::get<1>(normalized);
        const int scaled_pallet_length = std::get<2>(normalized);
        int area_length_bound = area_length_lower_bound(processed_items, effective_pallet_width);
        if(area_length_bound > scaled_pallet_length) { if(reason) *reason = "area lower bound exceeds pallet length"; return true; }
        int single_footprint_length_bound = single_footprint_length_lower_bound(processed_items, effective_pallet_width, true);
        if(single_footprint_length_bound > scaled_pallet_length) { if(reason) *reason = "single item height lower bound exceeds pallet length"; return true; }
        int fekete_schepers_length_bound = fekete_schepers_length_lower_bound(processed_items, effective_pallet_width, true, scaled_pallet_length);
        if(fekete_schepers_length_bound > scaled_pallet_length) { if(reason) *reason = "DFF1 lower bound exceeds pallet length"; return true; }
        vector<int> dff2_alphas = martello_toth_threshold_breakpoints(processed_items, effective_pallet_width, true);
        int martello_toth_length_bound = martello_toth_length_lower_bound(processed_items, effective_pallet_width, dff2_alphas, true, scaled_pallet_length);
        if(martello_toth_length_bound > scaled_pallet_length) { if(reason) *reason = "DFF2 lower bound exceeds pallet length"; return true; }
        int carlier_clautiaux_moukrim_length_bound = carlier_clautiaux_moukrim_length_lower_bound(processed_items, effective_pallet_width, true, scaled_pallet_length);
        if(carlier_clautiaux_moukrim_length_bound > scaled_pallet_length) { if(reason) *reason = "DFF3 lower bound exceeds pallet length"; return true; }
        int combined_length_bound = max({area_length_bound, single_footprint_length_bound, fekete_schepers_length_bound, martello_toth_length_bound, carlier_clautiaux_moukrim_length_bound});
        bool normal_pattern_bound_exceeded = normal_pattern_length_bound_exceeds_limit(processed_items, combined_length_bound, scaled_pallet_length);
        if(normal_pattern_bound_exceeded && reason) *reason = "partition lifting lower bound exceeds pallet length";
        return normal_pattern_bound_exceeded;
    } catch(const exception&){
        if(reason) *reason = "lower bound preprocessing exception";
        return true;
    }
}

struct PalletPackingData {
    vector<StackFootprint> mandatory_footprints;
    vector<StackFootprint> optional_footprints;
    vector<StackFootprint> combined_footprints;
    vector<int> part_type_by_footprint;
    vector<int> mandatory_part_type_by_footprint;
    vector<int> optional_part_type_by_footprint;
    long long optional_value_bound=0;
    long long mandatory_area=0;
    long long optional_area=0;
    long long merged_area=0;
};

static long long optional_value_upper_bound(const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types){
    long long upper=0;
    for(int ti:assigned_part_types) upper=checked_add_int64(upper,optional_value_at_count(part_types[ti],best_optional_count_within_limit(part_types[ti],part_types[ti].candidate_optional_stack_count)));
    return upper;
}

static PalletPackingData build_pallet_packing_data(const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types){
    PalletPackingData d;
    d.optional_value_bound = optional_value_upper_bound(part_types,assigned_part_types);
    d.part_type_by_footprint.push_back(-1); d.mandatory_part_type_by_footprint.push_back(-1); d.optional_part_type_by_footprint.push_back(-1);
    int iid=1;
    for(int ti:assigned_part_types){
        for(int k=0;k<part_types[ti].mandatory_stack_count;++k){ StackFootprint it; it.id=iid++; it.length=part_types[ti].w; it.width=part_types[ti].l; it.shorter_side=min(it.length,it.width); d.mandatory_footprints.push_back(it); d.combined_footprints.push_back(it); d.part_type_by_footprint.push_back(ti); d.mandatory_part_type_by_footprint.push_back(ti); d.mandatory_area += 1LL*it.length*it.width; d.merged_area += 1LL*it.length*it.width; }
    }
    for(int ti:assigned_part_types){
        for(int k=0;k<part_types[ti].candidate_optional_stack_count;++k){ StackFootprint it; it.id=iid++; it.length=part_types[ti].w; it.width=part_types[ti].l; it.shorter_side=min(it.length,it.width); d.optional_footprints.push_back(it); d.combined_footprints.push_back(it); d.part_type_by_footprint.push_back(ti); if((int)d.optional_part_type_by_footprint.size()<=it.id) d.optional_part_type_by_footprint.resize(it.id+1,-1); d.optional_part_type_by_footprint[it.id]=ti; d.optional_area += 1LL*it.length*it.width; d.merged_area += 1LL*it.length*it.width; }
    }
    return d;
}

static long long optional_value_from_loaded_counts(const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types, const vector<int>& loaded_counts, bool subtract_mandatory){
    long long optional_value=0;
    for(int ti:assigned_part_types){
        int opt_loaded = loaded_counts[ti];
        if(subtract_mandatory) opt_loaded=max(0, opt_loaded - part_types[ti].mandatory_stack_count);
        opt_loaded=min(opt_loaded, part_types[ti].candidate_optional_stack_count);
        optional_value=checked_add_int64(optional_value,optional_value_at_count(part_types[ti],best_optional_count_within_limit(part_types[ti],opt_loaded)));
    }
    return optional_value;
}

template<class RNG>
static PalletPackingResult search_common_priority_skyline(
    const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types, const vector<StackFootprint>& candidate_footprints,
    const vector<int>& part_type_by_footprint, int pallet_width, int pallet_length, long long total_footprint_area,
    int mutation_limit, double footprint_order_swap_ratio, RNG& rng){
    PalletPackingResult best;
    best.loaded_mandatory_count_by_part_type.assign(part_types.size(), 0);
    best.loaded_optional_count_by_part_type.assign(part_types.size(), 0);
    if(candidate_footprints.empty()) { best.feasible=true; return best; }
    bool footprints_same_shape=all_footprints_rotation_equivalent(candidate_footprints);
    int initial_sequence_count=footprints_same_shape?1:6;
    const int length_limit=pallet_length;
    const long long optional_value_bound=optional_value_upper_bound(part_types,assigned_part_types);
    const bool stop_at_optional_value_bound=optional_value_bound>0 &&
        any_of(assigned_part_types.begin(),assigned_part_types.end(),[&](int ti){return part_types[ti].candidate_optional_stack_count>0;});
    bool full_feasible=false;

    for(int initial_sequence_rule=0; initial_sequence_rule<initial_sequence_count; ++initial_sequence_rule){

        vector<StackFootprint> sequence_footprints=sort_footprints_for_initial_sequence(candidate_footprints, initial_sequence_rule);
        vector<int> sorted_ids = collect_footprint_ids(sequence_footprints);
        map<int,StackFootprint> footprint_by_id=index_footprints_by_id(sequence_footprints);
        map<int,int> priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
        vector<int> footprint_key_order = sorted_ids;
        map<int,int> rotation_choices = initial_rotation_choices(sequence_footprints);
        map<int,int> placement_side_choices = initial_placement_side_choices(sorted_ids);
        SkylineConstructionState construction_state;
        for(int iter=0; iter<=mutation_limit; ++iter){

            if(iter==0){
                priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
                footprint_key_order = sorted_ids;
                construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
            } else {
                if(footprints_same_shape){
                    if(iter==1){
                        for(auto& kv: rotation_choices) kv.second ^= 1;
                    } else {
                        rotation_choices = perturb_footprint_choice_bits(rotation_choices, sorted_ids, rng);
                        placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, sorted_ids, rng);
                    }
                    construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
                } else {
                    (void)rng.random();
                    priority_rank_by_footprint = perturb_footprint_priorities_by_swap_ratio(priority_rank_by_footprint, sorted_ids, footprint_order_swap_ratio, footprint_by_id, rng);
                    rotation_choices = perturb_footprint_choice_bits(rotation_choices, sorted_ids, rng);
                    placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, sorted_ids, rng);
                    construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
                }
            }

            vector<PlacedFootprintBlock> placed;
            auto res=construct_fresh_skyline_layout( construction_state, pallet_width, length_limit, total_footprint_area, rng, false, &placed);
            vector<int> loaded_counts=count_loaded_footprints_by_part_type(res.loaded_footprint_ids, part_type_by_footprint, part_types.size());
            bool mandatory_feasible=true;
            for(int ti:assigned_part_types) if(loaded_counts[ti] < part_types[ti].mandatory_stack_count) mandatory_feasible=false;
            long long candidate_optional_value = 0;
            if(res.feasible){
                full_feasible=true;
                candidate_optional_value=optional_value_bound;
            } else if(mandatory_feasible) {
                candidate_optional_value=optional_value_from_loaded_counts(part_types,assigned_part_types,loaded_counts,true);
            }
            if(res.feasible || mandatory_feasible){
                bool improve = !best.feasible || candidate_optional_value > best.optional_value ||
                               (candidate_optional_value == best.optional_value && placed.size() > best.placed_rects.size());
                if(improve){
                    best.feasible = true;
                    best.optional_value = candidate_optional_value;
                    best.loaded_mandatory_count_by_part_type.assign(part_types.size(), 0);
                    best.loaded_optional_count_by_part_type.assign(part_types.size(), 0);
                    for(size_t ti=0; ti<loaded_counts.size(); ++ti){
                        int mand = std::min(loaded_counts[ti], part_types[ti].mandatory_stack_count);
                        int opt = std::max(0, loaded_counts[ti] - part_types[ti].mandatory_stack_count);
                        best.loaded_mandatory_count_by_part_type[ti] = mand;
                        best.loaded_optional_count_by_part_type[ti] = opt;
                    }
                    best.placed_rects = convert_blocks_to_evaluated_layout(placed, part_types, part_type_by_footprint, true, true);
                }
                if(stop_at_optional_value_bound && best.optional_value>=optional_value_bound) return best;
            }
        }
        if(full_feasible) break;
    }
    return best;
}

template<class RNG>
static PalletPackingResult evaluate_mandatory_skyline(
    const vector<PartTypeData>& part_types,
    const vector<int>& assigned_part_types,
    int pallet_width,
    int pallet_length,
    int mutation_limit,
    double footprint_order_swap_ratio,
    RNG& rng,
    const PackingEvaluationOptions& options = {}) {

    PalletPackingResult best;
    best.loaded_mandatory_count_by_part_type.assign(part_types.size(), 0);
    best.loaded_optional_count_by_part_type.assign(part_types.size(), 0);

    vector<StackFootprint> mandatory_footprints;
    vector<int> mandatory_part_type_by_footprint(1, -1);
    long long mandatory_area = 0;
    int iid = 1;
    for (int ti : assigned_part_types) {
        for (int k = 0; k < part_types[ti].mandatory_stack_count; ++k) {
            StackFootprint it;
            it.id = iid++;
            it.length = part_types[ti].w;
            it.width = part_types[ti].l;
            it.shorter_side = min(it.length, it.width);
            mandatory_footprints.push_back(it);
            mandatory_part_type_by_footprint.push_back(ti);
            mandatory_area += 1LL * it.length * it.width;
        }
    }

    if (mandatory_footprints.empty()) {
        best.feasible = true;
        return best;
    }

    if (options.run_static_precheck) {
        string reason;
        if (mandatory_loading_bounds_certify_infeasibility(mandatory_footprints, pallet_width, pallet_length, &reason)) {
            PalletPackingResult out;
            out.loaded_mandatory_count_by_part_type.assign(part_types.size(), 0);
            out.loaded_optional_count_by_part_type.assign(part_types.size(), 0);
            out.static_lb_infeasible = reason != "lower bound preprocessing exception";
            return out;
        }
    }

    const bool footprints_same_shape = all_footprints_rotation_equivalent(mandatory_footprints);
    const int initial_sequence_count = footprints_same_shape ? 1 : 6;
    for (int initial_sequence_rule = 0; initial_sequence_rule < initial_sequence_count; ++initial_sequence_rule) {

        vector<StackFootprint> sequence_footprints = sort_footprints_for_initial_sequence(mandatory_footprints, initial_sequence_rule);
        vector<int> sorted_ids = collect_footprint_ids(sequence_footprints);
        map<int, StackFootprint> footprint_by_id = index_footprints_by_id(sequence_footprints);
        map<int, int> priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
        vector<int> footprint_key_order = sorted_ids;
        map<int, int> rotation_choices = initial_rotation_choices(sequence_footprints);
        map<int, int> placement_side_choices = initial_placement_side_choices(sorted_ids);
        SkylineConstructionState construction_state;

        for (int iter = 0; iter <= mutation_limit; ++iter) {

            if (iter == 0) {
                priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
                footprint_key_order = sorted_ids;
            } else {
                if (footprints_same_shape) {
                    if (iter == 1) {
                        for (auto& kv : rotation_choices) kv.second ^= 1;
                    } else {
                        rotation_choices = perturb_footprint_choice_bits(rotation_choices, sorted_ids, rng);
                        placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, sorted_ids, rng);
                    }
                } else {
                    (void)rng.random();
                    priority_rank_by_footprint = perturb_footprint_priorities_by_swap_ratio(priority_rank_by_footprint, sorted_ids, footprint_order_swap_ratio, footprint_by_id, rng);
                    rotation_choices = perturb_footprint_choice_bits(rotation_choices, sorted_ids, rng);
                    placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, sorted_ids, rng);
                }
            }

            construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);

            vector<PlacedFootprintBlock> placed;
            auto res = construct_fresh_skyline_layout(
                construction_state, pallet_width, pallet_length, mandatory_area, rng, true, &placed);
            vector<int> mandatory_loaded_counts = count_loaded_footprints_by_part_type(res.loaded_footprint_ids, mandatory_part_type_by_footprint, part_types.size());
            bool mandatory_feasible = res.feasible;
            if (!mandatory_feasible) {
                mandatory_feasible = true;
                for (int ti : assigned_part_types) {
                    if (mandatory_loaded_counts[ti] < part_types[ti].mandatory_stack_count) {
                        mandatory_feasible = false;
                        break;
                    }
                }
            }
            if (mandatory_feasible) {
                best.feasible = true;
                best.loaded_mandatory_count_by_part_type = std::move(mandatory_loaded_counts);
                best.loaded_optional_count_by_part_type.assign(part_types.size(), 0);
                best.placed_rects = convert_blocks_to_evaluated_layout(placed, part_types, mandatory_part_type_by_footprint, false, false);
                return best;
            }
        }
    }

    return best;
}

template<class RNG>
static PalletPackingResult search_mandatory_then_optional_skyline(
    const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types, const vector<StackFootprint>& mandatory_footprints,
    const vector<StackFootprint>& optional_footprints, const vector<int>& mandatory_part_type_by_footprint, const vector<int>& optional_part_type_by_footprint,
    int pallet_width, int pallet_length, long long mandatory_area, long long optional_area,
    int mutation_limit, double footprint_order_swap_ratio, RNG& rng){
    if(mandatory_footprints.empty()) throw invalid_argument("search_mandatory_then_optional_skyline requires at least one mandatory item");
    bool mandatory_footprints_same_shape=all_footprints_rotation_equivalent(mandatory_footprints);
    bool optional_footprints_same_shape=all_footprints_rotation_equivalent(optional_footprints);
    int initial_sequence_count=(mandatory_footprints_same_shape && optional_footprints_same_shape)?1:6;
    const int length_limit=pallet_length;
    int best_mandatory_used_length=pallet_length;
    const long long optional_value_bound=optional_value_upper_bound(part_types,assigned_part_types);
    const bool stop_at_optional_value_bound=!optional_footprints.empty() && optional_value_bound>0;
    PalletPackingResult best;
    best.loaded_mandatory_count_by_part_type.assign(part_types.size(), 0);
    best.loaded_optional_count_by_part_type.assign(part_types.size(), 0);

    for(int initial_sequence_rule=0; initial_sequence_rule<initial_sequence_count; ++initial_sequence_rule){

        vector<StackFootprint> sequence_footprints=sort_footprints_for_initial_sequence(mandatory_footprints, initial_sequence_rule);
        vector<StackFootprint> optional_sequence_footprints=sort_footprints_for_initial_sequence(optional_footprints, initial_sequence_rule);
        vector<int> sorted_ids = collect_footprint_ids(sequence_footprints);
        vector<int> optional_sequence_ids = collect_footprint_ids(optional_sequence_footprints);
        map<int,StackFootprint> footprint_by_id=index_footprints_by_id(sequence_footprints);
        map<int,StackFootprint> optional_footprint_by_id=index_footprints_by_id(optional_sequence_footprints);
        map<int,int> priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
        vector<int> footprint_key_order = sorted_ids;
        map<int,int> best_mandatory_priority_ranks = priority_rank_by_footprint;
        vector<int> best_mandatory_footprint_order = footprint_key_order;
        map<int,int> rotation_choices = initial_rotation_choices(sequence_footprints);
        map<int,int> placement_side_choices = initial_placement_side_choices(sorted_ids);
        map<int,int> optional_priority_rank_by_footprint = priority_ranks_from_footprint_ids(optional_sequence_ids);
        vector<int> optional_footprint_key_order = optional_sequence_ids;
        map<int,int> optional_rotation_choices = initial_rotation_choices(optional_sequence_footprints);
        map<int,int> optional_placement_side_choices = initial_placement_side_choices(optional_sequence_ids);
        vector<int> updated_mandatory_footprint_order = sorted_ids;
        SkylineConstructionState construction_state;
        SkylineConstructionState optional_construction_state;
        int optional_construction_count=0;
        for(int iter=0; iter<=mutation_limit; ++iter){

            if(iter==0){
                priority_rank_by_footprint = priority_ranks_from_footprint_ids(sorted_ids);
                footprint_key_order = sorted_ids;
                construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
            } else {
                if(mandatory_footprints_same_shape){
                    priority_rank_by_footprint = best_mandatory_priority_ranks;
                    footprint_key_order = best_mandatory_footprint_order;
                    if(iter==1){
                        for(auto& kv: rotation_choices) kv.second ^= 1;
                    } else {
                        rotation_choices = perturb_footprint_choice_bits(rotation_choices, updated_mandatory_footprint_order, rng);
                        placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, updated_mandatory_footprint_order, rng);
                    }
                    construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
                } else {
                    (void)rng.random();
                    priority_rank_by_footprint = perturb_footprint_priorities_by_swap_ratio(best_mandatory_priority_ranks, updated_mandatory_footprint_order, footprint_order_swap_ratio, footprint_by_id, rng);
                    footprint_key_order = best_mandatory_footprint_order;
                    rotation_choices = perturb_footprint_choice_bits(rotation_choices, updated_mandatory_footprint_order, rng);
                    placement_side_choices = perturb_footprint_choice_bits(placement_side_choices, updated_mandatory_footprint_order, rng);
                    construction_state = make_skyline_construction_state(sequence_footprints, priority_rank_by_footprint, footprint_key_order, rotation_choices, placement_side_choices);
                }
            }

            vector<PlacedFootprintBlock> mandatory_blocks;
            auto mandatory_result=construct_fresh_skyline_layout( construction_state, pallet_width, length_limit, mandatory_area, rng, true, &mandatory_blocks);
            updated_mandatory_footprint_order = mandatory_result.footprint_order;
            if(mandatory_result.feasible){
                if(mandatory_result.used_length < best_mandatory_used_length){
                    best_mandatory_used_length=mandatory_result.used_length;
                    if(iter>0) { best_mandatory_priority_ranks = priority_ranks_from_footprint_ids(updated_mandatory_footprint_order); best_mandatory_footprint_order = updated_mandatory_footprint_order; }
                }
                if(optional_footprints_same_shape){
                    if(optional_construction_count==0){
                        optional_priority_rank_by_footprint = priority_ranks_from_footprint_ids(optional_sequence_ids);
                        optional_footprint_key_order = optional_sequence_ids;
                    } else {
                        if(optional_construction_count==1){
                            for(auto& kv: optional_rotation_choices) kv.second ^= 1;
                        } else {
                            optional_rotation_choices = perturb_footprint_choice_bits(optional_rotation_choices, optional_sequence_ids, rng);
                            optional_placement_side_choices = perturb_footprint_choice_bits(optional_placement_side_choices, optional_sequence_ids, rng);
                        }
                    }
                    optional_construction_state = make_skyline_construction_state(optional_sequence_footprints, optional_priority_rank_by_footprint, optional_footprint_key_order, optional_rotation_choices, optional_placement_side_choices);
                } else {
                    if(iter==0){
                        optional_priority_rank_by_footprint = priority_ranks_from_footprint_ids(optional_sequence_ids);
                        optional_footprint_key_order = optional_sequence_ids;
                        optional_construction_state = make_skyline_construction_state(optional_sequence_footprints, optional_priority_rank_by_footprint, optional_footprint_key_order, optional_rotation_choices, optional_placement_side_choices);
                    } else {
                        (void)rng.random();
                        optional_priority_rank_by_footprint = perturb_footprint_priorities_by_swap_ratio(optional_priority_rank_by_footprint, optional_sequence_ids, footprint_order_swap_ratio, optional_footprint_by_id, rng);
                        optional_rotation_choices = perturb_footprint_choice_bits(optional_rotation_choices, optional_sequence_ids, rng);
                        optional_placement_side_choices = perturb_footprint_choice_bits(optional_placement_side_choices, optional_sequence_ids, rng);
                        optional_construction_state = make_skyline_construction_state(optional_sequence_footprints, optional_priority_rank_by_footprint, optional_footprint_key_order, optional_rotation_choices, optional_placement_side_choices);
                    }
                }
                long long current_optional_value=0;
                vector<int> mandatory_loaded_counts=count_loaded_footprints_by_part_type(mandatory_result.loaded_footprint_ids, mandatory_part_type_by_footprint, part_types.size());
                vector<int> optional_loaded_counts(part_types.size(),0);
                vector<EvaluatedFootprintBlock> candidate_layout = convert_blocks_to_evaluated_layout(mandatory_blocks, part_types, mandatory_part_type_by_footprint, false, false);
                if(!optional_footprints.empty()){
                    Skyline residual_skyline = rebuild_skyline_from_placed_blocks(pallet_width, mandatory_blocks);
                    vector<PlacedFootprintBlock> optional_blocks;
                    auto optional_result=construct_skyline_layout( optional_construction_state, pallet_width, std::move(residual_skyline), mandatory_result.used_length, pallet_length, optional_area, rng, false, &optional_blocks);
                    ++optional_construction_count;
                    optional_loaded_counts=count_loaded_footprints_by_part_type(optional_result.loaded_footprint_ids, optional_part_type_by_footprint, part_types.size());
                    current_optional_value=optional_value_from_loaded_counts(part_types,assigned_part_types,optional_loaded_counts,false);
                    auto opt_rects=convert_blocks_to_evaluated_layout(optional_blocks, part_types, optional_part_type_by_footprint, false, true);
                    candidate_layout.insert(candidate_layout.end(), opt_rects.begin(), opt_rects.end());
                }
                bool improve = !best.feasible || current_optional_value > best.optional_value ||
                               (current_optional_value == best.optional_value && candidate_layout.size() > best.placed_rects.size());
                if(improve){
                    best.feasible = true;
                    best.optional_value = current_optional_value;
                    best.loaded_mandatory_count_by_part_type = mandatory_loaded_counts;
                    best.loaded_optional_count_by_part_type = optional_loaded_counts;
                    best.placed_rects = std::move(candidate_layout);
                }
                if(stop_at_optional_value_bound && best.optional_value>=optional_value_bound) return best;
            }
        }
    }
    return best;
}

template<class RNG>
static PalletPackingResult evaluate_integrated_skyline_packing(const vector<PartTypeData>& part_types, const vector<int>& assigned_part_types, int pallet_width, int pallet_length, int mutation_limit, double footprint_order_swap_ratio, RNG& rng, const PackingEvaluationOptions& options = {}){

    auto d=build_pallet_packing_data(part_types,assigned_part_types);
    if(options.run_static_precheck){
        string reason;
        if(mandatory_loading_bounds_certify_infeasibility(d.mandatory_footprints,pallet_width,pallet_length,&reason)) {
            PalletPackingResult out;
            out.static_lb_infeasible = reason != "lower bound preprocessing exception";
            return out;
        }
    }
    auto er1=search_mandatory_then_optional_skyline(part_types,assigned_part_types,d.mandatory_footprints,d.optional_footprints,d.mandatory_part_type_by_footprint,d.optional_part_type_by_footprint,pallet_width,pallet_length,d.mandatory_area,d.optional_area,mutation_limit,footprint_order_swap_ratio,rng);
    if(!er1.feasible) return er1;
    PalletPackingResult best = er1;
    if(er1.optional_value < d.optional_value_bound){
        auto er2=search_common_priority_skyline(part_types,assigned_part_types,d.combined_footprints,d.part_type_by_footprint,pallet_width,pallet_length,d.merged_area,mutation_limit,footprint_order_swap_ratio,rng);
        if(er2.feasible && er2.optional_value > best.optional_value) best = er2;
    }
    best.feasible = true;
    return best;
}
