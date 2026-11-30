#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

// Complete finite domain propagation.  No discovery code is imported,
// no resource cutoff is present, and every available named color is tried.
// The only symmetry reduction is fixing one specified vertex to color zero.
static int order, palette;
static std::array<std::uint64_t, 64> neighbors{};
static std::uint64_t nodes = 0, contradictions = 0;
static std::array<unsigned char, 64> answer{};

static bool search(std::array<unsigned char, 64> domains,
                   std::uint64_t unassigned) {
    ++nodes;
    std::vector<int> queue;
    std::uint64_t scan = unassigned;
    while (scan) {
        int v = __builtin_ctzll(scan);
        scan &= scan - 1;
        if (domains[v] == 0) {
            ++contradictions;
            return false;
        }
        if (__builtin_popcount(static_cast<unsigned>(domains[v])) == 1)
            queue.push_back(v);
    }
    while (!queue.empty()) {
        int v = queue.back();
        queue.pop_back();
        const std::uint64_t bit = std::uint64_t{1} << v;
        if (!(unassigned & bit)) continue;
        const unsigned char color = domains[v];
        if (__builtin_popcount(static_cast<unsigned>(color)) != 1) {
            std::cerr << "Invalid propagation state\n";
            std::exit(2);
        }
        unassigned &= ~bit;
        std::uint64_t adjacent = neighbors[v] & unassigned;
        while (adjacent) {
            int w = __builtin_ctzll(adjacent);
            adjacent &= adjacent - 1;
            if (domains[w] & color) {
                domains[w] &= static_cast<unsigned char>(~color);
                if (!domains[w]) {
                    ++contradictions;
                    return false;
                }
                if (__builtin_popcount(static_cast<unsigned>(domains[w])) == 1)
                    queue.push_back(w);
            }
        }
    }
    if (!unassigned) {
        answer = domains;
        return true;
    }
    int chosen = -1, best_size = 100, best_degree = -1;
    scan = unassigned;
    while (scan) {
        int v = __builtin_ctzll(scan);
        scan &= scan - 1;
        int size = __builtin_popcount(static_cast<unsigned>(domains[v]));
        int degree = __builtin_popcountll(neighbors[v] & unassigned);
        if (size < best_size || (size == best_size && degree > best_degree)) {
            chosen = v;
            best_size = size;
            best_degree = degree;
        }
    }
    unsigned choices = domains[chosen];
    while (choices) {
        unsigned color = choices & -choices;
        choices &= choices - 1;
        auto child = domains;
        child[chosen] = static_cast<unsigned char>(color);
        if (search(child, unassigned)) return true;
    }
    return false;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::ifstream in(argv[1]);
    int edge_count, fixed;
    if (!(in >> order >> edge_count >> palette >> fixed)) return 2;
    if (order <= 0 || order >= 64 || palette <= 0 || palette > 7
        || fixed < 0 || fixed >= order) return 2;
    for (int i = 0; i < edge_count; ++i) {
        int v, w;
        if (!(in >> v >> w) || v < 0 || w <= v || w >= order) return 2;
        if (neighbors[v] & (std::uint64_t{1} << w)) return 2;
        neighbors[v] |= std::uint64_t{1} << w;
        neighbors[w] |= std::uint64_t{1} << v;
    }
    std::array<unsigned char, 64> domains{};
    for (int v = 0; v < order; ++v)
        domains[v] = static_cast<unsigned char>((1u << palette) - 1);
    domains[fixed] = 1;
    const bool colorable = search(domains, (std::uint64_t{1} << order) - 1);
    if (colorable) {
        for (int v = 0; v < order; ++v) {
            if (__builtin_popcount(static_cast<unsigned>(answer[v])) != 1) return 3;
            std::uint64_t adjacent = neighbors[v];
            while (adjacent) {
                int w = __builtin_ctzll(adjacent);
                adjacent &= adjacent - 1;
                if (answer[v] == answer[w]) return 3;
            }
        }
    }
    std::cout << "{\"vertices\":" << order << ",\"edges\":" << edge_count
              << ",\"palette\":" << palette << ",\"fixed_vertex\":" << fixed
              << ",\"colorable\":" << (colorable ? "true" : "false")
              << ",\"nodes\":" << nodes << ",\"contradictions\":" << contradictions
              << ",\"complete\":true,\"resource_cutoff\":false,"
              << "\"unused_color_symmetry_pruning\":false}\n";
    return 0;
}
