// Independent replay of the Green14 H1 or H3 preorder refutation. No solver linkage.
#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

constexpr int board = 218;
enum class Color : unsigned char { unknown, blue, red };

struct State {
    std::array<Color, board> color{};
    std::array<int, board> red{};
    int red_count = 0;

    void force_blue(int p) {
        if (p < 0 || p >= board) return;
        if (color[p] == Color::red) throw std::runtime_error("inconsistent red triple");
        color[p] = Color::blue;
    }

    void force_red(int p) {
        if (color[p] != Color::unknown) throw std::runtime_error("redundant or inconsistent assignment");
        color[p] = Color::red;
        for (int idx = 0; idx < red_count; ++idx) {
            const int q = red[idx];
            const int lo = std::min(q, p);
            const int hi = std::max(q, p);
            const int gap = hi - lo;
            force_blue(lo - gap);
            force_blue(hi + gap);
            if (gap % 2 == 0) force_blue(lo + gap / 2);
        }
        red[red_count++] = p;
    }
};

struct Checker {
    std::istream &input;
    std::vector<std::pair<int, int>> rows;
    std::uint64_t splits = 0, forces = 0, leaves = 0;
    int depth = 0;

    void visit(State state, int level) {
        depth = std::max(level, depth);
        if (level > board) throw std::runtime_error("excessive branch depth");
        const int lo = input.get(), hi = input.get();
        if (lo < 0 || hi < 0) throw std::runtime_error("truncated certificate");
        const int tag = lo + 256 * hi;
        if (tag < board) {
            if (state.color[tag] != Color::unknown) throw std::runtime_error("invalid split");
            ++splits;
            auto red_child = state;
            red_child.force_red(tag);
            visit(red_child, level + 1);
            state.force_blue(tag);
            visit(state, level + 1);
            return;
        }

        const bool force = tag >= 4096;
        const int row = tag - (force ? 4096 : 256);
        if (row < 0 || row >= static_cast<int>(rows.size()))
            throw std::runtime_error("unrecognized tag or row");
        const auto [start, step] = rows[row];
        int unknown = 0, empty_point = -1;
        for (int j = 0; j < 15; ++j) {
            const int p = start + j * step;
            if (state.color[p] == Color::red) throw std::runtime_error("row contains fixed red");
            if (state.color[p] == Color::unknown) {
                ++unknown;
                empty_point = p;
            }
        }
        if (unknown != (force ? 1 : 0)) throw std::runtime_error("invalid unit or conflict");
        if (force) {
            ++forces;
            state.force_red(empty_point);
            visit(state, level + 1);
        } else {
            ++leaves;
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const std::string target = argv[1];
    if (target != "H1" && target != "H3") return 2;
    const int right_red = target == "H1" ? 112 : 114;
    std::ifstream input(argv[2], std::ios::binary);
    if (!input) return 2;
    Checker c{input, {}};
    for (int d = 1; 14 * d < board; ++d)
        for (int a = 0; a + 14 * d < board; ++a) c.rows.emplace_back(a, d);
    try {
        State initial;
        for (int p = 109; p < right_red; ++p) initial.force_blue(p);
        for (int p : {108, right_red, 217}) initial.force_red(p);
        c.visit(initial, 0);
        if (input.get() != std::char_traits<char>::eof()) throw std::runtime_error("trailing data");
        if (input.bad() || c.leaves != c.splits + 1) throw std::runtime_error("invalid traversal");
        std::cout << target << " verified: " << c.splits << " splits, " << c.forces << " forced, "
                  << c.leaves << " conflicts, depth " << c.depth << ", "
                  << c.rows.size() << " candidate progressions\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "rejected: " << e.what() << " after "
                  << c.splits + c.forces + c.leaves << " justified records\n";
        return 1;
    }
}
