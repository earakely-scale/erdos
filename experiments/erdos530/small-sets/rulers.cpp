// Enumerate all increasing integer Sidon k-tuples with first mark 0 and last <= D.
// This bounded search supplies the complete lists behind the deletion certificates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int mask_bits = 12;
constexpr int max_marks = 16;
using Lengths = std::array<int, max_marks + 1>;
std::array<Lengths, 1 << mask_bits> free_gap_span;

void prepare_gap_bounds() {
    for (int mask = 0; mask < (1 << mask_bits); ++mask) {
        int d = 1;
        for (int r = 1; r <= max_marks; ++r) {
            while (d <= mask_bits && (mask & (1 << (d - 1)))) ++d;
            free_gap_span[mask][r] = free_gap_span[mask][r - 1] + d;
            ++d;
        }
    }
}

template <typename Mask>
class Search {
public:
    Search(int size, int diameter, const Lengths& lengths, bool list)
        : size(size), diameter(diameter), lengths(lengths), list(list) {}

    bool run() { return extend(1, 0, 1); }

private:
    int size, diameter;
    const Lengths& lengths;
    bool list;
    std::array<int, max_marks> marks{};

    bool extend(int count, Mask used, Mask back) {
        if (count == size) {
            if (list) {
                for (int i = 0; i < size; ++i)
                    std::cout << marks[i] << (i + 1 == size ? '\n' : ' ');
            }
            return true;
        }
        int last = marks[count - 1];
        int left = size - count;
        // The remaining adjacent gaps are distinct unused positive differences.
        int mask = static_cast<unsigned>(used >> 1) & ((1 << mask_bits) - 1);
        if (last + free_gap_span[mask][left] > diameter) return false;
        int first_gap = 1;
        for (int j = 0; j < count - 1; ++j)
            first_gap = std::max(first_gap, marks[j] + lengths[count + 1 - j] - last);
        // After the next mark a suffix of 'left' marks must still fit.
        int final_gap = diameter - lengths[left] - last;
        bool found = false;
        for (int gap = first_gap; gap <= final_gap; ++gap) {
            Mask added = back << gap;  // new mark minus each old mark
            if (added & used) continue;
            marks[count] = last + gap;
            if (extend(count + 1, used | added, added | 1)) {
                if (!list) return true;
                found = true;
            }
        }
        return found;
    }
};

int catalogue(int size, int diameter) {
    prepare_gap_bounds();
    Lengths lengths{};
    for (int k = 2; k <= max_marks; ++k) lengths[k] = k * (k - 1) / 2;
    // Improve the small span bounds by exhaustive decisions in increasing order.
    for (int k = 4; k <= std::min(10, size - 1); ++k) {
        while (!Search<std::uint64_t>(k, lengths[k], lengths, false).run())
            ++lengths[k];
    }
    if (diameter < 64)
        Search<std::uint64_t>(size, diameter, lengths, true).run();
    else
        Search<__uint128_t>(size, diameter, lengths, true).run();
    return EXIT_SUCCESS;
}
}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("expected MARKS DIAMETER");
        int size = std::stoi(argv[1]);
        int diameter = std::stoi(argv[2]);
        if (size < 2 || size > max_marks || diameter < 1 || diameter >= 128)
            throw std::runtime_error("requires 2..16 marks and diameter 1..127");
        return catalogue(size, diameter);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
