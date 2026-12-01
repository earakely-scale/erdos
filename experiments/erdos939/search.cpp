// Exhaustive search for primitive 4-powerful triples with max(a,b) <= B.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Number = __uint128_t;

constexpr Number max_bound = Number{1000000000000ULL} * 1000000000000ULL;

Number parse_bound(const std::string& argument) {
    if (argument.empty()) {
        throw std::invalid_argument("expected a nonnegative decimal bound");
    }
    Number bound = 0;
    for (char digit : argument) {
        if (digit < '0' || digit > '9') {
            throw std::invalid_argument("expected a nonnegative decimal bound");
        }
        bound = 10 * bound + (digit - '0');
        if (bound > max_bound) {
            throw std::invalid_argument("bound exceeds 10^24");
        }
    }
    return bound;
}

std::string decimal(Number value) {
    std::string digits;
    do {
        digits.push_back('0' + value % 10);
        value /= 10;
    } while (value != 0);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

struct NumberHash {
    std::size_t operator()(Number value) const {
        return static_cast<std::uint64_t>(value)
            + 0x9e3779b97f4a7c15ULL * static_cast<std::uint64_t>(value >> 64);
    }
};

std::vector<unsigned> prime_bases(Number limit) {
    unsigned root = 1;
    while (Number{root + 1} * (root + 1) * (root + 1) * (root + 1) <= limit) {
        ++root;
    }
    std::vector<bool> composite(root + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= root; ++p) {
        if (composite[p]) {
            continue;
        }
        primes.push_back(p);
        if (p <= root / p) {
            for (unsigned multiple = p * p; multiple <= root; multiple += p) {
                composite[multiple] = true;
            }
        }
    }
    return primes;
}

constexpr std::array<unsigned, 4> small_primes{3, 5, 7, 11};
constexpr unsigned mask_count = 1 << small_primes.size();

unsigned small_prime_mask(Number value) {
    unsigned mask = 0;
    for (unsigned i = 0; i < small_primes.size(); ++i) {
        if (value % small_primes[i] == 0) {
            mask |= 1 << i;
        }
    }
    return mask;
}

struct PowerfulNumbers {
    std::array<std::array<std::vector<Number>, mask_count>, 16> odd;
    std::unordered_set<Number, NumberHash> even;

    void enumerate(Number limit, const std::vector<unsigned>& primes,
                   std::size_t first = 0, Number value = 1) {
        if (value % 2 == 0) {
            even.insert(value);
        } else {
            odd[value % 16][small_prime_mask(value)].push_back(value);
        }
        for (std::size_t i = first; i < primes.size(); ++i) {
            Number p = primes[i];
            Number product = value * p * p * p * p;
            if (product > limit) {
                break;
            }
            while (product <= limit) {
                enumerate(limit, primes, i + 1, product);
                product *= p;
            }
        }
    }
};

Number gcd(Number a, Number b) {
    while (b != 0) {
        Number remainder = a % b;
        a = b;
        b = remainder;
    }
    return a;
}

struct Search {
    static constexpr std::size_t slots = 1 << 24;
    const PowerfulNumbers& numbers;
    std::vector<bool> occupied = std::vector<bool>(slots);
    std::array<std::uint64_t, 2> matches{};
    std::uint64_t solutions = 0;

    explicit Search(const PowerfulNumbers& numbers) : numbers(numbers) {
        for (Number value : numbers.even) {
            occupied[slot(value)] = true;
        }
    }

    static std::size_t slot(Number value) {
        return (value / 16) % slots;
    }

    void check(Number x, Number y, Number even, bool even_is_sum) {
        if (!occupied[slot(even)] || !numbers.even.contains(even)) {
            return;
        }
        ++matches[even_is_sum];
        if (gcd(x, y) == 1) {
            ++solutions;
            Number other = even_is_sum ? y : even;
            Number a = std::min(x, other);
            Number b = std::max(x, other);
            std::cout << "solution " << decimal(a) << ' ' << decimal(b)
                      << ' ' << decimal(a + b) << '\n';
        }
    }

    void run(Number lower, Number bound) {
        // The even number is the difference of the two odd numbers.
        for (const auto& residue : numbers.odd) {
            for (unsigned x_mask = 0; x_mask < mask_count; ++x_mask) {
                for (unsigned y_mask = 0; y_mask < mask_count; ++y_mask) {
                    if (x_mask & y_mask) {
                        continue;
                    }
                    const auto& ys = residue[y_mask];
                    for (Number x : residue[x_mask]) {
                        if (x > bound) {
                            break;
                        }
                        Number cutoff = x <= lower ? x + lower : x;
                        auto y = std::upper_bound(ys.begin(), ys.end(), cutoff);
                        for (; y != ys.end() && *y - x <= bound; ++y) {
                            check(x, *y, *y - x, false);
                        }
                    }
                }
            }
        }

        // The even number is the sum. Visit each pair of residue classes once.
        for (unsigned residue = 1; residue < 8; residue += 2) {
            for (unsigned x_mask = 0; x_mask < mask_count; ++x_mask) {
                for (unsigned y_mask = 0; y_mask < mask_count; ++y_mask) {
                    if (x_mask & y_mask) {
                        continue;
                    }
                    const auto& ys = numbers.odd[16 - residue][y_mask];
                    auto start_above_lower = std::upper_bound(ys.begin(), ys.end(), lower);
                    for (Number x : numbers.odd[residue][x_mask]) {
                        if (x > bound) {
                            break;
                        }
                        auto y = x <= lower ? start_above_lower : ys.begin();
                        for (; y != ys.end() && *y <= bound; ++y) {
                            check(x, *y, x + *y, true);
                        }
                    }
                }
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "usage: search B [L]\n";
        return 2;
    }
    try {
        Number bound = parse_bound(argv[1]);
        Number lower = argc == 3 ? parse_bound(argv[2]) : 0;
        if (lower >= bound) {
            throw std::invalid_argument("expected 0 <= L < B");
        }
        PowerfulNumbers numbers;
        numbers.enumerate(2 * bound, prime_bases(2 * bound));
        std::size_t odds = 0;
        for (auto& residue : numbers.odd) {
            for (auto& group : residue) {
                std::sort(group.begin(), group.end());
                odds += group.size();
            }
        }
        std::cout << "lower " << decimal(lower) << "\nbound " << decimal(bound) << "\nodd " << odds
                  << "\neven " << numbers.even.size() << std::endl;
        Search search(numbers);
        search.run(lower, bound);
        std::cout << "even summand matches " << search.matches[0]
                  << "\neven sum matches " << search.matches[1] << '\n';
        std::cout << "solutions " << search.solutions << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
