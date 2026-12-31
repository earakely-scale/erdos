// Integer certificate for the integral bound in README.md. GNU C++17.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Wide = __int128_t;
using I = std::int64_t;
constexpr int L = 600001;
constexpr Wide scale = 100000000000LL;

int main() {
    std::vector<int> primes, v, index(L, -1);
    Wide rho = scale;
    for (int p = 2; p <= 71; ++p) {
        if (std::any_of(primes.begin(), primes.end(), [p](int d) { return p % d == 0; }))
            continue;
        primes.push_back(p);
        rho = rho * (p - 1) / p;  // lower bound
    }
    for (int a = 1; a < L; ++a) {
        int r = a;
        for (int p : primes)
            while (r % p == 0) r /= p;
        if (r == 1) {
            index[a] = static_cast<int>(v.size());
            v.push_back(a);
        }
    }
    const int n = static_cast<int>(v.size());
    // For each smooth number list its proper divisors, largest first.
    std::vector<std::vector<int>> divisors(n);
    for (int j = n - 1; j >= 0; --j)
        for (int b = 2 * v[j]; b < L; b += v[j])
            if (index[b] >= 0) divisors[index[b]].push_back(j);
    std::vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(), [&](int j, int h) {
        return divisors[j].size() < divisors[h].size();
    });

    // At x = 1/s the coefficient of y_j, multiplied by 100s, is 100v_j - 47s.
    auto endpoint = [&](int i, int s) -> Wide {
        std::vector<int> deficit(i + 1);
        for (int j = 0; j <= i; ++j)
            deficit[j] = std::max(0, 47 * s - 100 * v[j]);
        I remaining = 0;
        for (int j : order) {
            if (j > i) continue;
            int z = 100 * v[j] - 47 * s;
            if (z <= 0) continue;
            for (int h : divisors[j]) {
                const int w = std::min(z, deficit[h]);
                // w * (y_j - y_h) <= 0
                z -= w;
                deficit[h] -= w;
                if (!z) break;
            }
            remaining += z;
        }
        return remaining;
    };

    Wide raw = 0, chords = 0;
    for (int i = 0; i < n; ++i) {
        const int a = v[i], b = i + 1 < n ? v[i + 1] : L;
        const Wide u = std::max(0, 100 * a - 47 * L);
        raw += scale * (Wide(53) * 53 * L * L - u * u) / (Wide(20000) * a * L * L);

        const Wide num = (b - a) * (b * endpoint(i, a) + a * endpoint(i, b));
        const Wide den = Wide(200) * a * a * b * b;
        chords += (scale * num + den - 1) / den;
    }
    if (raw <= chords) return 1;
    const Wide upper = scale * 2809 / 20000 - rho * (raw - chords) / scale;
    std::cout << "blocks " << n << " scale " << I(scale) << '\n'
              << "rho_lo " << I(rho) << " raw_lo " << I(raw)
              << " chords_hi " << I(chords) << '\n'
              << "coefficient_hi " << I(upper) << " target " << I(scale * 103 / 2000) << '\n';
    return upper * 2000 < 103 * scale ? 0 : 1;
}
