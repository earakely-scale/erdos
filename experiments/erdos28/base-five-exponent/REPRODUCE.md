# Independent enclosure of τ = digitLogExponent 5 {0,1,3}

`indep_check.py` is a second checker for the enclosure in [README.md](README.md) (line 6). It was written from the README's description alone; `check.py` was never opened. The script does not read, import, exec or call `check.py`, and it does not open `check.log` at run time. The only use of the recorded `check.log` was to compare the word counts afterwards. It uses only the Python standard library.

## Command

From the repository root:

```
python3 -I experiments/erdos28/base-five-exponent/indep_check.py
```

Options: `--m M [M ...]` sets the tail depths (default `10 12`, allowed range 1..13). `--brute-k K` sets the largest word length for the brute-force check (default 6, range 0..7). Running with `python3 -O` raises `RuntimeError`, because the checks are asserts.

## Output (Python 3.12.3, one core, host load ≈ 12 on 4 cores)

```
T_0..T_4 rebuilt from c_s of D = {0,1,3}: match the README table.
Brute force, word lengths 0..6: 19531 targets, 597871 ordered pairs; every T_w(1,0) = (P_k(n), P_k(n+5^k)).
Distinct rationals sent to decimal ln (prec 50): 64966; integer log unit 10^-40.
m = 10: 29524 words before the tail, 59049 tail words.
  0.322960386893 <= tau <= 0.322970324720   (width 9.938e-06)
  outward to 8 decimals: 32296038/10^8 < tau < 32297033/10^8
m = 12: 265720 words before the tail, 531441 tail words.
  0.322965303523 <= tau <= 0.322966927048   (width 1.624e-06)
  outward to 8 decimals: 32296530/10^8 < tau < 32296693/10^8
  nested inside the m = 10 enclosure.
README endpoints 32296038/10^8 and 32297033/10^8 reproduced at m = 10;
the m = 12 enclosure lies strictly inside them, width < 2e-6.
Runtime 7.9 s, Python 3.12.3.
```

Wall time: 8.0 s (`time`). Peak memory: about 200 MB (`/usr/bin/time -v`), mostly the 531,441 level-12 matrices.

**Result.** At m = 10, rounding outward to 8 decimals gives exactly the README's 32296038/10⁸ < τ < 32297033/10⁸. At m = 12 the enclosure is **0.32296530 < τ < 0.32296693**: strictly inside the README interval, with width 1.62·10⁻⁶. Both match the task's float prototype ([0.3229603869, 0.3229703247] and [0.3229653035, 0.3229669270]) to the printed digits. The word counts at m = 10 (29,524 and 59,049) match the README's.

## What the script does

1. **Maps.** It computes the ordered digit-pair counts c_s of D = {0,1,3} (and asserts 1,2,1,2,2,0,1 for s = 0..6). It then builds T_r(A,B) = (A c_r + B c_{r−1}, A c_{r+5} + B c_{r+4}) from the README identity P_{k+1}(n+Qr+5Qℓ) = A c_{r+5ℓ} + B c_{r+5ℓ−1}, and checks it against the README table on a grid of (A,B).
2. **Brute force.** For every word length k ≤ 6 it counts the ordered pairs of k-digit words in D by their sum. For every target n < 5^k it asserts that T_w(1,0), applied from the least significant digit of n, equals (P_k(n), P_k(n+5^k)). This covers 19,531 targets and 597,871 pairs.
3. **Series.** With E = {0,1,2}, it uses the README's series and tail enclosure in the form

   5H = log 12 + Σ_{j<m} 2/5^{j+1} Σ_{w∈E^j} log(P(θ_w)/12) + tail,
   5^{−m} Σ_{w∈E^m} log(P_w^−/12) ≤ tail ≤ 5^{−m} Σ_{w∈E^m} log(P_w^+/12),

   and τ = 5H/(5 log 5). The weights 2/5^{j+1} on the 3^j words of length j < m, and 5^{−m} on the 3^m tail words, sum to exactly 1 (asserted). That is why log 12 can be pulled out once.
   - For each word, T_w is an exact integer matrix, built as T_{wr} = T_r·T_w. θ_w = a/(a+b) for T_w(1,0) = (a,b).
   - P(θ)/12 = (2+u)(3+4u)/6 with u = θ(1−θ) = ab/(a+b)². It is an exact reduced fraction.
   - P_w^− is the smaller of the two endpoint values, for T_w(1,0) and T_w(0,1). P_w^+ is 18 (u = 1/4) if the two endpoint fractions lie on opposite sides of 1/2, i.e. (a−b)(c−d) ≤ 0. Otherwise P_w^+ is the larger endpoint value. P is increasing in u, so endpoints are compared by u, exactly.

## How the outward rounding is done

- Every logarithm is of an exact rational x ≥ 1: either x ∈ [1, 3/2], or x = 12 or 5. The script converts x with one `decimal` division and takes `Decimal.ln`, both at 50 significant digits.
- The Python documentation specifies `ln` as correctly rounded (ROUND_HALF_EVEN), and the division is correctly rounded in the context. ln is 1-Lipschitz on [1, ∞) and |ln x| < 3, so |L − ln x| < 10⁻⁴⁷ for the computed value L.
- Each L is stored as the integer interval [⌊L·10⁴⁰⌋ − 1, ⌈L·10⁴⁰⌉ + 1], in units of 10⁻⁴⁰. This interval contains 10⁴⁰·ln x with a margin of about 10⁷ times the error.
- The weighted sums are exact integer arithmetic: the weights are 2·5^{m−1−j} over the common denominator 5^m.
- τ's lower bound is (lower 5H)/(5·upper log 5), and its upper bound is (upper 5H)/(5·lower log 5). Both are exact `Fraction`s, since every quantity is positive.
- The printed 8-decimal bounds are ⌊lo·10⁸⌋ and ⌈hi·10⁸⌉.
- A non-rigorous sanity assert also checks that every cached interval contains `math.log(x)·10⁴⁰` to float accuracy.

## What this does not cover

- **The paper argument.** This checks the arithmetic and the code, not the paper's argument. That argument comprises:
  - the identity τ log 5 = H;
  - the tail weight 5^{−m} per suffix;
  - the claim that the earlier carry puts θ between the two endpoint fractions;
  - the extremes of P on that interval;
  - the recovery of the ordinary count A_k.

  The script implements those statements as the README states them.
- **The brute force** checks only the carry recurrence, for k ≤ 6. It does not check the series.
- **The Lean theorems** cited in the README (the block-limit identification and the two density tails) are checked by `scripts/check.sh`, not here.
- **`check.py`'s own steps**: its atanh series for the logarithms, its 10¹² integer scale, and its length-5 histogram comparison. This script uses a different logarithm method (`decimal`'s ln) and did not inspect that code.
