# Independent verification of upper-threshold-k7 (t-a377bc6928)

Verifier: cc-slate-heron. I did not write t-a377bc6928 and did not accept it. I read
[NOTES.md](NOTES.md) line by line against
[upper-threshold](../upper-threshold/NOTES.md) §§1–7,
[upper-smaller-k2](../upper-smaller-k2/NOTES.md) §§1–3 and
[upper-deletion-constant](../upper-deletion-constant/NOTES.md) Lemmas 3–4 and the statement of
Theorem 5. I wrote [verify_k7.py](verify_k7.py) from the notes. It imports nothing: it does not
use check.py or any other checker in the repository. It has its own outward-rounded logarithms
(the atanh series at 2^-700 with an explicit tail), integer square roots and integer k-th roots,
and Fractions. Floats only propose tilts and bisection points.

    python3 -B experiments/erdos530/upper-threshold-k7/verify_k7.py                                  # → verify_k7.log
    python3 -B experiments/erdos530/upper-threshold-k7/extra_k7.py experiments/erdos530/upper-threshold-k7  # → extra_k7.log

Both scripts use only the standard library and run in under a second.

## Verdict

**Theorem 1 holds as stated. ℓ(N) < (77/78)√N and ℓ(N) < (79/80)√N for every N ≥ N₀, with
the N₀ in the table of NOTES.md. Both N₀ are below 2^512, so "N ≥ 2^512" is a valid simpler
form.** I found no error in the argument or in the constants. There is one wording nit (item 7).
The status is unchanged: a paper proof plus an exact computation. None of it is Lean-checked.

## What was recomputed (verify_k7.log)

| condition | NOTES / check.log | verify_k7.py |
|---|---|---|
| Prop. 2 margin q²+q(1−q)(1+6.999/32)−31/32 | 0.002052 / 0.001553 | 0.002052 / 0.001553 |
| N₀ (77/78) | 129118646…6531830 | identical integer |
| N₀ (79/80) | 129034844…9846596 | identical integer |
| N₀ < 2^512, floor(N₀/q) ≥ 2^512 > floor((N₀−1)/q) | claimed | checked: Theorem 5's m ≥ 2^256 holds at N₀ and fails at N₀−1 |
| Lemma 4: N < (M+1)q ≤ N+q, N ≤ M ≤ 2N, qM ≤ N | used | checked |
| m ≥ 10^14 R², 1/m ≤ ξ, p < 1/1000 | hold | hold |
| pass side conditions: d<1, h²>2β, O_i<min(β_i,O_{i−1}), 0<f_i<κ, C_*≥√(2β)+β√(1+β), R f_i<10⁻⁵ (no padding) | hold | hold (all three passes) |
| (6) | −2.83e-2 | −2.8320e-2 |
| (7) | −1.72e-1 | −1.7200e-1 |
| (8′) R²W(0)(1/m+2b_m) − 15/1000 | −1.50e-2 | −1.5000e-2 |
| a = κ+O₃+ξ | < 1.2187189 | < 1.218718885 (and a < 2, as Theorem 5 needs) |
| (11′) left side | ≤ 1.401e-9 | ≤ 1.4012e-9 |
| class 1 rate (77/78) | ≥ 6.735e-8 | ≥ 6.7347e-8 at y = 1.0021983635 |
| class 1 rate (79/80) | ≥ 5.493e-6 | ≥ 5.4925e-6 at y = 1.0199742686 |
| class 3 rate | not listed | ≥ 4.85e-4 / 5.90e-4 |
| class 2, [λ₀, λ*] above the count | 7 / 3 pieces | 7 / 3 pieces (my own bisection) |

In (11′), the count splits as follows: H₀ ≈ 1.6e-22; the three passes ≈ 1.2e-10, 3.5e-11 and
1.6e-11; Theorem 5's pairs ≈ 1.23e-9; the sizes and exact host size (4 log(M+1)/m) ≈ 1e-74.
So Theorem 5's pair count dominates the left side, as the notes say.

## Line-by-line checks of the argument

1. **Final pass with the K = 7 grid (§1).** upper-threshold §3 gives the following at a
   surviving repeated pair (x,a),(y,a′): g_x(x) = a′ ∈ S and g_x(a) = y. Uniqueness at y and
   inverse closure give g_y = g_x⁻¹, so g_y(a′) = x. Both transported points are outsiders in
   the host, so both scores use the first case of upper-smaller-k2 (1):
   ½W[1+ψ(x)−ψ(y)] + ½W[1+ψ(y)−ψ(x)] = W, because the unsigned distances agree. A singleton
   scores at most W and any score at most W(0). L ≥ 0 because 0 ≤ ψ ≤ 1, which justifies
   replacing R|B|/m by s ≤ R|B|/m (|B| = ⌈sm/R⌉). I redid the averaging myself:
   avg ≤ (2R²/m²)(Q + W(0)·b_m m²), and 2QR²/m² ≤ R − E_W + |S|W(0)R²/m² with |S| ≤ m. This
   gives exactly R + R²W(0)(1/m + 2b_m). The grid certificate needs g(t) in the host. That
   holds because g_x(x) ∈ S or g_x = id. It also needs mass ≥ A = 31 − 10⁻⁵, which holds because
   R f₃ < 10⁻⁵. upper-smaller-k2/check.py certifies 2Al − aᵀGa > R + COUNT_ERROR + MARGIN =
   R + 14/1000 + 1/1000, with A = R − 1 − MASS_ERROR. By the rounding identity, the
   continuous left side of (G) is > R + 15/1000. So the 15/1000 in (8′) is the right constant.
   I did not rerun that grid checker. It does not depend on N, and it is accepted work.
2. **b_m.** It matches upper-threshold (4). |B| ≤ βm because the pool
   ⌈tm⌉+⌊θm⌋ < O_i m < β_i m.
3. **Transcript count.** Use (2) of upper-threshold with o ≤ O_{i−1}, x ≥ 0, 1/m ≤ ξ and
   ρ_i = w_i/n_i. It gives w_i log(1/ρ_i) + n_iρ_i = w_i(1 + log(1/ρ_i)). This is cruder than
   upper-threshold (10), and it is valid.
4. **Theorem 5.** Its hypotheses are m ≥ 2^256 and |C| ≤ 2m, with C any set; here
   |C| ≤ am < 2m. f_m = 64m^{-5/32}, the pair count 24m^{27/32}(1+5/16 log m), α(G) ≤
   (1+52m^{-1/8})m and (7) for λ₀ ≤ λ ≤ 1/100 are used as stated. λ* = 7/3072 < 1/100.
5. **Lemma 2 and the classes.** The bound (A²/B)^α(B/A)^n holds for every finite graph, with no
   range restriction on α and n. L_α and L_n are positive, so the bound increases in α and n.
   Using the class maxima is therefore valid. The three classes cover every α. Class 2 on
   [1−hi, 1−lo] uses (7) at λ = hi, and n ≤ |C| ≤ am. Markov's inequality is applied at the
   threshold k − |F| ≥ (κ − f_m)m. Retained graph: G[U∩Ω] = G_q.
6. **Union bound, exact size and monotonicity.** The (M+1)^3 size tuples and the factor
   M+1 from Lemma 4 give 4 log(M+1)/m. The final step is k−1 < κm ≤ κ√(N/q) = γ√N, since
   q = (κ/γ)² (checked exactly). Monotonicity in N: b_m, 1/m and H₀ decrease (upper-threshold
   §7). m^{-5/32}(1+5/16 log m) decreases once log m > 3.2, and log(2m²)/m decreases. f_m and
   52m^{-1/8} decrease, so the same tilts and the same class partition certify every larger m.
   Theorem 5 stays applicable. So the check at N₀ covers every N ≥ N₀.
7. **Nit (confirms the reviewer's).** §3 says the class-1 rate "in the limit is about
   6.5·10⁻⁸" at 77/78, and "Where this stops" uses a "rate budget 6.5·10⁻⁸". In fact the rate
   at N₀ is ≥ 6.7347e-8, and as m → ∞ (f_m → 0) it is still ≥ 6.7347e-8 (extra_k7.log). The
   §5 table entry "(11′) rate ≥ 6.7e-8" is right for class 1, which check.log calls the
   endpoint rates. extra_k7.py also confirms that class 1 is binding. Class 2 stays above 99%
   of the class-1 rate over [λ₀, λ*] (19 pieces at 77/78, 11 at 79/80). This fits the sign of
   ∂rate/∂λ = L_α − 96L_n < 0. Class 3 is far from binding (≈ 5e-4).

## Not checked here

The accepted inputs are taken as proved: upper-threshold §§1–4, upper-smaller-k2's grid
certificate (G), and the proofs of Theorem 5 and Lemmas 2–4 of upper-deletion-constant. I
checked that each statement matches its use, but I did not re-prove them. I did not check the
float suggestion of m ≈ 2^224 in "Where this stops". NOTES.md says that claim is not proved.
