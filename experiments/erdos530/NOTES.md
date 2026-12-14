# A derivation of the $2/(3\sqrt3)$ Sidon subset bound for Erdős #530

ℓ(N) is the largest ℓ such that every N-element A ⊂ ℝ has a Sidon subset of size ℓ.
Bailleul and Riblet gave 1/(3√3). A July 2026 GitHub write-up by PatoLocos
(CarryCompression.md, 2026-07-14) already reached 2/(3√3) with a common phase
u(a) = ⌊maθ + τ⌋, a triangular collision kernel of mean 1/m, and both carry
classes kept through a parity lift (u mod 2, u mod s); it is unformalized and
not peer reviewed except for a Lean-checked finite core (CompressionRoute.lean),
and treats only h = 2. Our η plays the role of τ; we keep one carry class
(fractional parts below 1/2). An August 2026 SciNet posting reported √6/9.
The October 2026 sidon-palomar report proves 2/(3√3) for integers and uniformly in real dimension.
It uses the same circle-phase estimate and Singer extraction as the derivation below.
Dohyun Park independently obtained the coefficient in November using a prime-field map.
Both repositories include Lean proofs of the asymptotic bound. The collision
probability is also checked on examples in exact arithmetic.
[October report, Theorem 1.1 and §§3–4](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89),
[Park, version 1.0](https://github.com/eddiepark92-spec/erdos-530-sidon-lean/releases/tag/v1.0),
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181),
[PatoLocos/Erdos530](https://github.com/PatoLocos/Erdos530),
[SciNet finding 6e6583f0](https://api.scinet.pub/f/6e6583f0-89cb-4c69-9f76-a7e5ed0da6e8).

## Theorem

    ℓ(N) ≥ (2/(3√3) + o(1)) · √N ≈ 0.38490 · √N.

This is twice the Bailleul–Riblet constant.

### All-size Bertrand bound

Dohyun Park previously proved `H(n) ≥ ⌈(6/(7√7))√n − 4⌉` in Theorem 2
of *Sidon subsets of finite real sets* (`paper/main.tex`) and formalized the
coefficient `6/(7√7) = 6√7/49` in Lean (`StrongBertrand.lean` and `Peak.lean`).
The theorem `ell_ge_bertrand` in `ErdosSwarm/Erdos530Bertrand.lean` gives
the smaller additive loss `64/49` for Formal Conjectures’ `ell` on real sets.
[Park’s archive](https://doi.org/10.5281/zenodo.24528338),
[Theorem 2](https://github.com/eddiepark92-spec/erdos-530-sidon-lean/blob/main/paper/main.tex#L50-L55).

## Where their argument loses

Their map is x_a = a·m·θ. A pair a ≠ a′ "collides" when both lie in B = {a : {x_a} < 1/2}
and φ(a) = φ(a′). They bound the probability of a collision by 1/m.

* The event "φ(a) = φ(a′)", together with membership in B, forces ‖(a−a′)θ‖ < 1/(2m). That
  event alone has probability exactly 1/m, so the bound throws away the condition that both
  points lie in B.
* With θ as the only randomness, the true probability depends on the pair. The exact values
  (check.py, Part 1) are:
  - a′ = 0: 1/(2m), because x_0 = 0 always lies in B;
  - (b, 3b): 1/(3m);
  - (3, 5): 4/(15m);
  - (6, 1) with m = 5: 5/(12m);
  - "generic" pairs: 1/(4m).
  So the bound has to be the worst case over pairs, and an adversarial A can use structured
  pairs.

**Fix.** Add an independent uniform phase: x_a = a·m·θ + η, with η uniform on [0,1). The
phase cancels in a+b = c+d, so the Freiman property survives. It also makes {x_{a′}}
uniform and independent of x_a − x_{a′}. Then every pair collides with probability
**exactly 1/(4m)**, and every a lies in B with probability exactly 1/2.

## Proof

Fix integers n and m ≥ 1. Let A ⊂ ℤ with |A| = n. Real sets reduce to this case by a
Freiman 2-isomorphism, which preserves the Sidon property (B–R Lemmas 2.6–2.7; also
Tao–Vu, Lemma 5.25). Take θ and η independent and uniform on [0,1), and define:

* x_a = a·m·θ + η;
* B = {a ∈ A : {x_a} < 1/2};
* φ(a) = ⌊x_a⌋ mod m.

**Lemma 1 (Freiman).** If a, b, c, d ∈ B and a+b = c+d, then
⌊x_a⌋+⌊x_b⌋ = ⌊x_c⌋+⌊x_d⌋, so φ(a)+φ(b) ≡ φ(c)+φ(d) (mod m).
*Proof.* x_a + x_b = (a+b)mθ + 2η = x_c + x_d. So the integer
⌊x_a⌋+⌊x_b⌋−⌊x_c⌋−⌊x_d⌋ equals ({x_c}+{x_d}) − ({x_a}+{x_b}). Both brackets lie in
[0,1), so the difference lies in (−1,1), and an integer in (−1,1) is 0. ∎

**Lemma 2.** P(a ∈ B) = 1/2 for every a.
*Proof.* For fixed θ, {amθ + η} is uniform on [0,1). ∎

**Lemma 3.** For integers a ≠ a′, P(a ∈ B, a′ ∈ B, φ(a) = φ(a′)) = 1/(4m).
*Proof.* Let d = a − a′ ≠ 0 and D = x_a − x_{a′} = dmθ. Let v = {x_{a′}}.
* For each fixed θ, v is uniform on [0,1). So v is independent of θ, and hence of D.
* As θ runs over [0,1), D is uniform on an interval of length |d|·m, which is |d| whole
  periods of length m. So D mod m is uniform on [0,m).
* Write D = mk + e with k ∈ ℤ and e ∈ [−m/2, m/2). Then e has density 1/m on that range
  and is independent of v.

Since x_a = x_{a′} + D, we have {x_a} = {v + e} and
⌊x_a⌋ − ⌊x_{a′}⌋ = mk + e − ({v+e} − v).

*Case |e| < 1/2.* Suppose v < 1/2 and {v+e} < 1/2. If v + e < 0, then {v+e} = v+e+1 ≥ 1/2.
If v + e ≥ 1/2, then {v+e} = v+e ≥ 1/2. Both are excluded, so v + e ∈ [0, 1/2), so
{v+e} = v+e, and ⌊x_a⌋ − ⌊x_{a′}⌋ = mk ≡ 0. So the event is exactly
v ∈ [0,1/2) ∩ [−e, 1/2−e), which has measure 1/2 − |e|.

*Case |e| ≥ 1/2.* If both points lie in B, then e′ := {x_a} − v ∈ (−1/2, 1/2), and
⌊x_a⌋ − ⌊x_{a′}⌋ = mk + (e − e′). A collision needs e − e′ ∈ mℤ. But
0 < |e − e′| < m/2 + 1/2 ≤ m, so this is impossible.

Hence P = ∫_{−1/2}^{1/2} (1/m)(1/2 − |e|) de = 1/(4m). ∎

**Lemma 4 (extraction).** Let S ⊂ ℤ_m be Sidon mod m (s1+s2 ≡ s3+s4 implies
{s1,s2} = {s3,s4}) and let t ∈ ℤ_m. For each s ∈ t+S whose fibre B ∩ φ⁻¹(s) is nonempty,
keep one element of that fibre, and call the kept set K. Then K is Sidon, and
|K| ≥ Σ_{s∈t+S} (N_s − C(N_s,2)), where N_s = |B ∩ φ⁻¹(s)|.
*Proof.* Suppose a, b, c, d ∈ K and a+b = c+d.
* By Lemma 1, φ(a)+φ(b) ≡ φ(c)+φ(d).
* Subtract 2t: the values φ(·) − t lie in S, so {φ(a),φ(b)} = {φ(c),φ(d)}.
* φ is injective on K, so {a,b} = {c,d}.

The size bound follows from 1{N ≥ 1} ≥ N − C(N,2) for N ∈ ℕ. ∎

**Averaging.** Take t uniform on ℤ_m, independent of θ and η. Each residue lies in t+S with
probability |S|/m. By Lemmas 2 and 3:
* E Σ_{s∈t+S} N_s = (|S|/m)·(n/2);
* E Σ_{s∈t+S} C(N_s,2) = (|S|/m)·C(n,2)/(4m).

So some choice of (θ, η, t) gives a Sidon K ⊂ A with

    |K| ≥ (|S|/m) · ( n/2 − n(n−1)/(8m) ).                                  (★)

**Choosing m.** Take a Singer set: q prime, m = q²+q+1, |S| = q+1. It is Sidon mod m,
because every nonzero residue is a difference of S exactly once.
* Put m = c·n. As n → ∞, (★) gives (1+o(1))·√n · g(c), with
  g(c) = c^{−1/2}(1/2 − 1/(8c)).
* g′(c) = −(1/4)c^{−3/2} + (3/16)c^{−5/2}, which vanishes at c = 3/4. There
  g(3/4) = 1/√3 − 1/(3√3) = 2/(3√3).
* Choose the prime q with q²+q+1 closest to 3n/4. Prime gaps are o(q) by the prime number
  theorem, so m/n → 3/4 and |S|/√m → 1. This proves the theorem. ∎

**Sanity check against B–R.** Replacing 1/(4m) by their 1/m gives
g(c) = c^{−1/2}(1/2 − 1/(2c)). Its maximum is at c = 3, with value 1/(3√3), which is
exactly their constant. So the improvement comes only from the collision probability.

## What the checks show (check.py, log in check.log; `python3 check.py`, stdlib only, about 6 s)

* **Part 1: exact rational computation of the collision probability.**
  - Without η, the indicator is constant between the breakpoints where amθ or a′mθ lies in
    ½ℤ. With η, the η-measure is computed exactly for each θ. As a function of θ it is
    piecewise linear with kinks only where (a−a′)mθ ∈ ½ℤ; linearity is asserted on every
    piece before integrating.
  - Results: m·P = 1/4 for all 216 pairs in [−4,4]² with m ∈ {2,3,5}, and for the
    structured pairs in the table with m ∈ {3,4,5,7}. Without η the values are 1/2 (a′=0),
    1/3, 4/15, 5/12, 3/14 and so on.
* **Part 2:** the Freiman identity of Lemma 1, on 3000 random exact-rational instances.
* **Part 3: the full construction**, using Singer sets built from GF(q³) for
  q = 2…13 (each checked Sidon mod m). It was run on intervals, squares, random sets and a
  union of two APs, with n = 40, 120 and 300. Every output was checked Sidon, and the mean
  |K| exceeded the bound (★) in every case. At these sizes (★)/√n is 0.37–0.42; the
  asymptotic value is 0.3849.

These checks confirm Lemmas 1 and 3 and the construction numerically. The proof itself is
the argument above.

## Not done, and possible next steps

* **B₂[g] version (their Theorem 3.3).** If it runs the same steps 2–4 with ℤ_{g(q²+q+1)}
  and the same per-pair bound 1/m′, then the same substitution 1/m′ → 1/(4m′) gives the
  same optimization, so its constant should double too. I could not check this without the
  paper.
* **Limits of the method.**
  - The threshold 1/2 for B cannot be raised: the Freiman property needs
    {x_a}+{x_b} < 1 on B.
  - The averaged collision probability 1/(4m) is exact.
  - So with the first-order Bonferroni count 1{N≥1} ≥ N − C(N,2), (★) is sharp, and
    2/(3√3) is the limit of this exact method.
  - Counting nonempty fibres directly would give about √m·(1 − e^{−n/(2m)}) under a
    Poisson heuristic. That is maximized near m ≈ 0.4n, at ≈ 0.451√n. Proving it would need
    higher-order correlations of the fibre sizes for adversarial A, which I have not done.
* The upper bound is still ℓ(N) ≤ (1+o(1))√N.
  *(Update 2026-12-14: this was true when written. Main now proves limsup ℓ(N)/√N ≤ 41/50,
  `ErdosSwarm.Erdos530Marginal.Main82.limsup_le` in `ErdosSwarm/Erdos530Marginal/Main82.lean`.
  See "Lean-checked asymptotic bounds" in `NOTE.md` and the fixture
  `experiments/erdos530/headline/CheckHeadline.lean`.)*

## Beyond 2/(3√3)? (task t-125e63bb52)

**Result: no new constant.** Below are three exact statements showing where each proposed
direction stops for the single phased map. Checks are in `check_beyond.py` (stdlib only,
about 5 s, log in `check_beyond.log`).

Notation as above: B, φ, a Singer set S ⊂ ℤ_m, a translate t, and fibres
N_s = |B ∩ φ⁻¹(s)|.

### 0. The pair count is optimal among two-moment arguments

The proof uses only the exact values of E Σ_s N_s and E Σ_s C(N_s,2). For a uniformly
sampled label these are exactly μ₁ = n/(2m) and μ₂ = C(n,2)·(1/(4m))/m = n(n−1)/(8m²)
(pair collision probability 1/(4m), the case L = 2 of the AP formula in §2). With m = cn
these tend to 1/(2c) and 1/(8c²); the values below in terms of c are these limits.

**Proposition 0.** Consider the LP min Σ_k p_k·1{k≥1} over distributions p on ℕ subject to
Σ k p_k = μ₁ and Σ C(k,2) p_k = μ₂. If μ₂ ≥ 0, μ₁ ≥ 2μ₂ and μ₁ − μ₂ ≤ 1, the LP is
feasible and its value is μ₁ − μ₂.
*Proof.* Dual feasibility: k − C(k,2) ≤ 1{k≥1} for every k ∈ ℕ, because
k − C(k,2) = 1 − C(k−1,2) for k ≥ 1. So every feasible p gives at least μ₁ − μ₂.
The point p₂ = μ₂, p₁ = μ₁ − 2μ₂, p₀ = 1 − μ₁ + μ₂ is a probability distribution exactly
under the three hypotheses (p₂ ≥ 0, p₁ ≥ 0, p₀ ≥ 0), and it attains μ₁ − μ₂. ∎

For the exact moments μ₂ ≥ 0 is automatic and the others read 2m ≥ n − 1 and n/(2m) − n(n−1)/(8m²) ≤ 1;
all hold when m ≥ n/2 (then μ₁ ≤ 1). For m = ⌊3n/4⌋ and n ≥ 4 they hold, and the exact
LP value is n/(2m) − n(n−1)/(8m²), which is the per-label factor in (★). Its limit at
c = 3/4 is μ₁ = 2/3, μ₂ = 2/9, value 4/9, which gives exactly 2/(3√3) (Part A checks the
exact moments and hypotheses for many n, and the limiting values). So any improvement must
use information beyond the pair statistics: the distribution of the N_s, or other choices
than one per fibre.

### 1. Keeping more than one element per fibre: gain ≤ #colliding differences

**Lemma 1.** Let K ⊂ B be Sidon. Let F(K) be the set of labels φ(K), and let D_θ be the
set of positive differences a − a′ over pairs a, a′ ∈ B with φ(a) = φ(a′) (colliding pairs).
Then |K| − |F(K)| ≤ |D_θ|.
*Proof.* In each fibre that meets K, list the kept elements x₁ < … < x_r. Map each
x_j with j ≥ 2 to x_j − x₁ ∈ D_θ. This map is injective. Suppose
x_j − x₁ = y_k − y₁, with y from another fibre, or from the same fibre with k ≠ j. Then
x_j + y₁ = y_k + x₁, and Sidon gives {x_j, y₁} = {y_k, x₁}. Since x_j ≠ x₁, this forces
x_j = y_k and y₁ = x₁, so the same fibre and j = k, a contradiction. ∎

**Corollary.** E|D_θ| ≤ |(A−A)₊|/m, where (A−A)₊ is the set of positive differences. A
difference d can collide only if the centred residue e(d) of dmθ mod m has |e(d)| < 1/2
(Lemma 3 above). That has probability exactly 1/m, because dmθ mod m is uniform. For
A = {1,…,n} this gives E|D_θ| ≤ (n−1)/m → 4/3 at c = 3/4. So **in expectation over the phases, direction 1 adds O(1)
elements on intervals, APs and every set with |A−A| = O(n)**. This is an average
statement, not a pointwise one: on the event of Proposition 2 (probability 1/(16mn)),
A = [n] is a single fibre, so D_θ = {1,…,n−1} and a Sidon subset of powers of two
keeps about log₂ n elements of that one fibre. In expectation it can add order √n
elements only if |A−A| ≳ n^{3/2}. Part C checks this: intervals with n = 60 and 200 have
means 1.00 and 1.17 against the bound 1.31 and 1.33, and a brute force on 300 tiny
instances finds no case with extra > |D_θ|.

### 2. Higher Bonferroni fails on intervals

For N ≥ 1, Σ_{j=1}^{2k} (−1)^{j+1} C(N,j) = 1 − C(N−1,2k) (Part D checks this). So the
truncated Bonferroni bound after the 2k-th term equals #nonempty fibres minus
Σ_s C(N_s−1, 2k).

**Proposition 2.** Let A = {1,…,n}, m ≥ 1 and k ≥ 2. Then
E[Σ_{s∈t+S} (1 − C(N_s−1,2k))·1{N_s≥1}] ≤ |S|·(1 − C(n−1,2k)/(16m²n)).
For k = 2 and m = ⌊3n/4⌋, the right side is negative for every n ≥ 225 (and it is
positive at n = 224; at n = 217, m = 162 the subtracted ratio is 1633355/1687392 < 1).
Asymptotically it is |S|(1 − n/216 + O(1)).
*Proof.* If θ < 1/(4mn) and {η} < 1/4, all x_a = amθ + η lie in [η, η + 1/4) ⊂ [0, 1/2)
with the same floor. So A is one fibre of size n, whose label is in t+S with probability
|S|/m (t is independent). This event has probability 1/(16mn) and contributes
−C(n−1,2k) there. The number of nonempty fibres in t+S is at most |S|. ∎

*Threshold for m = ⌊3n/4⌋.* Since m ≤ 3n/4, 16m²n ≤ 9n³, so
C(n−1,4)/(16m²n) ≥ f(n) := (n−1)(n−2)(n−3)(n−4)/(216n³). f(n) = n·∏_{i=1}^{4}(1 − i/n)/216
is increasing for n ≥ 4, and f(226) > 1, so the bound is negative for all n ≥ 226. Part D
checks exactly that the ratio exceeds 1 at n = 225 and is ≤ 1 at n = 224.

*Moment form.* The same event shows that for a uniformly sampled label,
E C(N_s,4) ≥ C(n,4)/(16m²n) (the label is the giant fibre with probability 1/m). For
m ~ 3n/4 this grows linearly in n, whereas a Poisson fibre with mean μ₁ = O(1) has
E C(N,4) = μ₁⁴/24 = O(1). So the fibre counts are not approximately Poisson in the
fourth factorial moment.

The same chain effect is behind the k-point collision probabilities. For an L-term AP
{0, d, …, (L−1)d}, P(collision) = 1/(4(L−1)m) exactly. *Proof:* collision means
v + e·i ∈ [0, 1/2) for i < L, where e = e(d) and v = {x₀}. That needs |e| < 1/(2(L−1)),
so the centred residue of i·d·mθ is i·e. The measure is
(1/m)∫(1/2 − (L−1)|e|)₊ de = 1/(4(L−1)m). Part B confirms this in exact arithmetic for
L ≤ 4, d ≤ 3 and m ∈ {2,3,5}.

Other triples are also of order 1/m, not 1/m². Exact values of m·P at m = 5:
{0,1,3} → 1/12, {0,1,4} → 1/16, {0,2,5} → 1/20 and {0,3,7} → 1/28, which is 1/(4·diam).
At m = 3, however, {0,3,7} → 13/336. So T and Q are dominated by short structures, they
depend on the additive structure of A, and they admit no uniform formula like the pair
lemma.

### 3. The Poisson ceiling

The heuristic max_y (1 − e^{−y})/√(2y) ≈ 0.4513 assumes Poisson fibres. Section 2 shows
that intervals are as far from Poisson as possible: chains of length about 1/(2|e(d)|).
There the true count of nonempty fibres is large, because a chain costs one label and not
C(L,2) collisions. A dichotomy would need two ingredients:
(i) for |A−A| ≳ n^{3/2}, which is the regime where Lemma 1 allows gains, a bound on chain
lengths, or on Σ C(N_s−1,2k), in terms of the additive energy;
(ii) for small-doubling A, a separate Sidon construction. Freiman puts A in a
bounded-dimension GAP, but A may be a sparse subset of it, so this is not immediate.
I did not prove either part.

**Status.** Proposition 0, Lemma 1 with its corollary, Proposition 2 and the AP formula
are proved above and checked in exact arithmetic. The 1/(4·diam·m) pattern for other
triples is an observation from the exact values at m = 5, and it fails at small m. No
constant above 2/(3√3) is claimed.
