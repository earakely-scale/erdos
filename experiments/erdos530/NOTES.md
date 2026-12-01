# Erdős #530: Sidon subsets of arbitrary sets, constant 1/(3√3) → 2/(3√3)

ℓ(N) is the largest ℓ such that every N-element A ⊂ ℝ has a Sidon subset of size ℓ.
Record before this note: ℓ(N) ≥ (1/(3√3)+o(1))√N ≈ 0.19245√N (Bailleul–Riblet,
arXiv:2605.03181). I did not have the paper. Their argument is used here as the task
describes it (steps 1–4 in t-a7973a04ad).

**Status: a proof is written out below, and the key probability is checked in exact
arithmetic. It has not been reviewed by a mathematician. There has been no literature check
on whether the random-phase trick is already known, so nothing should go public yet.**

## Theorem

    ℓ(N) ≥ (2/(3√3) + o(1)) · √N ≈ 0.38490 · √N.

This is twice the Bailleul–Riblet constant.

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
