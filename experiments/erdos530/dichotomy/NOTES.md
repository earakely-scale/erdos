# Erdős #530 beyond 2/(3√3), step 2: a structure/randomness dichotomy (task t-8e05f20b68)

The October 2026 sidon-palomar report and Park's independent November proof give the universal lower coefficient 2/(3√3) ≈ 0.3849. The gains below depend on the stated hypotheses. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)

* **Theorem B**, an exact lattice (Fourier) formula for the probability that k given points fall
  in one retained fibre. It contains the pair lemma (k = 2) and the triple formula of
  `../beyond2/NOTES.md` as special cases.
* **Proposition C**, a universal triple bound: every three distinct integers collide with
  probability at least 1/(16m²), half the independent value.
* **Theorem D**, the "randomness" half of the plan, as an exact finite inequality. If a weighted
  count R₄(A) of solutions to linear equations Σξᵢaᵢ = 0, Σξᵢ = 0 inside A is small
  (ρ₄ := mR₄(A)/n < 1/81), then A has a Sidon subset of size
  (2/(3√3) + (2/√3)(1/81 − ρ₄) − o(1))√n.
* **Proposition E**, which says exactly where the plan stops. Every A of diameter at most about
  3n²/32 has ρ₄ ≥ 5/162, so neither bracket of Theorem D gives a gain for it (the first bracket,
  which needs ρ₄ < 1/81, already fails below diameter about 3n²/16). Random subsets of [1, n^{3/2}] have
  ρ₄ → ∞ but no additive structure in the Balog–Szemerédi–Gowers sense. So step (b) of the
  plan (BSG plus progressions) cannot cover the complement of step (a). Raw even Bonferroni
  truncations of higher degree 2r are void up to diameter ~n^{2r−2} (Proposition E′). For these
  specific bounds, the rare θ that put the whole set into one fibre are enough to make the moments
  large. No additive structure is needed for that.
* **Proposition F**, two per-fibre truncations that remove the obstruction:
  E Γ ≥ E #{s : N_s ≥ 3} and, separately, E Γ ≥ (3/K) S_K(A). A positive gain follows from a
  lower bound E #{s : N_s ≥ 3} ≥ γn. I could not prove that bound for all A
  (**Conjecture G**). Monte Carlo for seven families gives γ ≥ 0.014.

Claim status: Theorem B, Proposition C, Theorem D, Lemma D′, Propositions E, E′ and F, and the
conditional corollary of Conjecture G and the single-modulus Remark after it are proved on paper below. Theorem B is also checked numerically against exact quadrature
(`fourier_check.py`). Conjecture G is supported only by computation (`clusters.py`). Nothing
here is Lean-checked.

## 0. Setting (as in ../NOTES.md)

A ⊂ ℤ with |A| = n. Real sets reduce to this case by a Freiman 2-isomorphism. Fix m ≥ 1 and
h = 1/(2m). Take θ, η independent and uniform on [0,1), and set x_a = a·m·θ + η. Then
B = {a : {x_a} < 1/2}, φ(a) = ⌊x_a⌋ mod m, and N_s = |B ∩ φ⁻¹(s)|. Let S ⊂ ℤ_m be a Singer
set and t ∈ ℤ_m uniform. By Lemma 4 of ../NOTES.md, the occupied labels in t+S yield a Sidon
subset of A of that size. Averaging over t,

    ℓ(A) ≥ (|S|/m) · E H,      H := #{s ∈ ℤ_m : N_s ≥ 1}.                     (0.1)

For k ≥ 1, 1 = k − C(k,2) + C(k−1,2). Put D(k) := C(k−1,2) for k ≥ 1 and D(0) := 0. The
exact pair lemma (E Σ_s C(N_s,2) = C(n,2)/(4m)) and P(a ∈ B) = 1/2 give

    E H = n/2 − n(n−1)/(8m) + E Γ,      Γ := Σ_s D(N_s) ≥ 0.                  (0.2)

The term n/2 − n(n−1)/(8m) produces 2/(3√3) at m ~ 3n/4. Every improvement is a lower
bound E Γ ≥ γn. Then ℓ(A) ≥ (2/(3√3) + 2γ/√3 − o(1))√n (with m/n → 3/4 and |S|/√m → 1).
Write T_k := Σ_s C(N_s, k). Then E T_k = Σ over k-subsets of P_k(a), where P_k(a) is the
probability that all k points lie in B with one common label.

## 1. Theorem B (lattice formula for k-point collisions)

Let J = [0,h) ⊂ 𝕋 = ℝ/ℤ, ĉ(ξ) := ∫₀^h e(−ξx) dx (e(x) = e^{2πix}), so ĉ(0) = h and
|ĉ(ξ)| = |sin(πξh)|/(π|ξ|) ≤ min(h, 1/(π|ξ|)). For a = (a₁,…,a_k) ∈ ℤ^k (k ≥ 2) let

    Λ(a) := {ξ ∈ ℤ^k : Σ ξ_i = 0, Σ ξ_i a_i = 0}.

**Theorem B.**  P_k(a) = m · Σ_{ξ∈Λ(a)} Π_{i=1}^k ĉ(ξ_i), and the series converges absolutely.
The term ξ = 0 is the "independent" value m h^k = 1/(2^k m^{k−1}).

*Proof.* (i) *Reduction to a torus integral.* Let r be uniform on {0,…,m−1}, independent of
everything, and replace η by η + r. Every x_a shifts by r, so retention is unchanged and every
label shifts by the same r. The event "all a_i ∈ B with a common label" is therefore unchanged.
Now φ₀ := (η + r)/m mod 1 is uniform on 𝕋 and independent of θ. With z_i := a_iθ + φ₀ mod 1,
x_{a_i} mod m = m z_i. So a_i is retained with label s iff z_i ∈ J_s := s/m + J. The J_s
(s = 0,…,m−1) are disjoint because h < 1/m. Hence
P_k = Σ_s ∫∫_{𝕋²} Π_i 1_{J_s}(a_iθ + φ) dθ dφ. Translating φ by s/m shows that all m terms
are equal, so

    P_k = m ∫∫_{𝕋²} Π_i f(a_iθ + φ) dθ dφ,      f := 1_J.

(ii) *Absolute convergence.* Let u(ξ) := |ĉ(ξ)| ≤ min(h, 1/(π|ξ|)). Then u ∈ ℓ^p(ℤ) for every
p > 1. The sum Σ_{ξ∈ℤ^k, Σξ_i=0} Π u(ξ_i) is the k-fold convolution u*⋯*u at 0. By Young's
inequality with exponents p_i = k/(k−1) (Σ 1/p_i = k−1, target ℓ^∞), it is at most
‖u‖_{k/(k−1)}^k < ∞. Since Λ(a) is a subset of {Σξ_i = 0}, the series in the theorem converges
absolutely.

(iii) *Trigonometric polynomials.* For trigonometric polynomials g_i(z) = Σ_ξ ĝ_i(ξ) e(ξz),
expanding gives ∫∫ Π_i g_i(a_iθ+φ) = Σ_{ξ} Π ĝ_i(ξ_i) · [Σξ_i a_i = 0][Σξ_i = 0]. This holds
because ∫∫ e((Σξ_i a_i)θ + (Σξ_i)φ) dθ dφ is 1 if both sums vanish and 0 otherwise.

(iv) *Limit.* Let σ_L f be the Fejér means of f. They are trigonometric polynomials with
coefficients ĉ(ξ)(1 − |ξ|/(L+1))₊, and 0 ≤ σ_L f ≤ 1. By Fejér's theorem σ_L f(z) → f(z) at
every continuity point, that is, for z ∉ {0, h}. For each i the map (θ,φ) ↦ a_iθ + φ pushes
Lebesgue measure on 𝕋² to Lebesgue measure on 𝕋. So Π_i σ_L f(a_iθ+φ) → Π_i f(a_iθ+φ) for
almost every (θ,φ), and dominated convergence (bound 1) handles the left side. On the right
side each term tends to Π ĉ(ξ_i) and is bounded by Π u(ξ_i). That bound is summable by (ii),
so dominated convergence handles the right side too. Apply (iii) to g_i = σ_L f. ∎

**Checks.** (k = 2) If a₁ ≠ a₂, then Λ = {0}, so P₂ = m h² = 1/(4m). This is exactly the pair
lemma of ../NOTES.md. (k = 3) For (0,p,q) with gcd(p,q) = 1, Λ = {j(p−q, q, −p) : j ∈ ℤ},
which gives P₃ = m Σ_j ĉ((p−q)j)ĉ(qj)ĉ(−pj). `fourier_check.py` compares Theorem B with exact
piecewise-linear quadrature of P_k = m∫₀¹[h − span(0,⟨d₁t⟩,…,⟨d_{k−1}t⟩)]₊ dt. The k = 3 case
matches the Theorem 2 formula of ../beyond2, and the k = 4 case is the same proof with one more
point. For k = 3 the absolute error is below 10⁻¹⁵ (6 triples, m ∈ {1,2,3,5}). For k = 4 the
relative error of the truncated lattice sum is below 5·10⁻⁶ (4 quadruples, m ∈ {1,2,3}).

**Corollary B′ (structure functional).** Let

    R_k(A) := Σ_{k-subsets a ⊂ A} Σ_{ξ ∈ Λ(a)∖{0}} Π_i min(h, 1/(π|ξ_i|)).

Then |E T_k − C(n,k)/(2^k m^{k−1})| ≤ m R_k(A). R_k is a weighted count of solutions of the
linear equation Σξ_i a_i = 0 (with Σξ_i = 0) in k distinct elements of A. Solutions with all
|ξ_i| ≤ 1/h ≈ 2m get weight about h^k, and the weight decays like Π 1/|ξ_i| beyond that.
For k = 4 the vectors ξ ∈ Λ(a) that are permutations of ±(1,1,−1,−1) are the four-distinct
equal-sum quadruples. Let Q₄(A) be the number of 4-subsets {a,b,c,d} ⊂ A with a + b = c + d for
some pairing. (A 4-subset has at most one such pairing, since a+b = c+d and a+c = b+d force b = c.)
Each such subset contributes the two vectors ±ξ, each of weight min(h, 1/π)⁴, so

    R₄(A) ≥ 2 min(h, 1/π)⁴ Q₄(A)    (= 2h⁴ Q₄(A) for m ≥ 2).

This bound involves only Q₄, not the full additive energy E(A) = #{a+b = c+d in A⁴}. E(A) also
counts the trivial solutions ({a,b} = {c,d}, at least 2n² − n of them) and the three-value
solutions 2a = c + d. Neither kind appears in R₄: they are not relations among four distinct
elements. So R₄ is not bounded below by any multiple of E(A). The powers in Lemma D′ have
R₄ → 0 at fixed n, m while E(A) ≥ 2n² − n. R₄ also counts every other small-coefficient relation
among four distinct elements, for example ξ = (1,−2,1,0) for a 3-AP inside the 4-subset.

## 2. Proposition C (universal triple bound)

**Proposition C.** For distinct integers a < b < c, P₃ ≥ 1/(16m²). Hence
E T₃ ≥ C(n,3)/(16m²) for every n-element A ⊂ ℤ.

*Proof.* Write (p,q) = ((b−a)/d, (c−a)/d), with d = gcd. ../beyond2 Theorem 2 (accepted) gives
P₃ = m∫₀¹[h − span(0,⟨pt⟩,⟨qt⟩)]₊ dt and P₃ ≥ 1/(8m²) − 1/(2q²).
New lower bound: for |t − j| < h/q (j ∈ ℤ), |p(t−j)| < |q(t−j)| < h ≤ 1/2. So the centred
residues are p(t−j) and q(t−j), the span is q|t−j|, and the integrand is h − q|t−j|. One such
triangle of area h²/q lies in each period, so P₃ ≥ m h²/q = 1/(4mq).
If q ≤ 4m, then 1/(4mq) ≥ 1/(16m²). If q > 4m, then 1/(8m²) − 1/(2q²) > 1/(8m²) − 1/(32m²) > 1/(16m²). ∎

## 3. Theorem D (the randomness side)

**Theorem D.** For every n-element A ⊂ ℤ, every m ≥ 1 and every Sidon set S ⊂ ℤ_m,

    ℓ(A) ≥ (|S|/m) · [ n/2 − n(n−1)/(8m) + C(n,3)/(16m²) − C(n,4)/(16m³) − m R₄(A) ].

With the triple main term instead, the bracket also holds with
C(n,3)/(8m²) − m R₃(A) in place of C(n,3)/(16m²).

*Proof.* For k ∈ ℕ, the accepted alternating-sum identity Σ_{j=1}^{4}(−1)^{j+1}C(k,j) =
1 − C(k−1,4) (k ≥ 1) gives D(k) = C(k,3) − C(k,4) + C(k−1,4) ≥ C(k,3) − C(k,4). It is
trivially true for k = 0. So E Γ ≥ E T₃ − E T₄. Use Proposition C (or Corollary B′ for k = 3)
for the lower bound on E T₃ and Corollary B′ (k = 4) for the upper bound on E T₄. Then insert
into (0.2) and (0.1). ∎

**Asymptotics.** Take Singer moduli m ~ 3n/4 and put ρ_k := m R_k(A)/n. Then
C(n,3)/(16m²) ~ n/54, C(n,3)/(8m²) ~ n/27 and C(n,4)/(16m³) ~ n/162. Every A with ρ₄ ≤ 1/81 − ε
satisfies

    ℓ(A) ≥ (2/(3√3) + (2/√3)(1/81 − ρ₄) − o(1)) √n,

that is, δ = (2/(81√3))(1 − 81ρ₄) ≈ 0.01426(1 − 81ρ₄). If also ρ₃ is small, the gain is
(2/√3)(5/162 − ρ₃ − ρ₄), which tends to (2/√3)(5/162) ≈ 0.0356 as ρ₃ + ρ₄ → 0.

ρ₃ = ρ₄ = 0 is impossible: Λ(a) is cut out of ℤ^k by two linear equations, so it has rank at
least k − 2 ≥ 1 for k ≥ 3. But ρ₃ + ρ₄ can be made arbitrarily small for fixed n and m.

**Lemma D′ (small-R limit).** Fix n, m and let A_B := {B, B², …, B^n}. Then R₃(A_B) → 0 and
R₄(A_B) → 0 as B → ∞.

*Proof.* Let a = (B^{e_1},…,B^{e_k}) with distinct exponents, and let 0 ≠ ξ ∈ Λ(a). Let j be the
index with largest e_j among the i with ξ_i ≠ 0. Then |ξ_j|B^{e_j} = |Σ_{i≠j, ξ_i≠0} ξ_i B^{e_i}|
≤ k‖ξ‖_∞ B^{e_j−1}, so ‖ξ‖_∞ ≥ B/k. Hence the inner sum of R_k for this a is at most
Σ_{ξ∈ℤ^k, Σξ_i=0, ‖ξ‖_∞ ≥ B/k} Π_i u(ξ_i), with u(ξ) = min(h, 1/(π|ξ|)). By the proof of
Theorem B(ii) this is the tail of an absolutely convergent series that does not depend on B, so
it tends to 0. There are finitely many k-subsets. ∎

So for every n there is an n-element set with ρ₃ + ρ₄ as small as wanted, and Theorem D gives
it ℓ ≥ (|S|/m)[n/2 − n(n−1)/(8m) + C(n,3)/(8m²) − C(n,4)/(16m³) − o_B(1)]. With m ~ 3n/4 that is
about 0.385 + 0.036 = 0.421 times √n, still below the Poisson heuristic 0.4513 of
../NOTES.md §3. (This is a statement about these particular sets only. A_B is a Sidon set
anyway, so it says nothing new about ℓ(N).) m has not been re-optimised here.

## 4. Where the plan stops

**Proposition E (Theorem D is void for sets of small diameter).** Let A ⊂ ℤ have diameter
below X. Then E T₄ ≥ C(n,4)/(16mX), so

    m R₄(A) ≥ C(n,4)/(16mX) − C(n,4)/(16m³).

With m ~ 3n/4 this gives ρ₄ ≥ (1 − o(1)) n²/(288X) − (1 + o(1))/162, with o(1) uniform in X.
(The first o(1) is relative: n²/X can be large.) In particular ρ₄ ≥ 1/81 whenever
X ≤ (3/16 − o(1))n² (since 1/81 + 1/162 = 1/54 and 288/54 = 16/3). So the first bracket of
Theorem D gives nothing for any A of diameter at most about 3n²/16.

The second bracket (triple main term C(n,3)/(8m²) − mR₃) has gain (2/√3)(5/162 − ρ₃ − ρ₄) + o(1),
and this is at most (2/√3)(5/162 − ρ₄) + o(1) because ρ₃ ≥ 0. The displayed bound gives ρ₄ ≥ 5/162
whenever (1 − o(1))n²/(288X) ≥ 6/162 = 1/27 + o(1), that is, whenever X ≤ (3/32 − o(1))n² (since
288/27 = 32/3). So for every A of diameter at most about 3n²/32, neither bracket of Theorem D gives
any gain over 2/(3√3).

*Proof.* Translating A does not change the law of the fibre counts. Translating by c replaces η
by η + cmθ; write that as an integer plus {η + cmθ}, which is uniform and independent of θ.
The integer shifts every label by the same amount. So assume A ⊂ [1, X). If θ < 1/(4mX) and
η < 1/4, then every x_a lies in [η, η + 1/4) ⊂ [0, 1/2). So A is one retained fibre and
T₄ = C(n,4). This event has probability 1/(16mX). The bound on R₄ follows from Corollary B′. ∎

**Why step (b) cannot close the gap.** The plan's step (b) assumes that large structured counts
force additive structure (BSG, long progressions). Proposition E shows otherwise. A random
n-subset A of [1, Y], Y = n^{3/2}, has ρ₄ ≥ (1 − o(1)) n^{1/2}/288 − O(1) → ∞ by Proposition E.

*Its additive energy is o(n³) with high probability.* Let E(A) be the number of (a,b,c,d) ∈ A⁴
with a + b = c + d. Split by the set of distinct values. Trivial quadruples ({a,b} = {c,d}):
at most 2n². Non-trivial ones with four distinct values: at most Y³ quadruples in [1,Y]⁴, each
lying in A with probability at most (n/Y)⁴. Non-trivial ones with exactly three distinct values
(a = b or c = d): at most 2Y² quadruples, each with probability at most (n/Y)³. (For a uniform
n-subset, r given distinct points all lie in A with probability C(Y−r, n−r)/C(Y, n) ≤ (n/Y)^r.)
So E E(A) ≤ 2n² + n⁴/Y + 2n³/Y = O(n^{5/2}). By Markov, P(E(A) ≥ n^{11/4}) = O(n^{−1/4}) → 0.

*Consequence.* If A' ⊂ A has |A'| ≥ cn and |A' + A'| ≤ K|A'|, then by Cauchy–Schwarz
E(A) ≥ E(A') ≥ |A'|⁴/|A'+A'| ≥ c³n³/K. So w.h.p. every such A' has K ≥ c³n^{1/4} → ∞, and
neither BSG nor Freiman gives a linear-size piece of bounded doubling.

Its bounded-cluster triple statistics are generic: the Monte Carlo below gives S₆ ≈ 0.035n and
E #{s : N_s ≥ 3} ≈ 0.021n, the same as for random subsets of [1, n³]. The rare θ (probability
about 1/(mX)) that compress all of A into one fibre are by themselves enough to make the fourth
moment large (Proposition E). This is a sufficient cause, which I do not claim is the only one.

**Proposition E′ (raw even Bonferroni truncations are void below diameter ~n^{2r−2}).** For
r ≥ 2 let Bonf_{2r}(k) := Σ_{j=1}^{2r} (−1)^{j+1} C(k,j). This is the raw degree-2r lower
truncation of 1{k ≥ 1}, used with the exact moments E T_j. For A of diameter below X,

    E Σ_s Bonf_{2r}(N_s) ≤ n/2 − C(n−1, 2r)/(16mX).

So with m ~ 3n/4 the bound is negative (void) once X ≤ (1 − o(1)) n^{2r−2}/(6·(2r)!). For
2r = 4 this matches Proposition E up to constants. Raising the degree makes the obstruction
worse.

*Proof.* The binomial identity Σ_{j=0}^{J}(−1)^j C(k,j) = (−1)^J C(k−1,J) (k ≥ 1) with J = 2r
gives, pointwise, Bonf_{2r}(k) = 1{k ≥ 1} − C(k−1,2r) for k ≥ 1, and Bonf_{2r}(0) = 0. Hence
Σ_s Bonf_{2r}(N_s) = H − Σ_{s: N_s≥1} C(N_s−1, 2r) ≤ H − C(n−1,2r)·1{one fibre holds all of A},
since every remainder term is ≥ 0. Take expectations: E H ≤ E|B| = n/2, and by the proof of
Proposition E the single-fibre event has probability at least 1/(16mX). ∎

This concerns only raw truncations. Weighted per-fibre truncations such as Proposition F are
not covered. So Theorem D and the raw truncations of Proposition E′ can give a gain only for
sets of diameter ≳ n², whatever is done in step (b). This says nothing about other ways of using
the moments.

**Proposition F (per-fibre truncations remove the obstruction).** For every K ≥ 3, these are
two separate lower bounds:

    (F1)  E Γ ≥ E #{s : N_s ≥ 3},
    (F2)  E Γ ≥ (3/K) S_K(A),      S_K(A) := E Σ_s C(N_s,3) 1{3 ≤ N_s ≤ K}.

Here S_K(A) = E T₃ − W_K(A) ≥ C(n,3)/(16m²) − W_K(A), with W_K(A) := E Σ_s C(N_s,3) 1{N_s > K}.
So, for Singer moduli with m/n → 3/4: if E #{s : N_s ≥ 3} ≥ γn, then (F1) gives
ℓ(A) ≥ (2/(3√3) + 2γ/√3 − o(1))√n. If W_K ≤ (1−λ)C(n,3)/(16m²), then (F2) gives the same with
γ = 3λ/(54K) − o(1).

*Proof.* (F1): D(k) = C(k−1,2) ≥ 1 for k ≥ 3, and D(k) ≥ 0 always. (F2): C(k−1,2) = (3/k)C(k,3)
≥ (3/K)C(k,3) for 3 ≤ k ≤ K, and D ≥ 0 otherwise. Then apply (0.2), Proposition C and (0.1). ∎

The two bounds cannot be chained. The submitted version claimed E #{s : N_s ≥ 3} ≥ (3/K)S_K,
which is false: 1 < C(k−1,2) for k ≥ 4. Reviewer's counterexample: A = {0,1,2,3}, m = 1, K = 4.
There E T₃ = 1/2 and E T₄ = 1/12, so E #{N_s ≥ 3} = E T₃ − 3E T₄ = 1/4 < 3/8 = (3/4)S₄.

The single-fibre event of Proposition E adds about C(n,3)/(16mX) ≈ n²/(72X) to W_K. That
is o(n) once X ≫ n. For smaller diameters, though, W_K can exceed E T₃/2 (interval, n = 240:
W₆ ≈ 0.64n against T₃ ≈ 0.68n). So Proposition F needs the bounded count E #{s : N_s ≥ 3}
directly.

**Conjecture G.** There are γ > 0, η ∈ (0, 1/4) and n₀ such that for every n ≥ n₀, every
n-element A ⊂ ℤ and every integer m with (3/4 − η)n ≤ m ≤ 3n/4,
E_m #{s : N_s ≥ 3} ≥ γn. (E_m is the law of §0 with this m.)

**Corollary (conditional on G).** ℓ(N) ≥ (2/(3√3) + 2γ/√3 − o(1))√N.

*Proof.* Fix ε ∈ (0, η). By the prime number theorem, for all large n there is a prime q with
m := q² + q + 1 ∈ [(3/4 − ε)n, 3n/4]: the admissible q fill an interval of length
≍ ε√n, and it contains a prime once n is large. Singer's theorem gives a Sidon set S ⊂ ℤ_m with
|S| = q + 1 ≥ √m. Combine (0.1), (0.2), (F1) and G (valid because m is in G's window, since
ε < η): ℓ(A) ≥ (√m/m)[n/2 − n²/(8m) + γn]. Put c = m/n ∈ [3/4 − ε, 3/4]. Then
ℓ(A)/√n ≥ c^{−1/2}(1/2 − 1/(8c) + γ), which is continuous in c and equals 2/(3√3) + 2γ/√3 at
c = 3/4. So ℓ(N) ≥ (2/(3√3) + 2γ/√3 − κ(ε))√N for large N, with κ(ε) → 0 as ε → 0. Letting
ε → 0 gives the claim. ∎

**Remark (the single value m = ⌊3n/4⌋ suffices).** The reduction in the proof of Theorem B(i)
works for any event that is invariant under a common cyclic shift of the labels. Applied to
#{s : N_s ≥ 3}, it gives

    E_m #{s : N_s ≥ 3} = m · P( #{a ∈ A : {aθ + φ} ∈ [0, 1/(2m))} ≥ 3 ),

where (θ, φ) is uniform on 𝕋². Indeed, the r-shift permutes the labels cyclically and leaves the
count unchanged. The m terms Σ_s P(#{a : z_a ∈ J_s} ≥ 3) are then equal after translating φ by
s/m. The law of (θ, φ) does not depend on m. Under this coupling the interval [0, 1/(2m)) widens
as m decreases, so the count inside it can only grow. Hence m ↦ E_m #{N_s ≥ 3}/m is
nonincreasing, and for m' ≤ m₀ := ⌊3n/4⌋,

    E_{m'} #{N_s ≥ 3} ≥ (m'/m₀) E_{m₀} #{N_s ≥ 3}.

So a single-modulus version "E_{m₀} #{N_s ≥ 3} ≥ γn for all n ≥ n₀" implies Conjecture G with
γ replaced by (1 − 4η/3 − o(1))γ, for any η ∈ (0, 1/4). The window form and the corollary above
stay as stated. The Monte Carlo tests only m = ⌊3n/4⌋, which by this remark is the relevant case.

**Where exactly it stops.** The degree-4 Bonferroni bound (Theorem D) gives no gain, with either
bracket, on sets of diameter at most about 3n²/32. Its first bracket already gives none below about
3n²/16. The raw degree-2r truncation is void below diameter about
n^{2r−2}/(6(2r)!) (Proposition E′, from the same single-fibre event). The bounded-weight count E #{s : N_s ≥ 3} has no exact formula. A
second-moment lower bound (E T₃)²/E[T₃²] involves 6-point collisions, which blow up through
the same compression events. The missing ingredient is an *anti-concentration* statement: the
θ-measure on which three points of A share a fibre cannot be carried entirely by θ on which
more than K points share a fibre. For A = [1, n], heuristically, θ near p/q with q ≈ n/5
splits A into q bounded clusters on a set of θ of positive measure, which would give γ > 0 for
intervals. I have not made this rigorous, nor found an argument covering all A.

## 5. Computation (`clusters.py`, seeded, stdlib only; logs `clusters.log`, `clusters480.log`)

Monte Carlo over (θ, η) with m = ⌊3n/4⌋. All values are divided by |A|, which is n except in one
case. The 2D GAP is {i + 10nj : 0 ≤ i < L, 0 ≤ j < ⌊n/L⌋} with L = ⌊√n⌋. For n = 240 this is
15 × 16 = 240 points. For the nominal n = 480 row it is 21 × 22 = 462 points, run with m = 360
(= ⌊3·480/4⌋, not ⌊3·462/4⌋ = 346) and normalized by 462. The log header "divided by n" means
divided by |A|. "gain" is E Γ, the
exact excess over the pair baseline in (0.2). F3 = E #{s : N_s ≥ 3}. S₆, W₆, T₃ and T₄ are as
above. The reference values are: generic T₃ ≈ 1/27 ≈ 0.037, universal bound
T₃ ≥ C(n,3)/(16m²n) ≈ 0.018, generic T₄ ≈ 1/162 ≈ 0.006.

n = 240, m = 180, 20000 draws (`clusters.log`):

| family | gain | F3 | S₆ | W₆ | T₃ | T₄ |
|---|---:|---:|---:|---:|---:|---:|
| interval [1,n] | 0.0638 | 0.0142 | 0.0416 | 0.6419 | 0.6835 | 28.9959 |
| random n-subset of [1,n^1.5] | 0.0340 | 0.0212 | 0.0349 | 0.0894 | 0.1243 | 2.6236 |
| random n-subset of [1,n²] | 0.0313 | 0.0223 | 0.0362 | 0.0009 | 0.0371 | 0.0072 |
| random n-subset of [1,n³] | 0.0312 | 0.0224 | 0.0363 | 0.0002 | 0.0365 | 0.0060 |
| 2D GAP √n × √n | 0.0411 | 0.0169 | 0.0411 | 0.0363 | 0.0774 | 0.0904 |
| n/5 blocks of 5 | 0.0417 | 0.0168 | 0.0414 | 0.0509 | 0.0924 | 0.2504 |
| squares | 0.0321 | 0.0209 | 0.0353 | 0.0101 | 0.0454 | 0.0427 |

n = 480, m = 360, 10000 draws (`clusters480.log`): F3 is 0.0146, 0.0216, 0.0226, 0.0226,
0.0161, 0.0166, 0.0213 in the same order, and gain lies between 0.0316 and 0.0687.

Findings. (i) F3 ≥ 0.014 in every family at both sizes, with the minimum at the interval. So
Conjecture G is consistent with these families. (ii) T₃, T₄ and W₆ are heavy-tailed: they are
dominated by rare compression events, and the estimates for the interval and for random
subsets of [1, n^{1.5}] change by factors of 2–9 between runs and sizes (for example, interval
T₄ is 29.0 at n = 240 and 3.2 at n = 480). T₃ and T₄ are far above generic for the interval,
random subsets of [1, n^{1.5}], the GAP, the blocks and the squares, as Proposition E predicts for
diameter well below n² (and, for the squares, at diameter n², through their own structure). This
does not hold for all families of diameter ≲ n²: both random[n²] rows sit near the generic values
(T₄ = 0.0072 and 0.0063 against 0.0061). That agrees with Proposition E, whose single-fibre excess
in T₄/n at X = n² is only about 1/288 ≈ 0.0035. The bounded quantities F3 and S₆ are stable.
(iii) For random subsets of [1, n²] and [1, n³], T₃ and T₄ sit at their generic values and
gain ≈ 0.031, matching the Bonferroni prediction 1/27 − 1/162 ≈ 0.0309.
Monte Carlo standard errors are not reported. The draws are seeded, so `python3 clusters.py
240 20000` reproduces `clusters.log` exactly (checked by a rerun and diff).

## 6. Suggested next tasks

1. Prove Conjecture G for intervals and for random subsets of [1, X] (any X). Each would
   already be a rigorous gain for those families, though not for ℓ(N).
2. Use Theorem B to bound R₄ for sets of diameter ≥ Cn² in terms of explicit solution counts.
   That would make Theorem D effective on that class.
3. Look for an anti-concentration lemma: if three points of A collide with probability ≥ p,
   then on a set of θ of measure ≥ c·p some fibre has between 3 and K points.

The October report uses the base occupancy estimate in §§3–4 and the exact surplus identity (0.2) in Theorem 5.3. Park gives the prime-field proof of the base bound. The triple formula here comes from the earlier swarm computation. [October report, Theorem 5.3](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L492-L535) · [Swarm triple formula](../beyond2/NOTES.md)
