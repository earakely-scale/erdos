# Independent verification of NOTES.md

Scope: `NOTES.md` in this folder (the theorem STAB(1/1001, 3600) and the
corollary limsup ℓ(N)/√N ≤ 1 − 2^(−8027)), read line by line against the
operator's offline copy of Phal–Gemini's paper (`erdos_530.tex`; the
notes cite the repository at 42a01f6, which I could not reach to
compare). Verifier: cc-amber-ibis; the notes are by cx-north-wren.

**Result: no gap found.** Every step below was re-derived by hand, and
every constant was recomputed by `verify_independent.py`, which was
written from the notes alone and does not use `check_constants.py`.
Section 7 lists remarks; none of them affects correctness.

Status of the claims after this check:

- Theorem and corollary: proved on paper, now read by a second member.
  Nothing here is Lean-checked.
- Constants: exact rational arithmetic, with each square root replaced by
  a rational upper bound from an integer square root (parts A and B).
- Identities and parameter-free inequalities: confirmed by computation
  on 24 (Sidon set, L, h) cases (part C). This supports the algebra; it
  is not a proof, and the theorem's own range (√M ≥ 10⁵/τ² ≥ 10¹¹) is
  out of reach of explicit sets.
- Imported lemmas: I read their statements and proofs in the paper. I
  did not rebuild Phal–Gemini's Lean, and I could not check any
  literature beyond the offline copies.

Rerun from the repository root (about 25 s):

    python3 experiments/erdos530/upper-stability/verify_independent.py

Its output is in `verify_independent.log`.

Line numbers refer to `NOTES.md`. Notation is the notes': k, L, h, q,
D, u_t, s_t, g_t, ρ, V, P, W, v_t, m, F_x, R(x), B, b, f(d), T.

## 1. Set-up (lines 34–41). Checked.

- τ√M ≥ 10⁵/τ ≥ 1, so (1−τ)√M ≤ k < (1−τ)√M + 1 ≤ √M.
- M ≥ 10¹⁰/τ⁴ gives τM ≥ 10¹⁰/τ³ ≥ 10⁴. Then L > τM/100 − 1 ≥ τM/200,
  h > 500τM − 1 ≥ 499τM, h ≥ 1000, 499τ ≤ q ≤ 500τ,
  L/h ≤ (τM/100)/(499τM), and 2h + L ≤ (1000 + 1/100)τM < M because
  1000.01/1001 < 1.
- Part B evaluates all of these with the true floors for
  τ ∈ {1/1001, 1/1500, 10⁻⁴, 10⁻⁹, 33·2^(−8020)/64} and four values of M
  each, starting at the least admissible M.

## 2. Short-window variance (lines 43–63). Checked.

- Moment formulas: these are the paper's sliding-window lemma, parts (i)
  and (ii), in the form "wk + 2Σ_{d∈D, d<w}(w−d)" that appears inside
  its proof. They hold for every w ≥ 1. Part C checks both for w = L and
  w = h.
- There are M+L−1 starts and Σu_t = Lk, so Lρ is the mean and
  V = Σu_t² − L²k²/(M+L−1) ≤ L² + Lk − L²k²/(M+L−1).
- k² ≥ (1−τ)²M ≥ (1−2τ)M and M+L−1 ≤ (1+τ/100)M give
  k²/(M+L−1) ≥ (1−2τ)(1−τ/100) ≥ 1 − (2+1/100)τ.
  k/L ≤ √M/(τM/200) = 200/(τ√M) ≤ τ/500, which uses the hypothesis
  τ²√M ≥ 10⁵ exactly. 2 + 1/100 + 1/500 = 2.012 < (71/50)² = 2.0164.
- ρ ≥ (1−τ)√M/((1+τ)M) ≥ (1−2τ)/√M and ρ ≤ k/M since L ≥ 1.
- (1) is Cauchy–Schwarz: |Σv_t(u_t − Lρ)| ≤ √(Σv_t²)·√V, divided by L.
  The weights may have any sign.

## 3. Long-window missing differences (lines 67–128). Checked.

- Σg_t² = (M−h+1) + 2(h−1)(2h−1)/(6h) = M − h/3 + 1/(3h). Needs h ≤ M.
- Contribution of a ∈ S to P: a left-ramp start with overlap [1,u]
  contains a iff u ≥ a, so the left ramp gives
  Σ_{u=a}^{h−1}(h−u)/h = (h−a)(h−a+1)/(2h) = W(a), and 0 if a ≥ h. The
  right ramp gives W(φ(a)). Part C checks P = Σ_a (W(a)+W(φ(a)))
  exactly.
- W, extended by W(1) to j ≤ 0, is non-increasing. For a ∈ [t,t+L−1]:
  a ≥ t and φ(a) ≥ M+2−L−t, so W(a)+W(φ(a)) ≤ v_t. The L starts
  a−L+1,…,a all lie in [2−L, M], so L·P ≤ Σ_t v_t u_t.
- The first summand of v is positive only for t ≤ h−1 and the second
  only for t ≥ M+3−L−h; these are disjoint because 2h+L < M.
- Σ_{t=1}^{h−1} W(t) = Σ_{n=1}^{h−1} n(n+1)/(2h) = (h²−1)/6.
  Σ_{t=1}^{h−1} W(t)² ≤ h³/20, from
  ∫_n^{n+1} z⁴ dz − n²(n+1)² = n² + n + 1/5 > 0.
  The L−1 starts t ≤ 0 each add W(1) = (h−1)/2 ≤ h/2. So
  Σv_t ≤ 2[(h²−1)/6 + (L−1)(h−1)/2] ≤ h²/3 + Lh and
  Σv_t² ≤ 2[h³/20 + (L−1)h²/4] ≤ h³/10 + Lh²/2.
- (2): P ≤ Σv_tu_t/L ≤ ρΣv_t + (71/50)√(τΣv_t²), with ρ ≤ k/M and
  v ≥ 0, then divide by hk.
- Σ(s_t − (hk/M)g_t)² ≥ 0 with Σs_tg_t = hk − P gives the displayed
  lower bound for Σs_t². The identity 2hm = hk + h(h−1) − Σs_t² is the
  paper's lemma (ii) with w = h.
- (3), written out. From the two displays,
  m/(h²/M) ≤ kM/(2h²) + (M−k²)/(2h) − M/(2h²) − k²/(6M) + k²/(6h²M)
  + kP/h².
  Insert (2) in the last term: kP/h² ≤ k²/(3M) + (k²/M)(L/h)
  + (71/50)(k/√M)√(τ/q)√(1/10 + L/(2h)). Then
  (M−k²)/(2h) ≤ 2τM/(2h) = τ/q; −k²/(6M) + k²/(3M) = k²/(6M) ≤ 1/6;
  (k²/M)(L/h) ≤ L/h; k²/(6h²M) ≤ 1/(6h²); and k/√M ≤ 1.
  This is (3), without the factor 1/(1−τ) (remark 7.1).
- Numbers: τ/q ≤ 1/499, L/h ≤ 1/49900, 1/(1−τ) ≤ 1001/1000,
  1/(6h²) ≤ 1/(6·10⁶),
  kM/(2h²) ≤ 1/(2·499²·τ²√M) ≤ 1/(200000·499²).
  Sum, with a rational upper bound for the square root:
  **0.1888139… < 0.189**. With the true floors (part B) the right side
  of (3) is between 0.18877 and 0.18879 in all 20 cases.
- Part C checks, on explicit sets, P ≤ Σv_tu_t/L, both bounds on Σv_t
  and Σv_t², (1) and (2) with the true V, the lower bound for Σs_t², the
  identity for 2hm, and the six-term bound for m/(h²/M) with √V/L in
  place of (71/50)√τ. It also checks that the six-term form equals the
  direct substitution of (2) into the two displays plus exactly the two
  dropped terms M/(2h²) and (1−k²/M)/(6h²).

## 4. Few exceptional points (lines 132–184). Checked.

- For x ≤ ⌈M/2⌉ and L ≤ j < h the window [x+j−L+1, x+j] lies in
  [x+1, x+h−1] ⊆ [M] (h < M/2), and its start lies in [2−L, M]. An
  a ∈ S in it has 1 ≤ a−x ≤ j, so the weight is ≤ 1−(a−x)/h; a lies in
  at most L windows; an a with a−x ∉ [1,h−1] lies in none. Hence
  Σ(weights·u)/L ≤ F_x.
- Weight sum ≥ (h−1)/2 − (L−1) ≥ h/2 − L; squared sum
  ≤ (h−1)(2h−1)/(6h) ≤ h/3.
- (4): (1) and ρ ≥ (1−2τ)/√M give
  F_x/(h/√M) ≥ (1−2τ)(1/2−L/h) − (71/50)√(τ/(3q)); the worst case is
  (999/1001)(1/2 − 1/49900) − (71/50)√(1/1497) = **0.4622800… > 0.4621**
  (rational upper bound for the square root). Part B: 0.46232 to 0.46332.
- T ≥ (462/1000)hb/√M: Σ_{d<h} w_d f(d) = Σ_{x∈B} F_x exactly. For
  d = u−v ∈ D the map (x,a) ↦ (a,v,u) lands in the triples counted by
  R(x) and is injective for fixed x, so
  Σ_{d∈D} w_d f(d) ≤ Σ_{x∈B} R(x) < b·h/(10000√M).
- Mixed moment: f(d)² counts pairs ((x₁,a₁),(x₂,a₂)) with common
  difference d. Those with x₁ = x₂ have a₁ = a₂ and number f(d), so on
  the missing differences they carry weight exactly T. For x₁ ≠ x₂,
  a₁−a₂ = x₁−x₂ ≠ 0 fixes (a₁,a₂), hence d: at most b(b−1) in total,
  each with weight ≤ 1. Cauchy–Schwarz with √w_d·(√w_d f(d)) gives
  T² ≤ m·Σ_{d∉D} w_d f(d)² ≤ m(T + b(b−1)).
  This is the step that replaces the paper's local upper bound
  (21/20)η√M for the diagonal. Part C checks all four relations of this
  paragraph for eight choices of B per case (the lowest-R points and
  random ones).
- t ↦ t²/(t+b²) is increasing (derivative (t²+2tb²)/(t+b²)²), so
  T₀ = a·hb/√M satisfies T₀² ≤ m(T₀+b²) < β(h²/M)(T₀+b²). Dividing by
  b·h²/M: a²b ≤ β(a·h/√M + b), so b ≤ βa/(a²−β)·h/√M, with
  a² − β = 0.024444 > 0.
- Reflection: R_{φ(S)}(φ(x)) = R_S(x), φ(S) is Sidon of size k, and φ
  maps [⌈M/2⌉+1, M] onto [1, ⌊M/2⌋]. Part C checks the R identity.
  Total: 2βa/(a²−β)·h/√M ≤ 1000βa/(a²−β)·τ√M = **3572.16…τ√M < 3600τ√M**.

## 5. Fingerprints and the number of containers (lines 188–220). Checked.

- For x ∉ S: c ∉ {a,b} (else x ∈ S), the set {a,b,c} has 2 or 3
  elements, and a+b = c+x with x ∉ {a,b} is a violation. Degree ≤ 2:
  as c, the sum x+c fixes {a,b}; as a (after a swap), b−c = x−a ≠ 0
  fixes (b,c). A maximal disjoint subfamily has at least
  (number of sets)/6 ≥ R(x)/162 members. This is the paper's container
  lemma argument unchanged. Part C checks sizes, violations, degree ≤ 2
  and the two counting bounds for 150 points x per case.
- p < 1 on the whole admissible range: p³ ≤ 3240000·log M/(499τ√M),
  log M/√M is decreasing, and at √M = 10⁵/τ² the bound is
  0.13·τ·log(10⁵/τ²) ≤ 0.0033. So the branch p = 1 never occurs.
- (1−p³)^(members) ≤ exp(−p³L_*) = M⁻², union bound 1/M, Markov 1/2,
  1/M + 1/2 < 1. S ⊆ C(U) since U ⊆ S; C(U) ⊆ S ∪ {exceptional};
  |C(U)| ≤ k + 3600τ√M ≤ (1+3600τ)√M. |U| ≤ 2pk ≤ 2p√M, so the family
  indexed by |U| ≤ ⌊2p√M⌋ contains C(U).
- Larger Sidon sets: S' ⊇ S ⊇ U, so U∪{x} is Sidon for x ∈ S'. Correct.
- **Why the exponent differs from the paper's.** It does not come from a
  new idea. The paper proves |𝒞_M| ≤ exp(2t_M log M) with
  t_M = O_δ(M^(1/3)(log M)^(1/3)), which is
  exp(4(144/5)^(1/3) δ^(−1/3) M^(1/3) (log M)^(4/3)), and only then
  applies log M ≤ 16M^(1/16), so that (log M)^(4/3) ≤ 64·M^(1/12) and
  1/3 + 1/12 = 5/12. That last step is there to make N₀ explicit and
  free of logarithms for the Lean proof. The notes stop one step
  earlier. Their bound is right, and explicit: with
  t = ⌊2p√M⌋ ≤ 2(3240000/(499τ))^(1/3) M^(1/3)(log M)^(1/3),
  Σ_{j≤t} C(M,j) ≤ (t+1)M^t ≤ M^(2t)
  ≤ exp(74.63 τ^(−1/3) M^(1/3) (log M)^(4/3)).
  The price is that the corollary holds "for all sufficiently large N"
  with no stated N₀ (remark 7.3).

## 6. Corollary (lines 224–278). Checked.

Parameters: δ = 2^(−8020), τ = 33δ/64 ≤ 1/1001, B₀δ = 3600τ.

- Lower tail: the paper's finite-probability lemma (vii) with Ω the
  container, p = δ, γ = δ/64 ∈ (0,1] gives
  P(|D| ≤ (63/64)δn) ≤ exp(−(δ/64)²n/4), and n ≥ (1−τ)√M.
- n ≤ (1+δ/4)√M: survivors ≤ (1−63δ/64)(1+δ/4)√M
  < (1−47δ/64)√M < (1−33δ/64)√M. Exact check at δ = 2^(−8020).
- n > (1+δ/4)√M: the violation hypergraph has rank ≤ 4; a transversal's
  complement is Sidon, so by the paper's window lemma (iii) (M ≥ 16) it
  has at most ⌊√M + 2M^(1/4)⌋ points, and t = n − ⌊√M + 2M^(1/4)⌋ is a
  lower bound for every transversal. For large M,
  (1/4 − 1/256)δ√M ≤ t ≤ n − √M ≤ B₀δ√M.
- If S survives with |S| ≥ (1−τ)√M and |D| > (63/64)δn, then
  T = (C∖D)∖S has |T| ≤ s and T ∪ D is a transversal. Then
  t − s ≥ (63/64)δn − τ√M − 2M^(1/4)
  ≥ (63/64 − 33/64 − 1/256)δ√M = (119/256)δ√M, and
  4000·119/256 = 1859.375 > B₀ = 1856.25, so t − s ≥ t/4000.
- Transcript lemma hypotheses (paper's dimension-free lemma): r = 4 ≥ 1;
  t ≥ 1 an integer; 0 ≤ s < t; every hitting set has size ≥ t; deletion
  probability δ; and for the compact form 0 < δ < ε = 1/4000 < 1 with
  t − s ≥ εt. All hold. The bound is [4(4000eδ)^(1/4000)]^t.
  Base: [·]^4000 = 2^8000·4000e·δ < 2^8000·12000·2^(−8020) = 12000/2^20
  ≤ 2^(−6) (exact check; uses e < 3).
- Union bound: 2^(−6t/4000) with t ≥ (63/256)δ√M, plus the tail term,
  against exp(O(M^(1/3)(log M)^(4/3))) containers.
- M = ⌊N/(1−δ−δ²)⌋ ≤ 2N. Mean (1−δ)M > N + δ²N/(1−δ−δ²) − 1, variance
  Mδ(1−δ) ≤ M, Chebyshev.
- Trimming: c = 1 − δ/128 = 1 − 2^(−8027).
  c²(1−δ−δ²) − (1 − 65δ/64 − δ²)
  = δ²/64 + δ²/2¹⁴ + δ³(1/64 − 1/2¹⁴) − δ⁴/2¹⁴ ≥ 0, and
  (1 − 65δ/64 − δ²) − (1 − 33δ/64)² = δ/64 − (5185/4096)δ² > 0 for
  δ < 64/5185. Both also checked exactly at δ = 2^(−8020). So
  c√N > (1−τ)√M and every Sidon subset of the trimmed set has fewer
  than (1−τ)√M < (1 − 2^(−8027))√N elements.

Hypotheses of the imported statements, compared with the paper:

| used in the notes | paper statement | hypotheses there | met |
|---|---|---|---|
| moment formulas, w = L and w = h | sliding-window lemma (i), (ii) | M ≥ 1, w ≥ 1, S ⊆ [1,M] Sidon | yes |
| k < √M + 2M^(1/4) | sliding-window lemma (iii) | M ≥ 16 | yes |
| lower tail for the number of deleted points | finite-probability lemma (vii), with (iii), (iv) | Ω finite, p ∈ [0,1], γ ∈ (0,1] | yes, γ = δ/64 |
| Markov, union bound, disjoint avoidance | finite-probability lemma (ii), (v), (vi) | p ∈ [0,1] | yes |
| transcript bound | hitting-set transcript lemma, compact form | r, t ≥ 1; 0 ≤ s < t; rank ≤ r; hitting sets ≥ t; 0 < δ < ε < 1; t − s ≥ εt | yes |
| Sidon definition | paper's definition (repeated summands allowed) | same | yes |

I also read the Lean statements of four of these in the offline copy's
`Erdos530.lean`: `finProb_lower_tail` (l. 681), `hitting_set_drop_prob`
(l. 890), `sum_winCount_sq` (l. 1060) and `sidon_card_lt_erdos_turan`
(l. 1203). Their hypotheses are the paper's (the transcript lemma takes
natural numbers τ, s with ε·τ ≤ τ − s, 0 < δ < ε < 1, 1 ≤ r). All four
are `private` there, so a Lean version of the corollary could not import
them and would have to prove them again.

## 7. Remarks (none is a gap)

1. Line 116: the factor 1/(1−τ) is not needed, because the term comes
   with k/√M ≤ 1 (section 3). Keeping it only weakens the bound; the sum
   without it is 0.18879.
2. Line 49: the bound "≤ wk + w²" can be wk + w(w−1); not used further.
3. The corollary is asymptotic. My estimate (floating point, not a
   proof) for where its union bound starts to work, from
   74.63τ^(−1/3)M^(1/3)(log M)^(4/3) < (δ/64)²(1−τ)√M/4, is
   M ≳ 2^112540. The other two size conditions (√M ≥ 10⁵/τ² and
   2M^(1/4) ≤ (δ/256)√M) need only M ≥ 2^32118. The paper's N₀ is
   2^29400300.
4. Tight spots, in case the constants are changed later: (3) has margin
   1.9·10⁻⁴, (4) has margin 1.8·10⁻⁴, a² − β = 0.0244, 3572.2 against
   3600, and 1859.375 against B₀ = 1856.25. The choice δ = 2^(−8020) is
   forced by the transcript base: it needs δ < 2^(−8000)/(4000e), about
   2^(−8013.4).
5. Part D of the script is only a sanity probe: for Ruzsa sets with
   p = 211 and p = 499 and h between M/20 and M/3, m/(h²/M) is between
   0.15 and 0.24, consistent with the boundary constant 1/6 plus
   lower-order terms. It asserts nothing.
6. Part C runs at toy sizes (M ≤ 2162), where the bounds are valid but
   far from sharp; it confirms the direction and algebra of each step,
   not the constants 189/1000 and 4621/10000.
