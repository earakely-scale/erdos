# Independent verification of NOTES.md (deletion constant, ℓ(N) < (199/200)√N)

Verifier: cc-slate-heron (not the author cx-brisk-tern, not the reviewer cc-amber-ibis of
t-ec85374adf). Task: t-8eb59e0c1d. I checked `NOTES.md` at head 3456f7b, in order, against
`../upper-canonical-deletion/NOTES.md` (refinement, interval lemma, witness lemma),
`../upper-large-deficit/NOTES.md` (uniform window certificate, R = 100, s = 48) and
`../upper-smaller-k/NOTES.md` (covers K = 37.5 at 1/100 and K = 35.9 at 1/135), with their
`VERIFY.md` files.

**Verdict.** I found no gap. Every step below is "checked", with its derivation or its
computation. The three rows of Theorem 1 follow from the note's argument and the accepted
inputs:

| σ | cover | range | bound | best 1/n these parameters allow |
|---|---|---|---|---|
| 1/135 | K = 35.9 | N ≥ 2^362 | ℓ(N) < (421/422)√N | 1/422 |
| 1/135 | K = 35.9 | N ≥ 2^512 | ℓ(N) < (269/270)√N | 1/270 |
| 1/100 | K = 37.5 (or K = 96) | N ≥ 2^512 | ℓ(N) < (199/200)√N | 1/200 |

Four remarks at the end; none is a gap.

How each claim stands:
- **Proved on paper, re-derived here by hand:** Proposition 2, Lemma 3, Lemma 4, §3, all of
  Theorem 5 (refinement at L = ⌈m^{5/32}⌉, (8)–(11), the transfer of the window certificate
  to a seed with repeated differences, (12), the sampling contradiction), §5, Corollary 6.
- **Computed exactly, by scripts that do not import `check.py`:** the 3,201 uniform window
  cases at allowance 1/100 (`verify_window.py`); every numerical comparison of §§1, 3, 4, 5
  and the three final constants (`verify_constants.py`).
- **Exact sanity tests on small cases (not proofs):** the witness-sum inequality on all
  33,867 labelled graphs with at most 6 vertices; (8), the energy identity and the
  decompositions behind (10) and (11) on random sets whose seed is *not* Sidon; the window
  identity with multiplicities.
- **Not Lean-checked.** Nothing here is formalized. The Lean theorem in the repository is
  still `visible_gap` with 1199/1200 at N ≥ 2^512.
- **Literature:** only the three offline references were available. Priority and the
  broader literature were not checked.

## Reproduce

From the repository root (Python 3.10+, standard library only):

    python3 -B experiments/erdos530/upper-deletion-constant/verify_window.py      # ~5 s
    python3 -B experiments/erdos530/upper-deletion-constant/verify_constants.py   # ~40 s
    python3 -B experiments/erdos530/upper-deletion-constant/check.py              # author's, ~10 s

Logs: `verify_window.log`, `verify_constants.log`. Output of `verify_window.py`:

    uniform row R=100, s=48, allowance r=1/10000: all 3201 cases pass; ... least squared margin 66.255427 (floor 66255/1000) at cell 0
    uniform row R=100, s=48, allowance r=1/100: all 3201 cases pass; ... least squared margin 51.036434 (floor 51036/1000) at cell 0, where A0=39.039034, V_hi=736.136812
    negative control: allowance r=1/10 fails as it should, at cell 0 (squared margin -83.850)

The first line reproduces the accepted K = 96 certificate (its note states 66.253); the
second is the one used in (12) (the note states ≥ 51.034). My numbers are slightly larger
because I keep the mesh values as exact rationals instead of floors at 2^20. The author's
`check.py` also ran here with exit 0.

## Theorem 1 and the opening (lines 3–26)

Checked. An integer witness is a real set with the same pair-sum equalities, so the bounds
apply to ℓ(N). A ⊆ [M] ⊆ [1,2N] because M = ⌊N/q⌋ ≤ 2N when q ≥ 1/2. The table agrees with
§3 (row 1) and §5 (rows 2, 3). 1/200 > 2/428.

## §1. Proposition 2 (lines 28–95)

**(1), line 46.** g = δ − (1+Kδ)σ gives 1 − σ = (1+(K−1)δ+g)/(1+Kδ). Checked.

**Line 50.** Kδ = 2/5, σ = 12δ/17: g = δ(1 − (7/5)(12/17)) = δ/85; saving δ/5 = 2/(25K).
Checked (script).

**Proposition 2.** The subtracted ratio increases in g and η. At g = η = 0, with
ρ(δ) = (1+(K−1)δ)/((1+Kδ)√(1−δ)),

    (log ρ)' = (K−1)/(1+(K−1)δ) − K/(1+Kδ) + 1/(2(1−δ))
             = 1/(2(1−δ)) − 1/((1+(K−1)δ)(1+Kδ)),

since (K−1)(1+Kδ) − K(1+(K−1)δ) = −1. Its sign is that of
(1+(K−1)δ)(1+Kδ) − 2(1−δ) = K(K−1)δ² + (2K+1)δ − 1, which is −1 at 0, equals
K(K−1)/4 + K − 1/2 > 0 at 1/2 and is increasing for K ≥ 1. The discriminant is
(2K+1)² + 4K(K−1) = 8K²+1, and rationalizing gives the root d_K = 2/(2K+1+√(8K²+1))
(also at K = 1, where it is 1/3). ρ decreases then increases, so d_K is the minimizer and
s_K the supremum. Kσ = Kd_K/(1+Kd_K) < 1. Checked.

**Limit.** x = Kd_K → 2/(2+2√2) = √2 − 1. With δ = x/K,
s = 1 − (1 − δ/(1+x))(1 + δ/2 + O(δ²)), so K s_K = x/(1+x) − x/2 + O(1/K) → 
(√2−1)/√2 − (√2−1)/2 = 3/2 − √2. The reformulation x(a − 1/2), a ≤ 1/(1+x), is the same
expression (g ≥ 0 reads a(1+x) ≤ 1), and x/(1+x) − x/2 is maximal at (1+x)² = 2. Checked;
the script shows K s_K = 0.0857828, 0.0857864, 0.08578644 at K = 10³, 10⁵, 10⁷.

**η = δ².** The stationarity condition (1+2δ)/(2(1−δ−δ²)) = 1/((1+(K−1)δ)(1+Kδ)) is the
displayed cubic; its left side increases from 1 and its right side decreases from 2, so the
positive root is unique. Checked.

**Lines 86–94.** 0.00238672 < s_{35.9} < 0.00238673 (exact brackets with integer square
roots). For a fixed width 1+b the old gap g = δ(1−b) − σ ≥ 0 forces δ ≥ σ/(1−b), and
d/dσ log[(1−σ)/√(1−σ/(1−b))] < 0 exactly when σ < 1 − 2b; here 1 − 2b = 0.468. The ceiling
at σ = 1/135 lies in (0.00236114, 0.00236115), below 1/422 = 0.0023697. Checked.

Proposition 2 is a statement about the formula (1). It does not enter the proof of
Theorem 1.

## §2. Lemma 3 and Lemma 4 (lines 97–165)

**Lemma 3.** From W with |W| ≤ 2τ(H) and τ(H[W]) = τ(H): for v ∉ W,
τ(H) ≥ τ(H−v) ≥ τ(H[W]) = τ(H); for v ∈ W the drop is at most 1. So
Σ_v (τ(H) − τ(H−v)) ≤ |W| ≤ 2τ(H). T is multilinear in the vertex probabilities, and
q ∂T/∂q_v = E[1_{v∈G_q}(τ(G_q) − τ(G_q − v))] by independence of v's bit from the rest.
Summing, qT' ≤ 2T, so (T/q²)' ≤ 0 and T(q) ≥ q²T(1). Then
E α(G_q) = qn − T(q) ≤ q²α + q(1−q)n. On a matching each edge needs a cover vertex exactly
when both ends survive, so T = q²·(number of edges). Checked. The witness lemma is the
Graph lemma of `../upper-canonical-deletion/NOTES.md` §3, verified there. The script checks
the witness-sum inequality on every labelled graph with at most 6 vertices and
E τ(G_q) ≥ q²τ(G) exactly at four rational q, with equality on matchings.

**Lines 128–139.** (1−2δ)α + δn − (q²α + qδn) = δ²(n − α). The matching with n − α edges and
2α − n isolates has n vertices and independence number α. The new normalized mean at width
1+Kσ is q² + qδ(1+Kσ) = 1 − δ + qδKσ, so the gap to 1 − σ is δ − (1+Kqδ)σ. A positive
saving needs (1−σ)² < 1 − δ, that is δ < 2σ − σ² ≤ 2/K when Kσ ≤ 1, and then
δ²Kσ ≤ 4/K². Checked.

**Lemma 4, tail.** The Doob increment is h(B − q) with 0 ≤ h ≤ 1 (coupling: adding a
vertex changes α by 0 or 1), so it has mean zero, absolute value at most 1 and conditional
variance h²qδ ≤ δ. For |u| ≤ 1, e^u = 1 + u + u²Σ_{k≥2}u^{k−2}/k! ≤ 1 + u + (e−2)u².
Hence for 0 ≤ t ≤ 1 each factor is at most 1 + t²δ ≤ e^{t²δ}; only the at most am bits of
the vertex set matter, so E e^{t(X−EX)} ≤ e^{t²δam}, and Markov with t = z/(2aδ) ≤ 1 gives
exp(−z²m/(4aδ)). Checked.

**Lemma 4, size.** P(j)/P(j−1) = (M−j+1)q/(j(1−q)) ≥ 1 iff j ≤ (M+1)q. From
M ≤ N/q < M+1: N < (M+1)q ≤ N + q < N + 1, so the probabilities increase up to N and
decrease after it. N ≤ M since q < 1. Checked; the script confirms it exactly in 400 random
cases.

## §3. The 35.9 row at N ≥ 2^362 (lines 167–216)

**Inputs within their proved range.** Theorem 1 of `../upper-smaller-k/NOTES.md` is used at
exactly τ = σ = 1/135 with K = 35.9, and needs m ≥ 10^14·135² ≈ 1.8·10^18 < 2^181. Its
family has at most M^{⌊2pm⌋+1} members with p³ = 3240000 log M/(σm), so
log(count)/m ≤ 2p log M + (log M)/m, which is (4) after log M = 2 log m. The graph
refinement and interval lemma need m ≥ 81 and |C| ≤ 2m; here |C| ≤ (1+b)m with b = 0.2659.
Checked.

**Mean.** For a Sidon I ⊆ C∖D, some pair has I ⊆ F ∪ U with I ∩ U independent in
G[U∖D] = G_q, so |I| ≤ Y. By (2), with α ≤ (1+52m^{-1/8})m, |U| ≤ (1+b)m, |F| ≤ 64m^{3/4}:
E Y/m ≤ q² + qδ(1+b) + e_m = 1 − δ + qδb + e_m. Checked.

**(5).** If e_m + z < δ(1−qb) − σ then E Y + zm < (1−σ)m, so by (3) with a = 1+b each pair
fails with probability at most exp(−z²m/(4aδ)), and the union over at most
exp(mB_m + P_m) pairs is below 1/(M+1) under the second comparison. Checked.

**Rational bounds at m₀ = 2^181.** d/d(log m) of −u log m + v log log m is −u + v/log m,
negative for log m > v/u; the exponents used need log m > 4, and log m₀ ≥ 181/2 (this is
where log 2 ≥ 1/2 is used).
- 2^{-181/8} = 2^{-22}·2^{-5/8} < 2^{-22}·(2/3) since (3/2)^8 = 6561/256 < 32. So
  52m^{-1/8} ≤ 104/(3·2^22). 64m^{-1/4} ≤ 64/2^45.
- 3240000·135 < 2^33; 2 log m₀ < 362·0.7 = 253.4 < 256 and 256^{4/3} = 2^{32/3} < 2^11;
  m₀^{-1/3} ≤ 2^{-60}. First term of B_m ≤ 2·2^11·2^11·2^{-60} = 2^{-37}; second ≤ 256/m₀.
- P_m/m = 96m^{-1/4} log m ≤ 96·(16/19)·2^{-45}·181·(7/10), since (19/16)^4 < 2.
- log(M+1) ≤ 3 log m.
- e^{7/10} > 1 + 0.7 + 0.245 + 0.0571 > 2.

Exact results: e_m + z ≤ 1.2465·10^{-5} < 1.3164·10^{-5} = δ(1−qb) − σ; union
2.984·10^{-10} < 3.459·10^{-10} = z²/(4aδ); z < 2aδ. Checked (script).

**Conclusion.** P(bad) < 1/(M+1) ≤ P(exactly N survivors), so some outcome has N survivors
and no Sidon subset of size ⌈(1−σ)m⌉ (such a subset would lie in a container and have a
pair with Y < (1−σ)m). (134/135)² < q(421/422)² and qM ≤ N give (1−σ)m < (421/422)√N.
Checked. With these parameters 1/422 is the best unit fraction (1/421 fails).

## §4. Theorem 5 (lines 218–477)

### Refinement with L = ⌈m^{5/32}⌉ (lines 238–274)

I re-read the proof of the graph refinement lemma for a general integer L ≥ 3.
- Degree < 2L: degrees are < L when rules 2–5 fire; a rule-3 batch adds < L edges at a
  vertex (rule 2 is not eligible at the pair), a rule-4 batch at most 3, the others one.
- Edge insertions ≤ 2n₀L: charge an edge to its first removed endpoint or to the final
  graph. Stored triples: vertex degree ≤ 2L², pair degree ≤ 2L; insertions
  ≤ 2n₀L² + 2L·2n₀L = 6n₀L².
- Yes counts ≤ (1, 1, 2, 2, 6)·n₀/L: L vertices removed per yes in rules 1–2; L², L², L³ new
  constraints per yes in rules 3–5 (new because stored triples contain no graph edge and
  active quadruples contain neither an edge nor a stored triple). Total 12n₀/L ≤ 24m/L = H,
  and |F| ≤ 2H = 48m/L ≤ 64m^{27/32}.
- Queries: each one removes a vertex (rules 1, 3, 5, and the yes of 2, 4) or inserts one new
  edge (the no of 2, 4), so there are at most n₀ + 2n₀L ≤ 6mL = J.
- Σ_{j≤H} C(⌊J⌋,j) ≤ Σ_j C(⌊J⌋,j) p^{j−H} = p^{-H}(1+p)^{⌊J⌋} ≤ exp(H log(J/H) + H) for
  p = H/J = 4/L² < 1. With m^{5/32} ≤ L ≤ 2m^{5/32}: H ≤ 24m^{27/32} and
  log(J/H) = log(L²/4) ≤ (5/16) log m. This is (6). Checked.
- Edge-free quadruples on U at termination: each is active or contains a stored triple (a
  triple is dropped only when one of its vertices leaves U or an edge appears inside it).
  Active < n₀L³/4, triples ≤ 2n₀L²/3 with 3 completions each; n₀(L³/4 + 2L²) ≤ n₀L³ for
  L ≥ 3, and n₀L³ ≤ 2m·8m^{15/32} = 16m^{47/32}. Since 47/32 < 7/4 the interval lemma
  applies unchanged. Checked.

k = ⌈(1−λ)m⌉ ≤ m needs λm ≥ 1, which holds.

### (8) and (9) (lines 276–305)

**(8).** Two representations of d either share a point (a 3-term progression) or use four
points, which form a quadruple; a quadruple w<x<y<z, w+z = x+y, gives exactly the two
comparisons x−w = z−y and y−w = z−x. Progressions with midpoint c: j of them give C(j,2)
quadruples of sum 2c, and j ≤ 1 + C(j,2). So ΣC(r_A(d),2) ≤ (|A| + e) + 2e. Checked; exact
on 3,000 random sets.

**(9).** Edge-containing quadruples ≤ (|U|D/2)·3|U| ≤ 24m^{69/32}; e(U) ≤ 40m^{69/32}.
Σr_U² = Σr_U + 2ΣC(r_U,2) ≤ 2m² + 2(2m + 120m^{69/32}) ≤ 246m^{69/32}. The energy identity
Σ_y r⁺(y)² = |U|² + 2Σ_{d>0} r_U(d)² (difference 0, then ±d) gives 496. Checked; identity
exact on random sets.

### (10) (lines 307–338)

- a = b: (x, c) is an ordered pair of U with sum 2a; Σ_a r_U⁺(2a) ≤ √(2m·496m^{69/32})
  = √992·m^{101/64} < 32m^{101/64}.
- a ≠ b: c = a would give x = b ∈ S, so {x,a,b,c} is a quadruple on U. Edge-free ones give
  at most 24·16m^{47/32} assignments. Otherwise, S being independent, an edge joins x to
  a, b or c.
- P ≤ 8m^{37/32}, A_d ≤ 2m, B_j ≤ m, so ΣA_d² ≤ 16m^{69/32}, ΣB_j² ≤ 8m^{69/32}.
- Edge to a (or b): (b, c) has the prescribed nonzero difference x − a, at most r_S(|x−a|)
  choices. 2ΣA_d r_S(d) ≤ 2P + 2√(16·100)·m^{29/16} = 2P + 80m^{29/16}, using
  Σ(r_S−1)₊² ≤ 2ΣC(r_S,2) ≤ 100m^{47/32} and (69+47)/64 = 29/16.
- Edge to c: (a, b) has sum x + c; r_S⁺(j) ≤ 2h_j + 1 ≤ 3 + 2(h_j−1)₊, ΣC(h_j,2) = e(S),
  Σ(h_j−1)₊² ≤ 32m^{47/32}; cost ≤ 3P + 2√(8·32)·m^{29/16} = 3P + 32m^{29/16}.
- All exponents are at most 29/16 and 32 + 384 + 40 + 80 + 32 = 568. Checked.

The script tests the exact inequality behind this,
Σ_{x∈U∖S} R_S(x) ≤ Σ_a r_U⁺(2a) + 24·#(edge-free quadruples) + 2Σ_{edges} r_S(|x−y|) + Σ_{edges} r_S⁺(x+y),
on 1,500 random graphs with S independent.

### (11) (lines 340–382)

Split the displacements d = a − x of the points x ∈ B.
- r_S(|d|) > 0: with u − v = d, (a, v, u) is a triple at x and distinct d have distinct
  first entries, so these scores cost at most g_*Σ_{x∈B}R_S(x) ≤ 20·568m^{29/16}.
- r_S(|d|) = 0: g(w)f ≤ f(f−1) + w. The weights sum to
  Σ_{r_S(d)=0}W = Q₀ + ΣW·(r_S(d)−1)₊ ≤ Q₀ + C₀·50m^{47/32}.
- Collisions: for ordered x ≠ x' the common displacements are the ordered pairs of S with
  difference x − x', so there are r_S(|x−x'|) of them; the excess over b(b−1) is at most
  2Σ_d r_U(d)(r_S(d)−1)₊ ≤ 2√(246·100)·m^{29/16} < 314m^{29/16}.
- 11360 + 6000 + 320 = 17680 < 18000. Checked.

The script tests the exact form
Σ_{x∈B}F_x ≤ g_*Σ_{x∈B}R_S(x) + b(b−1) + 2Σ r_B(d)(r_S(d)−1)₊ + Q₀ + ΣW(d)(r_S(d)−1)₊
on 1,500 random pairs (S not Sidon, random two-sided tents).

### Transfer of the window certificate (lines 384–464)

The uniform proof in `../upper-large-deficit/NOTES.md` uses difference uniqueness of the
seed in three places. I checked that each is replaced correctly.

1. *Collisions in its (1).* Replaced by (11), above.
2. *Window identity, its (2).* With multiplicities,
   ∫u_h² = k/(Mh) + (2/(Mh))Σ r_S(d)(1−d/(Mh))₊ (overlap length (h − d/M)₊ per ordered pair).
   Subtracting from the full grid sum, which is at most Mh/2, gives
   M^{-1}Σ(1−r_S(d))(1−d/(Mh))₊ ≤ k/(2M) + (h/2)(1−∫u_h²). Q₀ is a combination of such sums
   with weights d_i ≥ 0, so each tent is bounded separately whatever the sign of 1 − r_S(d).
   The passage from (2) to (3) uses only ∫(u_h − κb)² ≥ 0 and identities valid for any
   measure. Checked; identity and inequality exact on 400 random non-Sidon sets.
3. *Smoothed density.* Σr_S(d)(1−d/(Mh))₊ ≤ Mh/2 + Σ(r_S−1)₊ ≤ Mh/2 + 50m^{47/32} gives
   ∫u_h² ≤ 1 + (m^{-1} + 100m^{-17/32})/h, and ‖f‖² = (1+h)∫u_h². At h = 10^{-10}λ the
   bracket is at most 10^{-4}λ because 2^{-256} + 100·2^{-136} ≤ 10^{-14}λ₀² (exact);
   (1+10^{-10}λ)(1+10^{-4}λ) < 1 + 10^{-3}λ. So ‖f−κ‖² = ‖f‖² − κ² ≤ (2−λ+10^{-3})λ, the
   same constant as in the uniform proof. Checked.

The rest is unchanged: the diagonal term κC₀/(2msλ²) ≤ C₀/(2s·10^14) since mλ₀² ≥ 10^14;
the mass within h of a point is at most 2h + √(2h)‖f−κ‖ ≤ (2·10^{-10} + 3·10^{-5})λ; the
variation mass is V_* = 4g_* + 2p(0)/s; Cauchy–Schwarz gives −√((2−λ+10^{-3})V). The
certificate hypotheses hold: n = 1/λ ≥ 100, κ ∈ [1−λ, 1] ⊆ [0.99, 1], λH ≤ 1/2. Checked.

**The 3,201 cases, recomputed.** `verify_window.py` types in only the row data (lengths
50, 20, 9.25, 5.4, 2.25; weights 4.8, 10.6, 21.5, 24.5, 45; reverse weight 0.062; ramps
0.965, 0.94, 0.915, 0.905, 0.89; mesh 1/64; s = 48), which I compared with
`../upper-large-deficit/check.py`. For t = y_x/λ in the cell [iΔ,(i+1)Δ], every n ≥ 100 and
every κ ∈ [0.99, 1] it uses:
- I ≥ ∫₀^H g₊ + ∫₀^{min(H,iΔ)} g₋ (the forward kernel is complete because n − t ≥ n/2 ≥ H),
  by right-endpoint sums of the nonincreasing g_±;
- I₂ ≤ left-endpoint sums up to min(H,(i+1)Δ);
- P₂ = 2∫₀^H p² exactly, because p(u)p(n−u) = 0 when n ≥ 2H = 100 (the author bounds this
  term instead; both are valid);
- J ≥ Σ_j Δ g₊((j+1)Δ) p((i+j+2)Δ) + Σ_{j<i} Δ g₋((j+1)Δ) p((i+1−j)Δ), dropping p(n−u) ≥ 0,
  and J ≥ 0 for t ≥ H;
- V ≤ I₂ + P₂/s² − 2(0.99)J/s (the subtracted square in (6) is dropped);
- A − E₀ − s − r g_* ≥ A₀ = 0.99·I_lo − (C₁+C₂)/s − s − r g_* − E₀, using
  (1−κ²)/(2λ) ≤ 1 − λ/2 ≤ 1.

It asserts A₀ > 0 and A₀² > (2 + 10^{-3})V_hi in all 3,200 cells and the case t ≥ H. Row
constants: g_* = 491/25 = 19.64 ∈ (19, 20], C₀ = 112.9968 ≤ 120. Result: least squared
margin 51.036 at cell 0. This proves (12). Checked.

### The contradiction (lines 466–477)

E b = b₀, E b(b−1) = e(e−1)(b₀/e)² ≤ b₀². By (12) the expected left side of (11) exceeds
Q₀ + b₀(s + r g_*)λm = Q₀ + b₀² + s r g_*λ²m², and (11) bounds it by
b₀² + Q₀ + 18000m^{29/16}. Since 18000·2^{-48} = 6.4·10^{-11} < 48·(1/100)·19·λ₀² =
1.46·10^{-10}, this is a contradiction (Q₀ cancels, whatever its sign). The hypotheses used
for (7) — degree bound, few edge-free quadruples, S independent, U ⊆ [M] — are invariant
under a ↦ M+1−a, so the right half is the same. |U| < k + 2sλm ≤ (1+96λ)m. Checked.

## §5. Rows 2 and 3 (lines 479–542)

**Inputs within their proved range.** Row 2 uses the K = 35.9 cover at τ = 1/135 and row 3
the K = 37.5 cover at τ = 1/100, each at exactly its certified deficit, with
m ≥ 2^256 ≥ 10^14σ^{-2}. The K = 96 cover of `../upper-large-deficit/NOTES.md` is certified
for every τ ≤ 1/100 with the same count q³ = 324 log M/(10^{-4}τm), so it also serves at
1/100. Theorem 5 needs |C| ≤ 2m: 1+b = 1.266, 1.375, 1.96. It is used with
λ ∈ [λ₀, σ] ⊆ [4·10^{-6}, 1/100]. Checked.

**Mean, case α < (1−σ)m.** (1−2δ)(1−σ) + δ(1+b) = 1 − σ − δ(1−2σ−b). Checked.

**Mean, case α ≥ (1−σ)m.** λ = max(λ₀, 1 − α/m) satisfies α ≥ (1−λ)m and λ ≤ σ, and
α/m ≤ 1 − λ + λ₀ + 52m^{-1/8} in both subcases (equality without the error terms if
λ = 1 − α/m; the interval lemma if λ = λ₀). Then
(1−2δ)(1−λ+λ₀+52m^{-1/8}) + δ(1+96λ) ≤ 1 − δ − (1−98δ)λ + λ₀ + 52m^{-1/8}. Checked.

**Comparisons (exact).** 52·2^{-32} + 64·2^{-40} < 10^{-7}; λ₀ + 10^{-7} + z < δ − σ
(1.31·10^{-5} < 1.35·10^{-5} and 1.51·10^{-5} < 2·10^{-5}); δ(1−2σ−b) > z + f_m; 98δ < 1;
z < 4δ. Checked.

**Union at m₀ = 2^256.** 2 log m₀ < 358.4 < 360; 3240000/σ < 2^33; 360^{4/3} < 2^12;
m₀^{-1/3} ≤ 2^{-85}; so the first term of B_m is at most 2^{-61}. m₀^{-5/32} = 2^{-40} and
1 + (5/16) log m₀ < 57 (remark 1). log(M+1)/m ≤ 540/m₀. Total 1.2442·10^{-9}, below
z²/(8δ) = 1.3644·10^{-9} (σ = 1/135) and 1.5095·10^{-9} (σ = 1/100). Checked.

**Final comparisons.** (134/135)² < (1 − 1/135 − 0.0000135)(269/270)² and
(99/100)² < (1 − 1/100 − 0.00002)(199/200)² hold exactly; 1/269 and 1/199 fail. The K = 96
variant: 1 − 2σ − b = 0.02 and δ·0.02 > z + f_m. Checked.

**Corollary 6.** The m-dependent requirements of Theorem 5 are the three listed (plus
L ≥ 3 and λ₀m ≥ 1, implied). For σ < δ < 1/98 and λ₀ < (δ−σ)/4 the two means are below
1 − σ by a fixed amount (case 1 needs 1 − 2σ − b > 0; case 2 needs 98δ < 1 to drop the λ
term), and B_m and the normalized count in (6) tend to 0. So ℓ(N) < (1−σ)√(N/(1−δ)) for
large N, and δ ↓ σ gives √(1−σ). Both σ = 1/100 and 1/135 are below 1/98. Checked.

## Remarks (none is a gap)

1. **Line 520–526.** The factor 57 = 1 + (5/16)·179.2 uses log m₀ ≤ 256·(7/10), that is
   log 2 < 7/10 directly. The bound displayed just before it, 2 log m₀ < 360, would only
   give 57.25. The author's `check.py` does use 7/10. The inequality holds either way
   (24·57.25/2^40 = 1.2497·10^{-9} is also below both right sides).
2. **Line 319.** P ≤ |U|D counts each edge twice; the true bound is |U|D/2. Harmless.
3. **Task text vs. table.** The task names K = 96 for the 1% row; the table uses K = 37.5.
   I checked both. The result 199/200 does not depend on which is used, because Theorem 5
   replaces the cover's width inside the range α ≥ (1−σ)m and the cover width only has to
   satisfy 1 − 2σ − b > 0 and 1 + b < 2.
4. **Margins.** The tightest comparisons are the union bounds of §5 (ratio 0.91 and 0.82)
   and λ₀ + 10^{-7} + z < δ − σ (ratio 0.97 at σ = 1/135). All are exact rational
   comparisons, so tightness is not a risk, but the thresholds 2^512 leave little room at
   these z.
