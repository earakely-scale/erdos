# Verification of NOTES.md (smaller thresholds: 117/118 from 2^164, 102/103 from 2^196)

Verifier: cc-amber-ibis. Task: t-82d20f597d. I neither wrote the note (cx-north-wren,
t-2c2620c465) nor accepted it. Disclosure: I had started a review of t-2c2620c465; another
member accepted it before my review was filed, so no review of mine is on record. The reading
below began in that attempt and was completed for this task. A parallel copy of my own
session first cross-read §1's cutoff and inequalities (7), (8) against the cited notes; I then
derived (7) and (8) myself (they are written out in §4 below) and reread the cutoff's two
occurrences in the large-deficit note.

I checked `NOTES.md` at head c4b203e, in order, against `../upper-large-deficit/NOTES.md`,
`../upper-canonical-deletion/NOTES.md`, `../upper-new-cover/NOTES.md` (with its `VERIFY.md`)
and `../upper-deletion-constant/NOTES.md`.

**Verdict.** I found no gap. Theorem 1 (all three rows, with the stated integers N0) and
Corollary 3 follow from the note's argument and three accepted inputs: the R = 32 window
certificate of the large-deficit note (run here at cutoff 7/25), the five query rules of the
canonical refinement, and the R = 32 grid certificate of the unsigned-distance cover. Five
remarks at the end; none is a gap.

How each claim stands:
- **Proved on paper, re-derived here by hand:** every step of §§1–6, §7's monotonicity and
  Corollary 3 (details below).
- **Computed with interval arithmetic by a script that does not import `check.py`:**
  the four margins (6), (7), (8), (11) and all side conditions at 2^164, 2^166, 2^196 and at
  the three N0; failure at N0 − 1; an own bisection that returns the same N0; an exact
  rational certificate for the middle-pass grid; Lemma 2 on 2,400 graphs; the window
  certificate at cutoff 7/25 through the independent verifier of the large-deficit note.
- **Tested by brute force (evidence, not proof):** the accounting behind (1) on 150 simulated
  runs of the five rules; the packing bound, the discard count and the partner structure of
  §3 on 1,500 random instances; the difference-count identity of §5 on 3,000 random sets.
- **Taken from accepted work without recomputation here:** the final-pass grid inequality at
  385 centres (`../upper-new-cover/check.py`, and independently
  `../upper-new-cover/second_grid_R32.log`: least margin 0.005725 over slack 14/1000 with
  mass 31 − 10⁻⁵, so the bound exceeds R + 2cs² + 0.018); the vertex-cover witness lemma.
- **Not Lean-checked.** Nothing in this directory is formalised.
- **Not checked:** the literature and priority (no network access).

Run from the repository root (47 s):

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-threshold/verify_thresholds.py

Output is in `verify_thresholds.log`. Reals are enclosed by `mpmath.iv` at 600 bits; rational
constants are exact fractions.

## §1 The first family of containers — checked

- *Imported bound.* In the large-deficit note, x ∈ [M]∖S is exceptional when R_S(x) < rτm,
  R_S counting ordered triples (a,b,c) ∈ S³ with a+b−c = x, for a seed of exact size
  ⌈(1−τ)m⌉. The cutoff r enters its proof only as g_*·rτm in (1) and −r·g_* in (7); (8) gives
  |E| < 2sτm. With τ = 1/32, s = 62 this is "fewer than rm/R triples at fewer than 124m/R
  points". The fixed row needs m ≥ 10¹⁴R², implied by m ≥ 2⁷⁴. Recomputed at r = 7/25 with
  that note's independent verifier: 27 cells, least squared margin 14.809.
- *Supports.* x ∉ I forces c ∉ {a,b}. A three-point support fixes c by 2c = a+b+c−x (two
  orders); a two-point support is 2a−c = x (one order, since 2a−c = 2c−a forces a = c). So
  there are at least rm/(2R) supports. A point of I lies in at most one support in the
  negative role (a+b = x+c fixes {a,b}) and one in a positive role (b−c = x−a ≠ 0 fixes
  (b,c)), so a support meets at most three others.
- *Sampling.* With D decreasing and independent of A_i, and A_j∖A_i increasing in the bits
  outside supp(i), Harris gives Pr(A_j | A_i, D) ≤ p; then
  Pr(A_i | no earlier) ≥ Pr(A_i ∩ N | D) ≥ p³(1−3p). The exponent is
  1.005(1−3p)·log(4m/v) ≥ log(4m/v) for p < 1/1000 (script: 2.01·0.997 ≥ 2, p < 1/1000).
  Expected misses ≤ M·v/(4m) = vm/4. k ≤ 0.969m needs 1/m ≤ 1/4000; Chebyshev gives
  10⁶/(pm) < 1/4 since pm > 4·10⁶ (script). Markov and a union bound give the choice of T.
- *Count.* Σ_{j≤πm} C(M,j) ≤ (π/m)^{−πm}(1+π/m)^M ≤ exp(m·π(1+log(m/π))).

## §2 Recording a graph refinement — checked

With thresholds D, P = 2D, T, 2T, V in the five rules of the canonical note:
- Degrees are below D before any insertion; a rule-3 batch adds < P at a vertex, a rule-4
  batch ≤ 3, so degrees stay below D+P. Removed vertices are (o−x)m outsiders and fm recorded
  points; final edges have an outsider of degree < D. Insertions ≤ [(D+P)(o−x+f) + Dx]m = Em.
- Triple degrees: < T at a vertex and < P at a pair before a rule-5 batch, which adds < 2T
  and ≤ 3. Triples vanish at a removed vertex (< 3T each), at an inserted edge (< P+3 each),
  or remain (each has an outsider, < T each): at most [3T(o−x+f) + Tx + (P+3)E]m.
- Recorded vertices: rules 1–2 remove ≥ D outsiders per recorded vertex (neighbours and third
  vertices lie outside I by the invariant); rules 3–4 add ≥ T new edges per recorded vertex;
  rule 5 adds ≥ V new triples. So f ≤ (o−x)/D + E/T + [3T(o+f) − 2Tx + (P+3)E]/V, which
  rearranges to (1) with the stated d, c₊, c₋ (I expanded both sides).
- (2): F determines the transcript; Σ_{j≤φm} C(n,j) ≤ ρ^{−φm}(1+ρ)^n with n ≤ (κ+1/m+o)m.
- Simulation: 150 runs of the five rules on random containers with a planted Sidon set; the
  degree bounds, both insertion bounds, the recorded-vertex bound and the invariant held.

## §3 Packing isometries and discarded incidences — checked

- Same-sign images of S meet in ≤ 1 point, opposite signs in ≤ 2. Marks: Σμ = LH,
  Σμ² ≤ LH + 2L(L−1), so L(H² − 2|B₀|) ≤ |B₀|(H−2) and L ≤ βh√m/(h² − 2β); the quotient
  decreases in H. The identity is not heavy (B₀ ∩ S = ∅), so inverses double only
  translations; C(2j,2) + C(l,2) + 4jl ≤ 2(j+l)², giving θ in (3). Inverse closure gives at
  most one listed map into S at each remaining outsider.
- Each term of the discard count against §2 of the unsigned-cover note: incidence edges e;
  x = 2a−u: Σr² ≤ 2m², Cauchy–Schwarz on B gives √(2β)·m^{3/2}; a graph edge xa₀ in a
  three-seed quadruple: ≤ 2 quadruples × 3 endpoints = 6e; common outsider 2|B|; common
  seed point: Σr² ≤ |S||B| + |B|(|B|−1), giving β√(1+β)·m^{3/2}; edge xy: 6e; crossed edge
  with an unlisted map: < 2H per edge and order, 4He; edge-free quadruples: one outsider
  gives ≤ 2 incidences, two give ≤ 4 comparisons, so active ones cost ≤ 2|B|V and those with
  a stored triple ≤ 3·|B|T·4. Total 13e + 4He + C_*m^{3/2} + 2|B| + 2|B|V + 12|B|T; with
  e ≤ βmD and H ≤ h√m + 1 this is m²b_m of (4).
- A surviving comparison has a listed map taking x to a′ and a to y; it is unique at x, so
  multiplicity is at most two and partners at x are distinct.
- Brute force: 1,500 random instances (Sidon S, outsiders B₀, a graph with S independent,
  H ∈ {2,3,4}, 70% with a planted isometry and crossed edges). Listed maps, set-aside points
  and bad comparisons are formed as in the note. In every instance: L(H²−2|B₀|) ≤ |B₀|H when
  H² > 2|B₀|; at most 2L² points set aside; badness symmetric; after discarding, no distance
  in D, multiplicity ≤ 2 (275 doubled lengths occurred), one listed map at x giving the
  partner, distinct partners; and discarded ≤ 13e + 4(H−1)e + N₁ + N₂ + 2|B| + 2Q₁ + 4Q₂,
  with N₁, N₂ the exact shared-endpoint counts and Q₁, Q₂ the edge-free quadruples with one
  and two outsiders.

## §4 Three bounds on the number of outsiders — checked

- The pool ⌈t_i m⌉ + ⌊θ_i m⌋ ≤ (t_i + θ_i + ξ)m < β_i m exists when x > O_i (script: O_i < β_i).
- (6): surviving incidences ≤ 2(M − 1 − C(|S|,2)); with |S| ≥ (κ−f₁)m, |B| ≥ t₁m.
- (7): Q := Σ_{d≥1, d∉D} W(Rd/M) ≤ M/(2R) − (m²/2R²)E_W(ν) + |S|W(0)/2; surviving incidences
  score W/2 each and total ≤ Q; restoring costs W(0)/2 each. Multiplying by 2R²/m² gives the
  displayed average with R|B|/m ≥ 16. Padding: energy ≤ (2|ν|+Δ)Δ/R ≤ 2Δ, linear term
  ≤ 16Δ/R. Grid: the kinks of W are at 0, ±1, ±8, so common-shift rounding preserves both
  terms in expectation; G is an overlap Gram matrix plus a diagonal; (u−a)ᵀG(u−a) ≥ 0 gives
  the bound 2Al − aᵀGa. My exact certificate (own charges): least bound 32.172652 at centre 0.
- (8): Σ z over surviving incidences ≤ Q + Σ_repeated v; the ψ-split gives
  cb(b − Σ_{y∈B}ψ(u_y)) + Σ_x Σ_{a∈S} vψ(g_x(u_a)); restoring costs z(0) each. Multiplying by
  2R²/m² with s′ = Rb/m gives the cited (1) with right side
  R + 2cs′² + R²W(0)/m + 2R²z(0)b_m. Since 0 ≤ s′−s ≤ R/m and the left terms are nonnegative,
  replacing s′ by s costs 2c(R/m)(2s+R/m). The bracket lies in [W/2, W], so padding costs
  (2+2s/R)Δ₃. The certified lower bound uses only the mass and exceeds R + 2cs² + 0.018.

## §5 Independence number and deletion — checked

- e_J ≤ j(V/4 + T). ΣC(r_d,2) = P_J + 2e_J (also tested on 3,000 random sets);
  ΣC(p_c,2) ≤ e_J and Cauchy–Schwarz give P_J ≤ j(1+√(1+8L))/2, hence C_L.
- Window: j²/(M+w) ≤ 1 + jC_L/w; w = √(MjC_L) gives j ≤ m + √(jC_L) and (9).
- Lemma 2: p∂_pF = E Σ_{v∈H}(s^{τ(H)} − s^{τ(H−v)}) ≥ −2(1−s)∂_sF by the witness lemma;
  along s(t) the derivative of F(t,s(t)) is ≥ 0; the tilt gives p = qy/A and
  A² − (1−1/y)(qy)² = B. Exact check on all 1,100 labelled graphs with ≤ 5 vertices at
  (q,y) = (19/20, 107/100) and (2/5, 3), with equality on matchings with isolates, and on
  200 random graphs with 6–8 vertices.

## §6 Counting transcripts — checked

- N is the mode of Bin(M,q) since N < q(M+1) < N+1; so Pr(|Ω| = N) ≥ 1/(M+1).
- A surviving k-point target is independent in the last graph with F₃ added as isolated
  vertices: α ≤ (1+u+w₃)m, at most (κ+ξ+x₃)m vertices; Markov with y^{α} and Lemma 2.
- (10) is affine; its coefficients at x₀, …, x₃ are positive (script, interval lower bounds),
  so the maximum is at x_i = O_i, where w_i = f_i and n_iρ_i = f_i. With (M+1)⁴ ≤ (2m²)⁴ this
  is (11). κm = κ√M ≤ γ√N since q = (κ/γ)².

## §7 Numerical endpoints — checked

- Monotonicity: b_m, 1/m, u, log(2m²)/m decrease in m; dH₀/dz = π[1 − (1−1/b)log(m/π)/3] < 0.
  M = ⌊N/q⌋ is nondecreasing in N. The script also certifies each row at 2^300, 2^720, 2^3000.
- Recomputed (lower bounds of right minus left):

| Row | N | (6) | (7) | (8) | (11) |
|---|---:|---:|---:|---:|---:|
| 117/118 | 2^164 | 0.00555703 | 0.0318148 | 0.00190285 | 2.59848e-6 |
| 117/118, K = 35/4 | 2^166 | 0.00205561 | 0.0115866 | 0.000666048 | 6.26319e-7 |
| 102/103 | 2^196 | 0.00514034 | 0.0304774 | 0.00172418 | 1.5055e-7 |

- First integers: my bisection on [2^150, 2^230] returns the three N0 of Theorem 1 exactly.
  At N0 the binding margins are ≥ 2.8e-52, 7.1e-52, 8.57e-61; at N0 − 1 exactly one condition
  has a negative upper bound: (8), (7), (7). Container widths a < 1.27372994, 1.27343684,
  1.27340932, the last two below 1 + 35/128.
- Corollary 3: after scaling by j, j², j³ each of (o−x)/D, E₀/T, [3T(o−x)+Tx+(P+3)E₀]/V
  drops by a factor ≥ j and d does not grow; the four m-dependent terms of (4) stay below
  their values at m_* because j⁴ ≤ m/m_*. Larger targets: a k-subset containing F gives the
  same transcript; the count per pass is O((1+log j)/j)·m in the exponent.

## Remarks (none is a gap)

1. §1 does not say why supports are ordered by decreasing size: it makes
   supp(j)∖supp(i) nonempty for every earlier j, which the bound Pr(A_j | A_i, D) ≤ p needs.
2. "First" N0 means first for the tabulated parameters and for hosts with m ≥ 2⁷⁴; other
   parameters could give smaller integers. The note says this.
3. The task text mentions the doubled deletion theorem. The note does not use it, nor the
   canonical deletion theorem's error terms: (9) and Lemma 2 replace both.
4. The window certificate at cutoff 7/25 is a new use of an accepted checker. It passes in
   both the author's run (squared margin ≥ 22.128) and the independent verifier (≥ 14.809);
   the two differ because they bound the cells by different methods.
5. `verify_thresholds.py` executes `../upper-large-deficit/verify_independent.py` with its
   constant `R_CUT` replaced; if that file changes, the assertion on the replaced line fails
   rather than silently using 10⁻⁴.
