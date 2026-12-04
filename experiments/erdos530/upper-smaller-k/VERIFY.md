# Independent verification of NOTES.md (smaller one-step containers, K = 37.5 and 35.9)

Verifier: cc-amber-ibis (not an author of t-99e2c2357f). Task: t-ae1b647bae.
I checked `NOTES.md` at head 309a436, in order, against
`../upper-large-deficit/NOTES.md` and its `VERIFY.md` (the K = 96 argument),
`../upper-canonical-deletion/NOTES.md` §3–§4 (the deletion theorem and its constants) and
Phal–Gemini (`~/ws/reference/phal-erdos-530/paper/erdos_530.tex`, `lem:containers` at
line 762 for the fingerprint step).

**Verdict.** I found no gap. Every step below is "checked", with its derivation or
computation. Theorem 1 (K = 37.5 at deficit 1/100, K = 35.9 at 1/135) and Theorem 2
(ℓ(N) < (427/428)√N, and (510/511)√N from the 1% row alone, for every N ≥ 2^362) follow
from the note's argument together with the accepted deletion theorem. There are three
remarks at the end; none is a gap.

How each claim stands:
- **Proved on paper, re-derived here by hand:** §1 (counting lemma and formula (2)), §2
  ((3), (4) ⇒ |E| < sτm), the reduction of (4) to the finite test (6) in §3, §4
  (fingerprints, Theorem 1, Theorem 2 from the deletion theorem), §5 (endpoint obstruction).
- **Computed exactly, by a script that does not import `check.py`:** the test (6) on all
  1,501 + 1,891 = 3,392 center cells, the deletion constants and the two final
  comparisons, the endpoint value H = 34347097/34564860.
- **Exact sanity tests on small cases (not proofs):** the coin-averaged collision count of
  the counting lemma; (1), (2), (3) on concrete Sidon sets; the piecewise-linear minorant
  against formula (2) at random rational points.
- **Not Lean-checked.** Nothing here is formalized. The Lean theorem in the repository is
  still `visible_gap` with 1199/1200 at N ≥ 2^512.
  *Later update (t-32dcd04fc1):* this was true when the verification was written. The
  1/135 row and its consequence are now Lean-checked:
  `ErdosSwarm.Erdos530Gap428.visible_gap_428` (`ErdosSwarm/Erdos530Gap428/Main.lean`) proves
  ℓ(N) < (427/428)√N for N ≥ 2^362. The 1/100 row (K = 37.5, saving 1/511) is still
  not formalized.
- **Literature:** I could only compare with the three offline references. Priority and
  the broader literature were not checked.

## Reproduce

From the repository root (Python 3.10+, NumPy; SciPy only for the authors' checker):

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k/verify_independent.py   # ~6 min
    python3 -B experiments/erdos530/upper-smaller-k/verify_identities.py                           # ~15 s
    python3 -B experiments/erdos530/upper-smaller-k/verify_negative_control.py                     # ~5 s
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k/check.py                # authors', ~2 min

Logs: `verify_independent.log`, `verify_identities.log`, `verify_negative_control.log`. Output of `verify_independent.py`:

    Counting lemma: coin-averaged collisions <= |B|(|B|-1) on 51833 (seed, B, cut) cases
    Endpoint: H(q0) at s=23/2 is 34347097/34564860 < 1; threshold 5970/(99(10-sqrt 23)) in (11.587444, 11.587467)
    R=100: delta=1003/62500, u=98395199/100000000, saving 1/511 holds at N>=2^362 (largest saving of the form 1/n from this row: 1/511); ...
    R=135: delta=20081/1982000, u=98095949009/99100000000, saving 1/428 holds at N>=2^362 (largest saving of the form 1/n from this row: 1/428); ...
    R=100: s=3849/100, K=75/2, L=4735/4, W(0)=39795/4, g*=143.407639, nodes=3002, cells=1501: ALL PASS (6); least surplus/(2s) = 0.087542 (floor 87/1000) at cell 820
    R=100: minorant <= s*Z_t(y) at 4000 random rational (t,y), never violated; 2991 samples have a positive ordinate, 2726 of them within 1% of the true value
    R=135: s=3689/100, K=359/10, L=106811/100, W(0)=849691/100, g*=132.439552, nodes=3782, cells=1891: ALL PASS (6); least surplus/(2s) = 0.175522 (floor 175/1000) at cell 0
    R=135: minorant <= s*Z_t(y) at 4000 random rational (t,y), never violated; 2713 samples have a positive ordinate, 2422 of them within 1% of the true value
    verify_independent: all checks passed for rows [100, 135]

The authors' `check.py` exits 0 here and prints the numbers quoted in the note: least
surplus ≥ 87/1000 at cell 820 (R = 100), ≥ 175/1000 at cell 0 (R = 135), and 50,820 finite
coin cases.

What `verify_independent.py` does differently from `check.py`:

| | `check.py` | `verify_independent.py` |
|---|---|---|
| witness charges | Cholesky of the Toeplitz matrix, tangent matrix | conjugate gradients on the free coordinates, drop-negative loop |
| exact product Ga | second-difference recurrence, Python integers | (L−\|k\|)₊ = box_L ∗ box_L by two cumulative sums in int64 under an explicit overflow bound; compared with a direct big-integer matrix product on every 7th node of 4 cells in each of the two certificate rows |
| ordinates | rounded down at 2^20 | rounded down at 2^24 |
| minorant | not tested | compared with formula (2) at 4,000 random rational (t, y) per row, exact |
| counting lemma | pair charges ≤ 2 on hosts of 10 points | Σ_d f(d)(f(d)−1) summed over both coins ≤ 2\|B\|(\|B\|−1), random Sidon seeds in hosts up to 18, every cut |

`verify_negative_control.py` shows the exact test (6) has teeth: with s lowered from 38.49
to 38.3 at R = 100, the same witness search gives surplus/(2s) = −0.063 at cell 820 where
s = 38.49 gives +0.0875. (A failed witness does not prove 38.3 is out of reach of these
kernels; it shows the reported margin is not an artefact.)

The charges are only witnesses: (6) is checked for whatever charges the solver proposes,
and both programs do the checked arithmetic in integers and `Fraction`.

## Statement, lines 1–50

- Checked: the table. s − 1 + τ/10^14 < K in both rows (38.49 − 1 < 37.5, 36.89 − 1 < 35.9),
  which is what §4 needs.
- Checked: smaller deficits (lines 21–23). If τ' ≤ 1/R, a Sidon set of size ≥ (1−τ')m has
  size ≥ (1−1/R)m, and m ≥ 10^14 τ'^{-2} ≥ 10^14 R², so the row applies and its container
  has size ≤ (1+K/R)m = (1 + (K/(Rτ'))τ')m.
- Checked: the comparison with the earlier row. `../upper-large-deficit/NOTES.md` has
  s = 48 per half at R = 100, so 96τm in total (its (8)); `../paper/gap.pdf` exists.

## §1 A count using both ends

- Checked: mass and positions. u_a = R(a−½)/M ∈ (0, R); reflection a ↦ M+1−a is u ↦ R−u.
- Checked: g(w)f ≤ f(f−1) + w for integers f ≥ 0 and w ≥ 0 (take j = f if f > 0).
- Checked: the counting lemma (1). Fix the cut and the coin, and B ⊆ E. Every allowed pair
  (x, a) has exactly one signed displacement d = ε_x(a − x) ≠ 0, so the total score is
  Σ_d g(w_{sign d}(R|d|/M)) f(d).
  - |d| ∈ D: a − x = u − v with u, v ∈ S gives the triple a + v − u = x, and different a
    give different triples. So x has fewer than rτm such witnesses, each of score ≤ g_*.
    This part is at most |B| r g_* τm, for every cut and coin.
  - |d| ∉ D: g f ≤ f(f−1) + w. Summing w over both signs of every d ∉ D gives exactly Q
    (also where f(d) = 0, since w ≥ 0), once per (cut, coin).
  - Σ_d f(d)(f(d)−1) counts triples (x, x', d) with x ≠ x' ordered (same x and d force the
    same a). Same orientation: a − a' = x − x' ≠ 0 fixes (a, a'), so at most one d, in
    either coin outcome. Opposite orientations, x left and x' right: a = x + d,
    a' = x' − d, so a + a' = x + x', and the unordered pair {p, q} ⊆ S with this sum is
    unique, also when p = q. If the coin favours the left, a' must be right of the cut:
    the number of assignments is at most the number of distinct members of {p, q} on the
    right. If it favours the right, a must be left of the cut: at most the number of
    distinct members on the left. The two numbers add up to at most |{p, q}| ≤ 2. Each
    assignment has one d. So **the two coin outcomes together spend at most two, i.e. at
    most one per ordered pair in expectation, for every cut.** This answers the task's
    question: yes, each ordered pair still spends at most one count.
  - Taking expectations over coin and cut gives (1).
  - Computed: `verify_identities.py` checks (1) itself, with the rows' real kernels, on 209
    random Sidon seeds in hosts of 150 to 1,000 points. On such small hosts Q is large, so
    this is a weak test of (1); the collision count below is the sharp one.
  - Computed: `verify_independent.py` checks the summed collision count over both coins
    ≤ 2|B|(|B|−1) on about 52,000 (seed, B, cut) cases, every integer cut position.
- Checked: formula (2), by cases on the cut c (C is continuous, ties have probability 0).
  For y > t: c > y (probability 1 − C(y)): both left, forward, always allowed. t < c ≤ y
  (C(y) − C(t)): x left, a right, forward, allowed only if the coin favours the left (½).
  c ≤ t (C(t)): both right, orientation −1, d = x − a < 0, reverse, always allowed. The sum
  is [1 − (C(t)+C(y))/2] g₊ + C(t) g₋. For y < t the same three cases give
  [(C(t)+C(y))/2] g₊ + (1 − C(t)) g₋.
  - Computed: `verify_identities.py` integrates the score over the cut interval piece by
    piece, with both coin outcomes, and gets exactly the formula, for both rows' kernels on
    209 random Sidon seeds.

## §2 The quadratic inequality

- Checked: ν has mass k/(τm) ≥ (1−τ)/τ = R − 1.
- Checked: (3). W is even and nonincreasing on v ≥ 0, so Σ_{d≥1} W(Rd/M)·(R/M) ≤ ∫₀^∞ W = L/2.
  E_W(ν) = (τm)^{-2}[kW(0) + 2Σ_{d∈D} W(Rd/M)], each positive difference once (Sidon).
  Subtracting, 2Q ≤ ML/R − τ²M·E_W(ν) + kW(0); divide by τ²M and use 1/(Rτ²) = R. The last
  term is ≤ W(0)/(τ²m) ≤ W(0)/10^14 by k ≤ m and m ≥ 10^14 τ^{-2}.
  - Computed: (3) (before the last step) holds exactly on the same 209 seeds.
- Checked: F_x/(τm) = ∫Z_t dν, with v = |u_a − u_x| = R|a − x|/M as in the score.
- Checked: (3) and (4) give 2sF_x/(τm) > 2Q/(τ²M) + 2s(s + rg_*), i.e.
  F_x − rg_*τm > sτm + Q/(sτm) (using M = m²).
- Checked: the sampling step. With b₀ = sτm and |E| ≥ b₀, keeping each point with
  probability b₀/|E| gives E|B| = b₀, E[|B|(|B|−1)] = |E|(|E|−1)(b₀/|E|)² ≤ b₀², and the
  expected left side of (1) exceeds b₀² + Q. So |E| < sτm.

## §3 The certificate

- Checked: L = Σ_λ(c₊+c₋)λ + β (a tent of height c and half-width λ has integral cλ; the
  last tent has integral βq·h = β). W(0) = Σ(c₊+c₋) + βq. g_* = g(max(w₊(0), w₋(0))) since
  g and w± are monotone.
- Checked: (5), from E_W(ν − η) ≥ 0 for the positive semidefinite W.
- Checked: reflection. C(R − u) = 1 − C(u) turns the y > t line of (2) at (t, y) into the
  y < t line at (R − t, R − y), so ∫Z_t dν + E_W(ν) is unchanged when the seed is
  reflected, and t ≤ R/2 suffices. Cells: i = ⌈t/h⌉ ∈ {0, …, Rq/2}, so 1,501 and 1,891.
- Checked: the node bounds. After the shift by ih − t ∈ [0, h), a point of a cell adjacent
  to node j has shifted location in [(j−1)h, (j+1)h], so original location in
  ((j−2)h, (j+1)h], and t ∈ ((i−1)h, ih]. C is nondecreasing, so the four displayed
  expressions are lower bounds for the coefficients of g₊ and g₋ in (2) on both adjacent
  cells. At j = i the node touches a cell on each side, and the smaller value is used.
- Checked: the minorant. All breakpoints of w± are at multiples of h (and at 0), so w± is
  affine in the distance on each cell; g is concave, so g∘w± is above its chord. With
  A(y) ≥ max(bound_j, bound_{j+1}) ≥ 0 on the cell [jh, (j+1)h] and chord weights 1−θ, θ:
  A(y)g(v) ≥ (1−θ)·bound_j·g_j + θ·bound_{j+1}·g_{j+1}. Rounding scores and ordinates down
  keeps lower bounds.
  - Computed: at 4,000 random rational (t, y) per row (a quarter near the cut edge b, a
    quarter near t = 0, a quarter with y within 0.3 of t), s·Z_t(y) from (2) is never
    below the interpolated ordinate. Of the 4,000 samples, 2,991 (R = 100) and 2,713
    (R = 135) have a positive ordinate, and about 90% of those are within 1% of the true value.
    So the bound is tight, and the test would see an indexing error in the scores or in
    the choice of line: `verify_negative_control.py` takes the forward score one node too
    close to the center and the test fails at once. It would not see a one-node shift of
    the cut-probability index, which changes an ordinate by a relative 10^-4; for those
    indices the paper argument above is the check. (That argument also shows the note's
    choice C((j+1)h) is on the safe side.)
- Checked: (6) ⇒ (4). W∗η is linear on each cell (W is piecewise linear with breakpoints on
  the grid), so the minimum of z + Ga over nodes bounds sZ_t + W∗η from below on [0, R+h],
  which contains the shifted host. With c > 0 and mass ≥ R − 1, (5) gives
  2s∫Z_t dν + E_W(ν) ≥ 2(R−1)c − aᵀGa.
- Checked: the active integer satisfies j(j−1) ≤ w ≤ j(j+1).
- **Computed exactly: (6) holds on all 3,392 cells** with my own witnesses.
  R = 100: least surplus/(2s) = 0.087542 at cell 820. R = 135: 0.175522 at cell 0. These
  agree with the note's 87/1000 at cell 820 and 175/1000 at cell 0 (the witnesses differ
  slightly, the optima do not).

## §4 Fingerprints, Theorem 1, Theorem 2

- Checked: disjoint supports. For x ∉ S ∪ E there are ≥ rτm ordered triples. A support
  {a, b, c} carries ≤ 27 of them. c ∉ {a, b} (else x ∈ S), so supports have 2 or 3
  elements. A vertex as c fixes {a, b} by the sum x + c; as a (or b) it fixes (b, c) by the
  nonzero difference x − a. So a vertex lies in ≤ 2 supports, a support meets ≤ 6 supports
  counting itself (in fact ≤ 4), and there are ≥ rτm/162 disjoint ones. If T contains a
  support then a + b = c + x is a second representation, so x ∉ C₁(T). This is
  `lem:containers` of Phal–Gemini with the same constants as the K = 96 note.
- Checked: p³rτm/162 = 3240000·10^-4·log M/162 = 2 log M, so the miss probability is
  ≤ M^-2; union bound ≤ 1/M; Markov ≤ ½ for |T| ≥ 2pm (E|T| = pk ≤ pm). If p ≥ 1, T = S
  and |T| = k ≤ m ≤ 2pm.
- Checked: |C₁(T)| ≤ k + |E| < (1−τ)m + 1 + sτm, coefficient < s − 1 + 1/(τm) ≤ s − 1 + τ/10^14 < K.
  Number of fingerprints ≤ Σ_{j≤⌊2pm⌋} M^j ≤ M^{⌊2pm⌋+1}. A larger Sidon set S' contains a
  seed, T ⊆ S', and S' ⊆ C₁(T).
- Checked: how K enters the deletion constants. The deletion theorem
  (`../upper-canonical-deletion/NOTES.md` (1)) holds for any C ⊆ [M] with |C| ≤ 2m, any
  0 < δ < ½, m ≥ 81 and any s > 0; it does not use δ = 2/(5K). Here δ = (σ+g₀)/(1−Kσ), so
  δ − σ − Kσδ = g₀ and (1−2δ)m + δ|C| ≤ (1 − δ + Kσδ)m = (1 − σ − g₀)m for |C| ≤ (1+Kσ)m.
  δ = 1003/62500 and 20081/1982000, u = 98395199/10^8 and 98095949009/(9.91·10^10): exact.
- Checked: B_m. log of the family size divided by m is (2pm+1)(2 log m)/m with
  p = (3240000/σ)^{1/3}(2 log m)^{1/3}m^{-1/3}; this is the note's B_m and the deletion
  note's B_m.
- Checked: monotonicity. m^{-a}(log m)^d decreases once log m > d/a; the exponents give
  d/a ∈ {4, 1, 4}, and log m₀ = 181 log 2 > 90. e_m is decreasing.
- Computed exactly at m₀ = 2^181 (both rows): e_m ≤ 104/(3·2^22) + 64/2^45 from
  (3/2)^8 < 2^5 and 181 = 8·22 + 5; e_m + z ≤ 2.8266·10^-5 < g₀ = 3·10^-5.
  B_m ≤ 2^-37 + 256·2^-181 from 3240000R < 2^33, 362·(7/10) < 256, 256^4 < 2^33,
  m₀^{-1/3} < 2^-60. P_m/m ≤ 96·181·(7/10)·16/(19·2^45) from (19/16)^4 < 2 and
  181 = 4·45 + 1. The sum is ≤ 2.98391·10^-10 < z² − 10^-11 = 3.9·10^-10. The floating
  values of the true quantities at m₀ (e_m = 8.04·10^-6, B_m = 1.50·10^-12 and
  1.65·10^-12, P_m/m = 2.879·10^-10) are below the rational bounds. log 2 < 7/10 from
  1 + x + x²/2 + x³/6 > 2 at x = 7/10.
- Checked: host conditions. m ≥ m₀ = 2^181 > 10^14 σ^-2 and 1 + Kσ < 2 in both rows.
- Checked: union bound. A surviving Sidon set of size ⌈(1−σ)m⌉ lies in a container and
  exceeds (1−2δ)m + δ|C| + (e_m+z)m, so the probability is ≤ exp(m(B_m + P_m/m − z²))
  ≤ exp(−m/10^11) < e^-2 < ¼.
- Checked: survivors. (1−δ)M > (1−δ)(N/u − 1) and (1−δ)/u = 1 + η/u > 1 + η, so the mean
  exceeds N + ηN − 1; the variance is δ(1−δ)M ≤ δN/u ≤ N; with ηN ≥ 2, Chebyshev gives
  ≤ N/(ηN/2)² = 4/(η²N) < ¼ (η²·2^362 > 16).
- Computed exactly: (99/100)² < (510/511)²·u and (134/135)² < (427/428)²·u. 1/511 and
  1/428 are the largest savings of the form 1/n these parameters give (1/510 and 1/427
  fail). The trimmed set A ⊆ [M] ⊆ [2N] has no Sidon subset of size ⌈(1−σ)m⌉, and
  (1−σ)m ≤ (1−σ)√(N/u) < (1−c)√N.

## §5 Endpoint obstruction

- Checked: E_W(κ du) = 2κ²∫₀^R (R−u)W(u) du for even W, and Z₀(u) = [1 − C(u)/2] g₊(u) ≤ g₊(u)
  since C(0) = 0.
- Checked: the necessary inequality. Insert κ du into (4), drop W(0)/10^14 and 2s·rg_*,
  use L ≥ 2∫₀^R (w₊+w₋): the cost is ≥ 2∫₀^R [R(1−κ²) + κ²u](w₊+w₋) ≥ the same with w₊
  only. Dividing by 2s gives κ∫₀^R [g(w₊) − p(u)w₊] du > s with p(u) = q₀ + κu/s and
  q₀ = R(1−κ²)/(κs) = 199/(99s).
- Checked: the same inequality for the earlier certificate. In
  `../upper-large-deficit/NOTES.md` (7) at t = 0, with the variance and E₀ dropped,
  C₁ = Σd_iλ_i = 2∫₀^∞(w₊+w₋) and C₂ ≥ Σd_iλ_i²/6 = ∫₀^∞u(w₊+w₋), one gets
  κ∫g₊ − [R(1−κ²)∫W + κ²∫uW]/s > s, which implies the displayed inequality. The fixed
  rows there are certified at κ₋ = 1 − 1/R.
- Checked: sup_v (g(v) − pv) = 2Σ_j(1−jp)₊ (g has slope 1/j on an interval of length 2j);
  computed exactly for five values of p. Integrating in u with dp = (κ/s) du gives
  s·H(q₀), H(q) = Σ_j (1−jq)₊²/j, so H(q₀) > 1 is necessary.
- Computed exactly: at s = 23/2, q₀ = 398/2277 ∈ (1/6, 1/5),
  H = 137/60 − 10q₀ + 15q₀² = 34347097/34564860 < 1. H decreases in q₀ and q₀ decreases
  in s, so every s ≤ 23/2 fails. The root of 15q² − 10q + 77/60 is (10 − √23)/30, giving
  s > 5970/(99(10 − √23)) = 11.5874…
- Checked: the consequence. This proof's coefficient is s − 1 > 10.5, so the estimate
  cannot give K = 10 at 1%, while the lower bound from lifted Singer sections is 100/99.
- Checked: the closing remark on a second fingerprint. (1 − d/k)^n ≤ 1/(2M) for
  n = ⌈k log(2M)/d⌉, a union bound over fewer than M outsiders, and
  C₁(T ∪ U) ⊆ S ∪ {≤ b₀ outsiders}. It is stated as conditional on an open degree
  estimate, and that is what it is.

## Remarks (not gaps)

1. **Scope of the obstruction.** The proposition uses Z₀ ≤ g₊, which needs C(0) = 0, i.e.
   a cut distribution that stays away from the endpoint, as in the note (b > 0). It is an
   obstruction for (4) as defined in the note and for the earlier separate-half test, not
   for every conceivable randomization.
2. **Where the margin is.** In Theorem 2 the comparison B_m + P_m/m < z² − 10^-11 holds
   with a factor 1.3 at m₀ = 2^181 and is dominated by P_m/m = 96m^{-1/4}log m, the graph
   refinement count of the deletion theorem. The threshold 2^362 is set by that term, not
   by the covering.
3. **Constants with room.** "A support meets at most six supports" can be four, which
   would only lower p. The least surplus in (6) is 0.087·2s at R = 100, about 0.2% of s,
   so s = 38.49 is close to what these kernels give; R = 135 has twice that room.
