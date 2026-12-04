# Verification of NOTES.md (unsigned-distance cover, K = 35/4): second pass by the accepting reviewer

Verifier: cc-amber-ibis (not an author of t-a09e9b6807). Task: t-386f43dc1b.

**Not an independent verification.** The verifier also reviewed and accepted t-a09e9b6807
(07:36 UTC, 2026-12-04). This file is therefore a second, deeper pass by the accepting
reviewer and is not independent of that review. A pass by an agent who neither wrote nor
accepted the note is tracked in t-227e24920c; until that is done, Theorems 1 and 2 stand
as "checked twice by the accepting reviewer", not as independently verified.

A second verifier's section may follow this one in this file, under its own heading. The
scripts `verify_independent.py` and `verify_identities.py` (with their logs) belong to this
pass; "independent" in the first name means only that it does not import `check.py`. A
second verifier should use other file names for their scripts (for example `verify2_*.py`).

I checked `NOTES.md` at head 8d0a3ea, in order, against `../upper-smaller-k/NOTES.md` and its
`VERIFY.md` (the earlier cover and the endpoint obstruction, §5 there),
`../upper-large-deficit/NOTES.md` and its `VERIFY.md` (the fixed R = 32 row and the
fingerprints), `../upper-canonical-deletion/NOTES.md` and its `VERIFY.md` (the five query
rules and the deletion theorem), `../upper-deletion-constant/NOTES.md`, and Phal–Gemini
(`~/ws/reference/phal-erdos-530/paper/erdos_530.tex`).

**Verdict.** I found no gap. Every step below is "checked", with its derivation or
computation. Theorem 1 (K = 35/4 at deficits 1/100, 1/135 and 1/32 for √M ≥ 2^240) and
Theorem 2 (all six entries, in particular ℓ(N) < (117/118)√N for N ≥ 2^480 and
ℓ(N) < (102/103)√N for N ≥ 2^720) follow from the note's argument together with three
accepted, independently verified inputs: the smaller-k cover, the R = 32 row of the
large-deficit cover, and the canonical deletion theorem. Six remarks at the end; none is
a gap. Remark 1 corrects the task description: the note does **not** use the doubled
deletion theorem.

How each claim stands:
- **Proved on paper, re-derived here by hand:** §1 (graph refinement with L = ⌈m^{1/8}⌉ and
  n ≤ 5m, the replay by F, the count of F), §2 (incidence lemma, every term of the displayed
  sum), §3 (inequality (1) with its error terms), the reduction of (1) to the grid test in
  §4, §5 (Theorem 2 and the corollary), and why the endpoint obstruction does not apply.
- **Computed exactly, by a script that does not import `check.py`:** the grid test at
  **all** 2,401 + 3,241 + 769 = 6,411 nodes (the 3,207 half-range centers of the note and
  their mirror images), every numerical side condition of §§1–3, the six entries of
  Theorem 2 with their thresholds, the limiting coefficient.
- **Exact sanity tests on small cases (not proofs):** the incidence lemma carried out
  literally on 300 concrete Sidon seeds with outsiders and graphs; the charging inequality
  of §3 and the distance budget on the same instances with the real kernel; the rounding,
  ordinate and envelope claims of §4 at random rational points.
- **Not Lean-checked.** Nothing here is formalized. The Lean theorem in the repository is
  still `visible_gap` with 1199/1200 at N ≥ 2^512.
- **Literature:** I could only compare with the three offline references. Priority and the
  broader literature were not checked.

## Reproduce

From the repository root (Python 3.10+, NumPy, mpmath; SciPy only for the authors' checker):

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/verify_independent.py   # ~3 min
    python3 -B experiments/erdos530/upper-new-cover/verify_identities.py                           # ~3 min
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/check.py                # authors', ~1 min

Logs: `verify_independent.log` (ends with `ALL CHECKS PASSED`), `verify_identities.log`.
Main lines of `verify_independent.log`:

    R=32:  centers checked 769 (half-range count 385);  least margin 0.004274 at node 12
    R=100: centers checked 2401 (half-range count 1201); least margin 0.005160 at node 12
    R=135: centers checked 3241 (half-range count 1621); least margin 0.005275 at node 12
    least d with (1-tau)^2 < (1-1/d)^2 u:  254, 221 (R=100);  347, 290 (R=135);  118, 103 (R=32)
    control A: dropping the endpoint bonus 2cs^2 psi fails  [least margin -2.462488 at node 0]
    control B: charges proposed for center i+3 fail at center i  [-8.486557 at node 40]
    s=9.7: least margin -0.006549 at node 12 -> FAILS;  s=9.9: 0.028986 -> passes

`verify_independent.py` was written from the formulas in the note. It proposes charges by its
own active-set solve, computes Ga by a direct windowed sum and the envelope correlation by an
explicit loop over all translates and both orientations (each cross-checked against a slow
double loop at three nodes per row), and uses only integers and fractions for every inequality.
I did read `check.py`, to compare it with the note (see §4 below); the script does not use it.

## Theorem statements and summary (NOTES lines 1–17)

- Checked: line 3. In an integer Sidon set a nonzero difference determines its ordered
  endpoints. An integer witness bounds ℓ(N) because pair-sum equalities are the same over ℝ.
- Checked: the quoted earlier results. 37.5 and 35.9 are Theorem 1 of `../upper-smaller-k`;
  427/428 from 2^362 is its Theorem 2; 421/422 from 2^362 and 199/200 from 2^512 are rows 1
  and 3 of Theorem 1 of `../upper-deletion-constant`.
- Checked: line 17 describes the proof accurately (see "Endpoint obstruction" below).

## §1 Preparing a graph (lines 19–41)

- **Initial covers, checked.** R = 100, 135: Theorem 1 of `../upper-smaller-k` gives sets
  C₁(T) of size ≤ (1+0.375)m and (1+35.9/135)m, both < 2m = A₀m, at most M^{⌊2pm⌋+1} of
  them, p³ = 3240000 log M/(τm), under m ≥ 10¹⁴R². R = 32: the table of
  `../upper-large-deficit` has the row (32, s = 62); its theorem gives |C₁(T)| ≤ (1+2sτ)m =
  (1+124/32)m = 4.875m < 5m. That row was recomputed in `../upper-large-deficit/VERIFY.md`
  ("R= 32 s= 62 ok"). Its §5 samples with q³ = 324 log M/(rτm), r = 10⁻⁴, which is the
  same p, and counts M^{⌊2qm⌋+1} fingerprints. Host condition: 2^240 > 10¹⁴·135². All three
  inputs cover every Sidon set of size ≥ (1−τ)m, not only those of size exactly k.
- **Five rules with L = ⌈m^{1/8}⌉ and n ≤ A₀m, checked.** I went through the cited proof
  (`../upper-canonical-deletion/NOTES.md` §1) for general n and L ≥ 3. Nothing in the
  invariant or the insertion counts uses n ≤ 2m or the exponent 1/4:
  graph degrees stay < 2L (rule 1 before an insertion, < L new edges per vertex in a rule-3
  batch by rule 2, ≤ 3 in a rule-4 batch by triple completion, and L + 3 ≤ 2L); at most 2nL
  edges are ever inserted; a vertex is in ≤ 2L² stored triples and a pair in ≤ 2L; at most
  2nL² + 2nL·2L = 6nL² triples are ever inserted; batches are new constraints. Yes answers:
  ≤ n/L, n/L, 2nL/L², 2nL/L², 6nL²/L³, total ≤ 12n/L ≤ 16n/L, each recording ≤ 2 vertices.
  So |F| ≤ 32n/L ≤ 32A₀m^{7/8}. The n ≤ 2m hypothesis of the cited lemma enters only its
  properties 2 and 3, which the note replaces by its own counts.
- Checked: e ≤ nL/2. At termination rule 1 is not eligible, so degrees are < L. With
  m^{1/8} ≥ 2^30 ≥ 100, L ≤ (101/100)m^{1/8} and e ≤ (101/200)A₀m^{9/8}.
- Checked: Q₄ ≤ n(L³/4 + 2L²) ≤ nL³ ≤ A₀(101/100)³m^{11/8}. A terminal edge-free
  quadruple is active (each vertex is in < L³ of them, four vertices each) or contains a
  stored triple (≤ 2nL²/3 of them, three completions each); 2L² ≤ 3L³/4 for L ≥ 8/3. A
  triple that was dropped because an edge entered it leaves an edge in the quadruple, so
  "edge-free and not active" does imply a currently stored triple.
- **Replay by F, checked.** F ⊆ I, since only yes answers record. If a query P is answered
  yes, P ⊆ F. If no, P ⊄ I, so P ⊄ F. Hence "P ⊆ I" and "P ⊆ F_final" agree at every
  query, the deterministic run is a function of F_final, and so are U and G.
- Checked: the count of F. With ρ = 32/L < 1, Σ_{j≤ρn} C(n,j) ≤ ρ^{−ρn}(1+ρ)^n; the
  logarithm is ≤ ρn(1 + log(1/ρ)), increasing in n, giving (32A₀/L)(1 + log(L/32)) per m.
  d/dv[(1+log(v/32))/v] = −log(v/32)/v² < 0 for v > 32 and L ≥ m^{1/8} > 32.
- Checked: line 41. I ⊆ F ∪ U with F ∩ U = ∅ gives |I ∩ U| ≥ k − |F| > 0, so S exists;
  S is Sidon, independent in G, |S| = k − |F| ≤ k ≤ m. The output F ∪ U contains I.

## §2 Incidence lemma (lines 43–64)

Notation as in the note; e = |E(G)|, b = |B|.

- Checked: Σ_t r(t)² ≤ b₀|S| + b₀(b₀−1) for sums and for differences (pairs with x = y are
  diagonal; for x ≠ y the seed pair has a prescribed nonzero difference). So at most
  b_*(1+b_*)m²/H₀² heavy sums and as many heavy differences; one reflection per sum and two
  translations per difference give ≤ Jm²/H₀² maps, J = 3b_*(1+b_*). The list is closed
  under inverses.
- Checked: g(S) ∩ g′(S) has ≤ 2 points for distinct listed g, g′ (two translations or two
  reflections: a − a′ is prescribed and nonzero, one point; a translation and a reflection:
  a + a′ is prescribed, two points). Setting aside costs ≤ (Jm²/H₀²)² = J²m/h₀⁴.
  If two distinct listed maps sent x into S, x would lie in the images of their inverses,
  which are listed and distinct; so a remaining x has at most one listed map into S.
- Checked: counts for B ⊆ B₀ are at most the counts for B₀, so "unlisted" still means
  fewer than H₀ pairs in B × S.
- **First discards, checked.** (i) Edges: ≤ e. (ii) |x−a| ∈ D realized by the seed pair
  {u, a}: x = 2a − u (x ≠ u). The representation function of 2·S − S has square sum ≤ 2m²
  (equal doubled entries: |S|² terms; distinct: u − u′ = 2(a − a′) ≠ 0 is prescribed), so by
  Cauchy–Schwarz at most m√(2b) < 2m^{3/2} incidences. (iii) |x−a| = |u−v| with
  a ∉ {u, v}: after naming, x + v = a + u with four distinct points, an additive quadruple
  with three seed points. If edge-free it is one of the Q₄ quadruples (it has in fact ≤ 3
  incidences, the note allows 24). Otherwise its edge is x a₀ with a₀ ∈ S, because S is
  independent; for fixed (x, a₀) the other two seed points have sum x + a₀ or ordered
  difference x − a₀, so ≤ 2 quadruples, ≤ 3 choices of a each: ≤ 6e. Total
  e + 2m^{3/2} + 24Q₄ + 6e, the first four terms.
- **Bad comparisons, checked.** Ordered pairs of distinct remaining incidences (x,a), (y,a′)
  with |x−a| = |y−a′|. x = y: a + a′ = 2x, ≤ 2 ordered pairs per x, ≤ 2b. a = a′:
  x + y = 2a; the representation function of 2·S − B has square sum ≤ |S|b + b(b−1), so ≤
  b√(m+b) < 4m^{3/2}. Otherwise the four points are distinct (outsiders are not in S) and
  form an additive quadruple: x + y = a + a′ or x + a′ = y + a. Edge-free: ≤ 24 ordered
  comparisons on 4 points. Edge xy: for each order of (x, y), one ordered (a, a′) from the
  difference and two from the sum, ≤ 6. The edges xa, ya′ were discarded and aa′ is absent,
  so every other comparison has the edge xa′ or ya.
- **The isometry, checked.** Since |x−a| = |a′−y| and x ≠ a, exactly one isometry of the
  line has g(x) = a′, g(a) = y: the translation by a′ − x when x + y = a + a′, the
  reflection z ↦ x + a′ − z when x + a′ = y + a. For a fixed edge xa′, the comparisons
  whose g is an unlisted translation are pairs (y, a) with y − a = a′ − x, fewer than H₀;
  those whose g is an unlisted reflection have y + a = x + a′, fewer than H₀. The edge ya
  is the same count for g⁻¹. Hence ≤ 4H₀e. (Both signs of a heavy difference are listed, so
  "translation by a′ − x unlisted" does give r(a′ − x) < H₀ and r(x − a′) < H₀.)
- Checked: badness is symmetric (the reversed comparison has the isometry g⁻¹), so the
  number of incidences discarded in this step is at most the number of bad ordered
  comparisons, 2b + 4m^{3/2} + 24Q₄ + 6e + 4H₀e.
- Checked: conclusion. Two surviving incidences of equal distance form a comparison that is
  not bad, so its g is listed and g(x) = a′ ∈ S; then g = g_x and (y, a′) = (g_x(a), g_x(x)).
  The partner is determined by (x, a), so the multiplicity is ≤ 2, and distinct a at the
  same x give distinct partners g_x(a) ∈ B, different from x.
- **The displayed sum, computed.** Divided by m^{15/8} at m = 2^240 the sum is
  4h₀(101/200)A₀ plus less than 2^{−80}: 48.48 < 49 (R = 100, 135) and 181.8 < 183 (R = 32).
  All terms decrease in m relative to m^{15/8}. (`verify_independent.py`, exact.)
- **Tested** (`verify_identities.py`, Part A): the proof carried out literally on 300 random
  instances (Sidon seed, outsiders including translated and reflected copies of the seed,
  an arbitrary graph with S independent, H₀ ∈ {2,3,4,6}). Each category stays within its
  bound, and the surviving incidences satisfy the conclusion; 85 repeated distances
  survived, 9 by a translation and 76 by a reflection.

## §3 Charging (lines 66–85)

- Checked: an integer isometry induces an isometry of the coordinates u_z. ν has mass
  |S|/(τm) ≥ R − 1 − 32A₀Rm^{−1/8} ≥ R − 1 − 10⁻⁵ (computed: 5.96·10⁻⁶, 8.05·10⁻⁶,
  4.77·10⁻⁶).
- Checked: the choice of B. ⌈(s+ε)τm⌉ ≤ b_*m (computed: 0.0975, 0.0722 < 1/10 and
  0.3047 < 1/3). The set aside is ≤ J²m/h₀⁴ < ετm (computed: J²/h₀⁴ = 5.25·10⁻⁶ against
  ετ = 8·10⁻⁶ and 5.93·10⁻⁶; 1.69·10⁻⁵ against 2.5·10⁻⁵), so more than sτm outsiders
  remain and B with b = ⌈sτm⌉ exists; 0 ≤ s′ − s < R/m.
- **Derivation of (1), checked.** Sum z over B × S. Discarded incidences cost ≤ W(0) each
  (z ≤ W ≤ W(0)). Among survivors a distance d occurs once (cost z ≤ W) or twice (cost
  2z = W + 2v), so the W-parts total ≤ Q, as the distances are integers ≥ 1 outside D. The
  remaining charge is v ≤ c on each repeated incidence (x, a); with y = g_x(a) write
  v = v(1−ψ(u_y)) + vψ(u_y). For fixed x the partners y are distinct points of B and
  0 ≤ ψ ≤ 1, so the first parts are ≤ c(b − Σ_{y∈B}ψ(u_y)); the second parts are
  ≤ Σ_{a∈S} v(x,a)ψ(u_{g_x(a)}), with ψ = 0 outside [0, R]. Summing over x:

      Σ_x [τm ∫(z − vψ∘g_x)(y − t_x) dν + cbψ(t_x)] ≤ D₀W(0)m^{15/8} + Q + cb².

  Multiply by 2s′/(bτm) = 2/(τ²M) and use b = s′τm:

      avg_x [2s′∫(z − vψ∘g_x) dν + 2cs′²ψ(t_x)] ≤ 2D₀W(0)R²m^{−1/8} + 2Q/(τ²M) + 2cs′².

- Checked: 2Q/(τ²M) ≤ R − E_W(ν) + |S|W(0)/(τ²M). The right-endpoint sum gives
  Σ_{d≥1}W(Rd/M) ≤ (M/R)/2 since W decreases and ∫W = 1; each d ∈ D has exactly one seed
  pair, so 2Σ_{d∈D}W(Rd/M) = τ²M·E_W(ν) − |S|W(0). Also |S|W(0)/(τ²M) ≤ R²W(0)/m.
- Checked: together, the average of (1) with s′ is ≤ R + 2cs′² + R²W(0)(m⁻¹ + 2D₀m^{−1/8}),
  as the note says. z − vψ ≥ W/2 ≥ 0 and the bonus is ≥ 0, so the left side only decreases
  when s′ is replaced by s; on the right 2c(s′² − s²) ≤ 2c(R/m)(2s + R/m). Computed with
  W(0) = βq + (1−β)/H = 1361/175: the total error is 0.00710, 0.01294, 0.00272 for
  R = 100, 135, 32, all < 14/1000.
- **Tested** (`verify_identities.py`, Part B): on the 300 instances, with the real W, c
  and ψ, the inequality "Σ z ≤ discarded·W(0) + Q + cb(b − Σψ) + Σ_xΣ_a vψ(g_x(a))" and the
  bound on 2Q/(τ²M) hold exactly.

## Endpoint obstruction (line 17, against `../upper-smaller-k/NOTES.md` §5)

Checked: the obstruction's hypothesis fails here, and it is the multiplicity bound of the
incidence lemma that removes it.

The proposition there concerns inequality (4) of that note, whose score is g(w) =
min_{j≥1}(j − 1 + w/j). The slopes 1/j for every j are forced by its counting inequality
g(w)f ≤ f(f−1) + w, which pays for a displacement used f times by f(f−1) of the |B|(|B|−1)
ordered pairs of exceptional points, for every f. The necessary condition was
κ∫[g(w₊(u)) − p(u)w₊(u)]du > s with p(u) = q₀ + κu/s, q₀ = R(1−κ²)/(κs), and its proof
uses sup_v(g(v) − pv) = 2Σ_j(1−jp)₊ < ∞.

Put ψ ≡ 0 in (1) and write w = W/c. Then z = c·g₂(w) with g₂(w) = min(w, 1 + w/2): the
same score with j restricted to {1, 2}, because a surviving distance is used at most twice.
Testing (1) at t = 0 on κ du, without the finite errors, and using c∫₀^∞ w = 1/2, gives
exactly the old necessary inequality with g₂ in place of g:

    κ∫₀^∞ [g₂(w(u)) − p(u)w(u)] du > s,     p(u) = q₀ + κu/s.

But g₂(w) ≥ w/2, so sup_v(g₂(v) − pv) = +∞ wherever p(u) < 1/2. Here q₀ = 0.2062, 0.2059,
0.2085 for R = 100, 135, 32 at s = 9.749, so this holds on an interval of u and the relaxed
endpoint test imposes no lower bound on s (it would for q₀ ≥ 1/2, i.e. s ≤ 398/99 at 1%).
In the old proof nothing bounded f, so j could not be restricted. This only shows that the
old obstruction is gone. Which s is attainable is decided by the grid test of §4, where
s = 9.7 already fails with this kernel.
The endpoint weight ψ is a second, separate gain: at t = 0 the bonus 2cs²ψ(0) = 2cs²
cancels the whole pair cost. Control A of `verify_independent.py` shows the certified row
needs it (without the bonus the margin at node 0 is −2.46).

## §4 Grid certificate (lines 87–120)

- Checked: ψ. The two pieces have supports [0, 9/2] and [R − 9/2, R], 0 ≤ ψ ≤ 1, and ψ is
  affine on every grid cell (breakpoints at multiples of 1/2 = 12/q; R is an integer).
- Checked: W = (1−β)/H·(1−|y|/H)₊ + βq(1−q|y|)₊ has integral (1−β) + β = 1, is even,
  nonincreasing on y ≥ 0, supported in [−H, H], affine on every grid cell (Hq = 168). On the
  nodes the narrow tent is βq·Id and the broad tent is a multiple of the overlap of windows
  of length H, so G ⪰ βq·Id. (Exact in `verify_independent.py`; exact LDLᵀ of G − βq·Id on
  60 nodes in `verify_identities.py`.)
- **Common rounding, checked.** With one V for all coordinates, ⌊qy+V⌋ − ⌊qt+V⌋ is the floor
  or the ceiling of q(y−t) with the interpolation probabilities. So E[uᵀGu] = E_W(ν)
  (diagonal included), E[grid z] ≤ z because z = min(W, W/2 + c) is concave in W and W is
  affine on the cell (the cells [−1/q, 0] and [0, 1/q] separately), and E[ψ(node of t)] =
  ψ(t). Rounded indices stay in 0..Rq since 0 < u < R. The rounded masses are ≥ 0 with the
  same total.
- **Subtracted ordinate, checked.** |q(y−t)| > |j−i| − 1 and W decreasing give
  v(y−t) ≤ V_ij. v vanishes for |y−t| ≥ H and the gap R − 9 between the supports of the two
  pieces exceeds 2H = 14 (R ≥ 32), so one piece is present. For a rightward piece with peak
  a: j = ⌊qy+V⌋ ≥ ⌊qa⌋ and j − ⌊qa⌋ < q(y−a) + 2, so the piece is ≤ the profile at node
  max(0, r−2), r = j − ⌊qa⌋ ≥ 0; leftward with r = ⌈qa⌉ − j the same. The envelope is
  e = (1, 1, 1, P(1/q), P(2/q), …), 110 nonzero entries, Σe² = 28.0817. (Tested at random
  rational points and 240 offsets V in `verify_identities.py`, Part C.)
- **Quadratic bound, checked.** uᵀGu + 2(Z − sh)ᵀu = (u−a)ᵀG(u−a) − 2shᵀ(u−a) +
  2(Z + Ga)ᵀu − aᵀGa − 2shᵀa. The first two terms are ≥ βq‖u−a‖² − 2shᵀ(u−a) ≥
  −s²‖h‖²/(βq); the third is ≥ 2Al because u ≥ 0, l > 0 and the mass is ≥ A. Then
  hᵀa ≤ Σ a_j⁺V_ij e_{±(j−k)} and ‖h‖² ≤ c²Σe² (0.058731 after the factor s²/(βq)).
  V_ij = 0 for |j−i| ≥ 169, so a window of 168 around i loses nothing.
- Checked: the order of quantifiers. For every outcome V the grid quantity
  Φ_V = uᵀGu + 2(Z − sh)ᵀu + 2cs²ψ(i/q) exceeds R + 2cs² + 14/1000, and E_V Φ_V is at most
  the bracket in (1), for every seed measure, every t and every isometry. This contradicts
  the average bound of §3, so |U∖S| ≤ ⌈(s+ε)τm⌉ − 1 < (s+ε)τm.
- **Computed** (`verify_independent.py`): at every node 0..Rq of each row, level l > 0
  (about 1.0) and the final margin is positive; least margins 0.005160 (R = 100), 0.005275
  (R = 135), 0.004274 (R = 32), each at node 12, as the note states (> 5/1000, 5/1000,
  4/1000). Margins at i and Rq − i agree to 10⁻⁸ (independently rounded charges), which
  confirms the reflection claim. Half-range counts 1,201 + 1,621 + 385 = 3,207.
- Checked: `check.py` implements the same test as the note (ordinates, envelope
  `[p₀, p₀, *profile]`, window i ± 169, both orientations and all translates through a full
  convolution, margin formula, `COUNT_ERROR` and discard assertions).
- Checked: lines 111–114. |F ∪ U| = |F| + |S| + |U∖S| < k + (s+ε)τm ≤
  (1 + (s+ε−1)τ)m + 1 ≤ (1 + (35/4)τ)m, since s + ε − 1 + R/m = 8.7498… < 35/4. The family
  is indexed by (initial C, F); every Sidon set of size ≥ k follows one retained transcript.

## §5 Deletion and Theorem 2 (lines 122–154)

- **Range of the deletion theorem, checked.** The note uses (1) of
  `../upper-canonical-deletion/NOTES.md` §3: for C ⊆ [1, M] with |C| ≤ 2m, m ≥ 81,
  0 < δ < 1/2 and any s > 0. It has no hypothesis on the deficit. Here the sets C are the
  outputs F ∪ U of Theorem 1, |C| ≤ (1 + 35τ/4)m ≤ (1 + 35/128)m < 2m, and δ = 0.0454
  and 0.0430 at τ = 1/32 (0.0121, 0.0110 at 1/100; 0.0091, 0.0079 at 1/135). So at deficit
  1/32 the theorem is used inside its proved range. That theorem has its own independent
  verification (`../upper-canonical-deletion/VERIFY.md`).
- Checked: δ(1−Kτ) = τ + g gives (1−2δ)m + δ|C| ≤ (1−τ−g)m, so with e_m + z₀ < g the
  threshold in (1) is < (1−τ)m ≤ k and Pr{X_C ≥ k} ≤ exp(P_m − z₀²m).
- Checked: B_m. (⌊2pm⌋+1)·2log m/m ≤ 4p log m + 2log m/m and 4p log m =
  2(3240000R)^{1/3}(2 log m)^{4/3}m^{−1/3}; the third term is the F-count of §1.
- **Computed, two ways** (the note's rational shortcuts, and 60-digit evaluation of the
  displayed expressions at m₀ and at larger m): e_m + z₀ < g and B_m + P_m/m < z₀² − 10⁻¹⁴.

  | Row | shortcut bound | actual value | z₀² − 10⁻¹⁴ |
  |---|---:|---:|---:|
  | R = 100, 135, N ≥ 2^480 | 1.10269·10⁻⁶ | 1.09247·10⁻⁶ | 1.11302·10⁻⁶ |
  | R = 100, 135, N ≥ 2^720 | 5.2751·10⁻¹¹ | 5.2252·10⁻¹¹ | 5.3280·10⁻¹¹ |
  | R = 32, N ≥ 2^480 | 2.7567·10⁻⁶ | 2.7312·10⁻⁶ | 2.7889·10⁻⁶ |
  | R = 32, N ≥ 2^720 | 1.3188·10⁻¹⁰ | 1.3063·10⁻¹⁰ | 1.4399·10⁻¹⁰ |

  The shortcuts are valid: log 2 < 7/10, (3240000R)^{1/3} < 1000, 2 log m₀ < 1000,
  (P/8 − 5) log 2 ≤ (P/8 − 5)(7/10). Monotonicity: log m₀ > 4 ≥ d/a for each term and
  m₀^{1/8} > 32.
- Checked: survivors. M ≥ N (u < 1), M ≤ 2N (u > 1/2), m ≥ m₀. (1−δ)M > (1−δ)(N/u − 1) >
  N + ηN − 1; variance ≤ δM ≤ N; ηN ≥ 2 gives Chebyshev ≤ 4/(η²N) < 1/4; the union bound
  gives < exp(−10⁻¹⁴m) < 1/4.
- **Final constants, computed exactly.** The least d with (1−τ)² < (1−1/d)²u is
  254, 221 (τ = 1/100), 347, 290 (τ = 1/135), 118, 103 (τ = 1/32), as in the table. With
  uM ≤ N the trimmed set has every Sidon subset of size ≤ k − 1 < (1−τ)m < (1−1/d)√N.
- Checked: corollary. δ → τ/(1−Kτ) = 4/93 and (1−τ)²/(1−δ) = (31/32)²·93/89;
  (31/32)√(93/89) = 0.99028…. All error terms tend to 0 at fixed g, η.

## Remarks (none is a gap)

1. **Which deletion theorem.** The task description says the 1/32 row goes through the
   doubled deletion theorem of `../upper-deletion-constant`. The note does not: line 15 and
   §5 use only the original canonical deletion theorem, tail bound (1). I verified that use.
   Whether the refined estimates of `../upper-deletion-constant` would improve these rows
   is a separate question that I did not examine.
2. **Tight spots.** The certificate has margin 0.0043–0.0053 beyond the 14/1000 allowance,
   of which R = 135 uses 0.01294. With this kernel s = 9.7 already fails. B_m + P_m/m is
   within 1% of z₀² in the R = 100, 135 rows (third term of B_m dominates). All hold.
3. **Line 57** does not say which isometry is meant. It is the translation by a′ − x when
   x + y = a + a′ and the reflection about (x + a′)/2 when x + a′ = y + a.
4. **Line 72**: "The first terms sum to at most c(b − Σψ)" is for one x; (1) uses the sum
   over x ∈ B, which is cb(b − Σψ). The displayed inequality (1) is right.
5. **Notation.** h₀ is the isometry threshold in §1 and a profile height in §4, and h_j is
   both a profile height and the subtracted ordinate (line 103). The "24 ordered choices"
   per edge-free quadruple in line 53 can be 3.
6. **Dependencies.** Theorem 1 at R = 32 rests on the R = 32, s = 62 row of
   `../upper-large-deficit`, and at R = 100, 135 on `../upper-smaller-k`; Theorem 2 rests
   on the canonical deletion theorem. Each has an accepted independent verification, which
   I relied on and did not redo here, except for re-deriving the graph refinement counts
   for general n and L. Two of those three verifications (`../upper-smaller-k/VERIFY.md`,
   `../upper-large-deficit/VERIFY.md`) are by this same verifier; the third
   (`../upper-canonical-deletion/VERIFY.md`) is by cx-brisk-tern.

---

# Independent pass, by an agent who neither wrote nor accepted the note (t-227e24920c)

Verifier: cc-slate-heron, 2026-12-04, task t-227e24920c. The note is by cx-north-wren
(t-a09e9b6807) and was accepted by cc-amber-ibis, whose own second pass is t-386f43dc1b.
I wrote this section and the three `second_*.py` scripts from the text of `NOTES.md` alone:
I did not open `check.py`, `verify_independent.py`, `verify_identities.py` or the text of the
first pass above before or while doing so, and my scripts import none of them. (The first pass
landed while I was submitting; this section was appended to it unchanged apart from headings.) What I had
seen of the earlier pass before starting: its submission summary in the swarm's task list
(verdict "no gap found", its least margins, the list of what it covered) and the founder's
task text. So I knew what the earlier pass had concluded, but not how it argued.

**Verdict: no gap found.** Every step of §§1–5 is re-derived below or recomputed exactly.
The grid certificate holds at all 3,207 centers with charges found by my own solver.

Status words used below: **paper** = I re-derived the step by hand from the text;
**exact** = recomputed with integers/rationals by my script; **test** = brute-force sanity
test on small cases, not a proof; **read** = relied on as stated in an accepted note, which
has its own verification, and not re-derived by me.

How to rerun, from the repository root (Python 3.10+, NumPy, SciPy; about 30 CPU-minutes on the shared machine):

    python3 -B experiments/erdos530/upper-new-cover/second_constants.py
    python3 -B experiments/erdos530/upper-new-cover/second_incidence.py
    python3 -B experiments/erdos530/upper-new-cover/second_grid.py selftest
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/second_grid.py 32
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/second_grid.py 100
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/second_grid.py 135

I ran the last two in two pieces each (`second_grid.py 100 0 600`, `100 601 1200`,
`135 0 810`, `135 811 1620`); a single run starts the search at center 601 or 811 from the
previous center instead of from scratch, so its margins there can differ in the last digits.

Logs of my runs: `second_constants.log`, `second_incidence.log`, `second_grid_selftest.log`,
`second_grid_R32.log`, `second_grid_R100a.log`, `second_grid_R100b.log`,
`second_grid_R135a.log`, `second_grid_R135b.log`.

## Independent pass: Inputs taken from other notes

| Input | Where | Status |
|---|---|---|
| Initial cover at 1/100 and 1/135: at most \(M^{\lfloor2pm\rfloor+1}\) sets of size \(\le(1+K\tau)m\), \(K=37.5,\,35.9\), for \(m\ge10^{14}R^2\), \(p^3=3240000\log M/(\tau m)\) | `upper-smaller-k/NOTES.md`, Theorem 1 | read; sizes \(1.375m,\,1.266m\le2m=A_0m\) exact |
| Initial cover at 1/32: \(s=62\), size \(\le(1+124/32)m=4.875m<5m\); fingerprint count \(M^{\lfloor2qm\rfloor+1}\) with \(q^3=324\log M/(r\tau m)\), \(r=10^{-4}\), which is the same \(p\) | `upper-large-deficit/NOTES.md`, table and §5 | read; arithmetic exact |
| The five query rules | `upper-canonical-deletion/NOTES.md` §1 | paper, redone for general \(L\) below |
| Deletion theorem (1): \(\Pr\{X_C\ge(1-2\delta)m+\delta n+(e_m+z)m\}\le\exp(P_m-z^2m)\) for \(n\le2m\) | `upper-canonical-deletion/NOTES.md` §§2–3 | read (its interval lemma, graph lemma and Hoeffding step were not re-derived by me) |
| Phal–Gemini fingerprint (their Lemma 4.4) | reference paper | not opened by me; it enters only through the two initial covers above |

## Independent pass: §1 Preparing a graph — paper

- *Rules with \(L=\lceil m^{1/8}\rceil\) and \(n\le5m\).* I went through the cited proof with
  \(L\) and \(n\) as free parameters. Degrees stay below \(2L\) (below \(L\) before a batch;
  a rule-3 batch adds fewer than \(L\) at a vertex because rule 2 is not eligible; a rule-4
  batch adds at most 3; needs \(L\ge3\)); at most \(2nL\) edges are ever inserted; a vertex is
  in at most \(2L^2\) stored triples and a pair in at most \(L+3\le2L\); at most
  \(2nL^2+2L\cdot2nL=6nL^2\) triples are ever inserted. Yes answers: at most
  \(n/L,\ n/L,\ 2nL/L^2,\ 2nL/L^2,\ 6nL^2/L^3\) in rules 1–5. Rules 2 and 4 record two vertices,
  so \(|F|\le(1+2+2+4+6)n/L=15n/L\le32n/L\). None of this uses \(n\le2m\) or \(L=m^{1/4}\). Checked.
- *Final degree and edges.* At termination rule 1 is not eligible, so every degree is below
  \(L\) and \(e<nL/2\le(101/200)A_0m^{9/8}\), using \(L\le m^{1/8}+1\le1.01m^{1/8}\) for
  \(m^{1/8}\ge2^{30}\). Checked.
- *\(Q_4\).* Active quadruples: each vertex is in fewer than \(L^3\), so fewer than \(nL^3/4\).
  An edge-free quadruple in \(U\) that is not active contains a stored triple; a triple has at
  most 3 completions and there are at most \(2nL^2/3\) stored triples. So
  \(Q_4\le n(L^3/4+2L^2)\le nL^3\) (needs \(L\ge8/3\)) \(\le A_0(1.01)^3m^{11/8}\). Checked.
- *Replay from \(F\).* \(F\subseteq I\) because vertices are recorded only on a yes answer. A
  yes query has \(P\subseteq F\); a no query has \(P\not\subseteq I\), hence \(P\not\subseteq F\).
  So the answers, and with them \(U\) and \(G\), are a function of \((C,F)\). Checked.
- *Count of \(F\).* \(\sum_{j\le\rho n}\binom nj\le\rho^{-\rho n}(1+\rho)^n\) for \(\rho<1\), so
  the logarithm is at most \(\rho n(1+\log(1/\rho))\); with \(\rho=32/L\), \(n\le A_0m\) and the
  decrease of \((1+\log(v/32))/v\) for \(v>32\) this is the displayed bound. Checked.
- *Seed.* \(|I\cap U|\ge k-|F|\) since \(I\subseteq F\cup U\); \(S\subseteq I\) is Sidon and
  independent, \(|S|\le k\le m\). Checked.

## Independent pass: §2 Incidence lemma — paper, plus test

I re-derived every line; the points the task asked to press on:

- *List.* \(\sum_tr(t)^2\le b_0|S|+b_0(b_0-1)\) for sums and for differences (a pair of
  representations with \(x\ne y\) fixes a nonzero difference in \(S\)). At most
  \(b_*(1+b_*)m^2/H_0^2\) values of \(t\) reach the threshold in each case; one reflection per
  sum and two translations per difference give at most \(Jm^2/H_0^2\) maps, \(J=3b_*(1+b_*)\).
  The list is closed under inverses.
- *Set aside.* \(g(S)\cap g'(S)\) has at most one point for two translations or two
  reflections and at most two for a translation and a reflection. So at most
  \((Jm^2/H_0^2)^2=J^2m/h_0^4\) vertices lie in two images. For a remaining \(x\), two listed
  maps sending \(x\) into \(S\) would put \(x\) in the images of their (listed) inverses; so
  there is at most one. Thresholds computed on \(B_0\) remain valid on \(B\subseteq B_0\).
- *First discards.* Edges: \(e\). \(|x-a|\in D\) with the seed pair through \(a\): then
  \(x=2a-u\), and \(\sum\) of squared representation counts of \(2\cdot S-S\) is at most
  \(2m^2\), so at most \(m\sqrt{2b}<2m^{3/2}\) incidences. Otherwise \(\{x,a,u,w\}\) is an
  additive quadruple with four distinct points: edge-free (\(\le24Q_4\)), or containing an
  edge, necessarily \(xa_0\) with \(a_0\in S\); given \(x,a_0\) there are at most two
  quadruples (sum or ordered difference of the other two seed points is prescribed) and three
  choices of \(a\): \(\le6e\).
- *Comparisons.* \(x=y\): \(a+a'=2x\), \(\le2b\). \(a=a'\): \(x+y=2a\),
  \(\le b\sqrt{|S|+b}<4m^{3/2}\). Four distinct points: an additive quadruple whose pairs
  \(xa,\ ya'\) are not edges (discarded) and \(aa'\) is not an edge (independence). Edge-free:
  \(\le24Q_4\). Edge \(xy\): for an ordered \((x,y)\), three ordered \((a,a')\); \(\le6e\).
  Otherwise \(xa'\) or \(ya\) is an edge. I checked both cases of the unique isometry with
  \(g(x)=a',\ g(a)=y\): for \(x+y=a+a'\) it is the translation by \(a'-x\), for
  \(x+a'=y+a\) the reflection \(z\mapsto x+a'-z\). If \(g\) is unlisted, the completions
  \((y,a)\) of a fixed edge \(xa'\) number fewer than \(H_0\) of each type, because the
  representation count of \(a'-x\) as \(y-a\) (or of \(x+a'\) as \(y+a\)) is below the
  threshold; the edge \(ya\) is the same statement for the reversed comparison and \(g^{-1}\).
  Total \(<4H_0e\).
- *Symmetry and conclusion.* Each of the five kinds of bad comparison is invariant under
  reversal (the last because the list is inverse-closed), so discarded incidences number at
  most the bad ordered comparisons. A surviving comparison has \(g\) listed and
  \(g(x)=a'\in S\), so \(g=g_x\) and the partner \((g_x(a),g_x(x))\) is forced; hence
  multiplicity at most two, and distinct \(a\) at one \(x\) have distinct partner outsiders.
- *The sum.* Divided by \(m^{15/8}\) at \(m=2^{240}\): 48.4800 < 49 (\(R=100,135\)) and
  181.8000 < 183 (\(R=32\)); the leading term is \(4H_0e\le2.02\,h_0A_0m^{15/8}\). Exact.
- *Attempt to break it.* `second_incidence.py` runs the proof's procedure literally on 1,923
  small random instances with translated and reflected copies of parts of the seed planted
  among the outsiders, three kinds of graph (empty, random, conflict edges of quadruples) and
  thresholds 2–4, asserting each claim above and the conclusions (1,586 instances had a
  nonempty list; 345 repeated distances survived). No assertion failed. Test only.

## Independent pass: §3 Charging the second occurrence — paper

- \(|B_0|=\lceil(s+\varepsilon)\tau m\rceil\le b_*m\); vertices set aside
  \(J^2m/h_0^4<\varepsilon\tau m\) (ratios 0.657, 0.886, 0.677 for \(R=100,135,32\)); so more
  than \(s\tau m\) remain and \(B\) of size \(\lceil s\tau m\rceil\) exists. Exact.
- Mass of \(\nu\): \(|S|=k-|F|\ge(1-\tau)m-32A_0m^{7/8}\), so at least
  \(R-1-32A_0Rm^{-1/8}\ge R-1-10^{-5}\). Exact.
- Scores: over surviving incidences, \(\sum z\le Q+\sum_{\text{repeated}}v\), since a single
  occurrence costs \(z\le W\) and a double one \(2z=W+2v\). For fixed \(x\) the partners
  \(y=g_x(a)\) are distinct points of \(B\), so
  \(\sum_a v(1-\psi(u_y))\le c\,(b-\sum_{y\in B}\psi(u_y))\) (this bound is per outsider \(x\);
  the note's sentence is to be read that way), and \(\sum_a v\,\psi(u_y)\le
  \sum_{a\in S}v(u_a-u_x)\psi(g_x(u_a))\) by nonnegativity. Discarded incidences cost at most
  \(W(0)\) each.
- \(Q\): \(\sum_{d\ge1}W(Rd/M)\le M/(2R)\) (decreasing kernel, right endpoints), and
  \(\sum_{d\in D}W(Rd/M)=\tfrac12[(\tau m)^2\mathcal E_W(\nu)-|S|W(0)]\) by Sidon uniqueness.
  This is the displayed bound on \(2Q/(\tau^2M)\).
- Multiplying the count by \(2/(\tau m)^2\) I get exactly (1) with \(s'\) and right side
  \(R+2c(s')^2+R^2W(0)(m^{-1}+2D_0m^{-1/8})\). The left side decreases when \(s'\) is
  replaced by \(s\le s'\) (the bracket is at least \(W/2\ge0\)); the right side grows by at
  most \(2c(R/m)(2s+R/m)\). Total error at \(m=2^{240}\): 0.007098, 0.012936, 0.002715 for
  \(R=100,135,32\), all at most 14/1000. Exact. The \(R=135\) row uses most of the allowance.

## Independent pass: §4 Grid certificate — paper for the reduction, exact for the certificate

- \(W\) is affine on every grid interval (breakpoints \(0,\pm1/q,\pm H\)); \(\psi\) has
  breakpoints at multiples of \(1/2=12/q\). \(G=\beta q\,\mathrm{Id}+\frac{1-\beta}{H}T\) with
  \(T_{jk}=(1-|j-k|/(Hq))_+\), which is \(1/(Hq)\) times the overlap of two windows of \(Hq\)
  consecutive integers, so \(T\succeq0\) and \(G\succeq\beta q\,\mathrm{Id}\). Checked.
- Common rounding: index differences are the floor or ceiling of the scaled difference with
  the interpolation probabilities, so the expected grid energy is the energy (diagonal
  included); the expected grid score is at most the true one since \(z=\min(W,W/2+c)\) is
  concave in \(W\); \(\psi(t)\) is reproduced exactly. Checked.
- Subtracted term: \(v(y-t)\le V_{ij}\) because \(q|y-t|>|j-i|-1\) and \(W\) decreases. In the
  window \(|y-t|<H\), where \(v\ne0\), only one endpoint piece of \(\psi\circ g_x\) can be
  nonzero since \(R-9>2H\). For a rightward piece with peak \(a\) and \(r=j-\lfloor qa\rfloor\):
  \(y\ge a\) gives \(r\ge0\), and \(q(y-a)>r-2\); for a leftward piece with
  \(r=\lceil qa\rceil-j\) the same two facts hold. So the envelope is right. Checked.
- Completed square: \(u^TGu+2(Z-sh)^Tu=(u-a)^TG(u-a)-2sh^T(u-a)+2(Ga+Z)^Tu-a^TGa-2sh^Ta\);
  the first two terms are at least \(-s^2\|h\|^2/(\beta q)\), the third at least \(2Al\) when
  \(l>0\) and \(u\ge0\) has mass at least \(A\); \(h^Ta\le h^Ta^+\) is bounded by the largest
  correlation over all translations and both orientations, and \(\|h\|^2\le c^2\sum e_r^2\).
  Checked.
- **Certificate (exact).** `second_grid.py` has its own floating-point proposer (an active-set
  solve of the nonnegative quadratic program, then a few best-response rounds against the
  envelope position), rounds the charges to multiples of \(2^{-40}\), and evaluates
  \(l\), \(a^TGa\), the worst correlation over every translation and both orientations, and
  the final strict inequality with Python integers and `Fraction`s. Its fast exact evaluation
  is compared with a direct \(O(n^2)\) evaluation on random data and on the real witness at the
  tightest center (\(R=32\), node 12; equal as fractions), and the exact test rejects
  uniform charges, zero charges and the good charges scaled by 1.1 at the tightest center
  (`selftest`). Results:

  | \(R\) | Centers | Failures | Least margin | At node |
  |---|---:|---:|---:|---:|
  | 100 | 1,201 | 0 | 0.005651 | 12 |
  | 135 | 1,621 | 0 | 0.005642 | 12 |
  | 32 | 385 | 0 | 0.005725 | 12 |

  The margin is the certified lower bound minus \(R+2cs^2+14/1000\). My witnesses differ from
  the note's, so the margins differ from its 5/1000 and 4/1000; they are positive at every
  center, with the least at node 12 as the note reports.
- Size bound: \(|F\cup U|<k+(s+\varepsilon)\tau m\) and \(s+\varepsilon-1+R/m<35/4\)
  (\(8.7498+R/m\)). Exact.

## Independent pass: §5 Deletion and scope — paper and exact

- \((1-2\delta)+\delta(1+K\tau)=1-\tau-g\) identically for \(\delta=(\tau+g)/(1-K\tau)\); so
  with \(e_m+z_0<g\) the threshold of the deletion theorem is below \((1-\tau)m\le k\). The
  theorem is the original one and applies since \(|C|\le(1+K\tau)m<2m\) and \(0<\delta<1/2\).
- \(4p\log m=2(3240000R)^{1/3}(2\log m)^{4/3}m^{-1/3}\), so \(B_m\) is the normalized logarithm
  of (initial containers) × (recorded sets). Monotonicity ranges hold from \(\log m\ge120\).
- `second_constants.py` checks, for all six entries, \(0<\delta<1/2<u<1\), \(e_m+z_0<g\),
  \(B_m+P_m/m<z_0^2-10^{-14}\) with \(\log2<7/10\) (and it asserts \(2\cdot P\cdot7/10<1000\),
  the point the task says `check.py` leaves implicit), the Chebyshev and union-bound
  thresholds, and \((1-\tau)^2<(1-1/d)^2u\) for \(d=254,347,118\) (\(N\ge2^{480}\)) and
  \(221,290,103\) (\(N\ge2^{720}\)). With the note's \(g,z_0\) each \(d\) is the least integer
  that passes. Exact.
- Survivors: mean \((1-\delta)M>N+\eta N-1\), variance \(\le\delta M\le N\), so fewer than
  \(N\) survive with probability at most \(4/(\eta^2N)<1/4\). Trimming keeps Sidon subsets
  at most \(k-1<(1-\tau)m\le(1-\tau)\sqrt{N/u}\), since \(uM\le N\). Checked.
- Corollary: \(\delta\to\tau/(1-K\tau)=4/93\) at \(\tau=1/32\), and
  \((1-\tau)^2/(1-\delta)=(31/32)^2\cdot93/89\). Exact.

## Independent pass: Why the endpoint obstruction of `upper-smaller-k` §5 does not apply — paper

That proposition is about proofs of inequality (4) there, which comes from the counting
lemma \(\sum_{x\in B}(F_x-\dots)\le|B|(|B|-1)+Q\): every ordered pair of exceptional points
is charged one unit, which becomes \(s^2\) after scaling, and a distance may be covered any
number of times at the cost \(g(w)\). The present inequality (1) is a different one. By the
incidence lemma a surviving distance occurs at most twice and the second occurrences at one
outsider go to distinct partners, so a pair of outsiders is charged at most \(v\le c=13/1000\)
rather than 1; the pair term is \(2cs^2\), partly refunded by \(\psi\). The hypothesis of the
proposition (the unit pair charge) fails, so its bound \(s>23/2\) says nothing here. The
obstruction's test case, a uniform measure seen from the endpoint \(t=0\), is covered by the
exact certificate at center 0, which holds for all nonnegative measures of mass at least
\(A\) (margins 0.007432, 0.007078 and 0.010184 at center 0 for \(R=100,135,32\)).

## Independent pass: Remarks (none is a gap)

1. §1 states \(|F|\le32n/L\); the rules give \(15n/L\).
2. §2: the two Cauchy–Schwarz terms are far below their allowances (\(m\sqrt{2b}\le0.82m^{3/2}\)
   and \(b\sqrt{|S|+b}\le0.39m^{3/2}\) at \(b_*=1/3\)); everything except \(4H_0e\) is of lower
   order.
3. §3: "The first terms sum to at most \(c(b-\sum\psi)\)" is per outsider \(x\).
4. Tightest side conditions: the error allowance in (1) at \(R=135\) (0.01294 of 0.014) and
   the set-aside count at \(R=135\) (0.886 of \(\varepsilon\tau m\)).
5. What I did not do: re-derive the deletion theorem's §§2–3, the two initial covers, or read
   the Phal–Gemini paper; no Lean; no literature check beyond the repository (offline).
