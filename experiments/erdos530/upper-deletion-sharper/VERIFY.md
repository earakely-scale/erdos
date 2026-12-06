# Independent verification of upper-deletion-sharper/NOTES.md (t-a54ce1cfaa)

**Verdict.** Both claims of Theorem 1 hold:

- ℓ(N) < (24/25)√N for every N ≥ 2^1024, with the host inside [2N];
- limsup ℓ(N)/√N ≤ √(23/25) < 0.95916631. The side value √(31/32) and the §2 crossover brackets also hold.

I found no error that affects the bounds. Three margins are small but exact and positive:

- the §5 mean bound beats κ − 0.00013 by 3.29·10⁻⁷;
- the (12) error is 3.736·10⁻⁴ against the stated 4·10⁻⁴;
- the Lemma 4 grid certificate has a least margin of 0.00426 in my charges (0.0135 at the end centres before the cut).

These are paper proofs plus exact integer and rational certificates. Nothing here is Lean-checked.

I wrote `verify_sharper.py` without importing or reading `check.py`/`check_examples.py`; I only saw the first 60 lines of `check.py` before deciding not to read further. It runs from the repository root in about 50 s on 4 cores:

    python3 -B experiments/erdos530/upper-deletion-sharper/verify_sharper.py

Output: [K] kernel identities, [G] all 254,581 reflected grid cases, [X] cut-lemma replay, [F] §5 constants, [L] limits and [C] the §2 brackets, each "ok", then "all checks passed".

## What Theorem 1 actually uses

The 24/25 bound and the √(23/25) limit use these parts only:

- from §2: (3), (4), the bound P and the window estimate (5);
- §3: (7) and (8);
- §4: Lemma 4 and the terminal-width corollary;
- §5: the 2/25 outer row, the replay count, (11), the concentration and exact-size step, and the finite calculation.

Lemma 2, Lemma 3, (6) and the crossover corollary bear only on the side claim that the old inputs give 0.9866234378… They do not bear on Theorem 1. Section 6 shows how sharp the graph mean is. I checked all of these as well.

## Step by step

**§1, Lemma 2. Checked.**

- Witness bound |W| ≤ T + ν: a minimal deficient D ⊆ I has |B| = |D| − 1. Removing any a ∈ D keeps τ, which contradicts minimality. So I is matchable and |I| ≤ ν. This is the same crown exchange as upper-canonical-deletion §3.
- Two-stage thinning: E τ(G_{1−r}) ≥ T − r(2T − k). The accepted Lemma 3 (upper-deletion-constant §2) at rate q/(1−r) ≤ 1 gives an excess of q²(rk − r²T)/(1−r)². With r = min(δ, k/2T) this is at least q²rk/2.
- Matching argument: a P₃ (or triangle) has at most one edge in a fixed maximum matching. The chosen edge survives with its at most two matching partners deleted with probability at least q²δ². The partners are distinct, so the successes together with the surviving matching edges form a matching. This gives excess q²(δ²p − k).
- Case split, using p ≤ ν ≤ T: either excess ≥ q²δ²p/2 ≥ q²δ⁴p²/(16T), or r ≥ δ²p/(4T) (< δ), which gives q²δ⁴p²/(16T).
- Equality exactly when p = 0, i.e. maximum degree at most 1.

**§2. Checked.**

- Refinement constants against upper-canonical-deletion §1:
  - at most nL³/4 active quadruples and 2nL²/3 stored triples with 3 completions each, so Q₄ ≤ n(L³/4 + 2L²) ≤ nL³ for L ≥ 3;
  - |F| ≤ 32n/L;
  - terminal degree below L (rule 1).
- (3): pairs of representations of one difference are 3-APs or disjoint comparisons. Each quadruple gives 2 comparisons. 3-APs number at most Σ_b(1 + C(j_b,2)) ≤ |S| + Q₄, and the common sum fixes the midpoint. Total |S| + 3Q₄ ≤ 4AmL³.
- (4): √(2·401) < 28.4 and √(8·401) < 56.7, so 2(1 + 28.4√m L^{3/2}) + 1 and 1 + 56.7√m L^{3/2} are both ≤ 64√m L^{3/2}.
- P: e₄(U) ≤ Q₄ + 3A²m²L. The energy is at most 2A²m² + 4Am + 12e₄ ≤ 39A²m²L. Then √39·401^{3/2} ≈ 50150 < 2^16.
- (5): Cauchy–Schwarz on Σ w_v 1_{[v,v+D]} over a support of length at most M + D, with Σ_{d≥1}(D − d)_+ ≤ D²/2.
- Lemma 3:
  - weights 1 and 1/√2 give Σw = |U'| − (2 − √2)e;
  - one-edge quadruples: the random independent transversal contains the other pair with probability ≥ 1/4 (x, y are not matched to v, w or to each other), and holds ≤ 3J such pairs by (4), so at most 12J per edge;
  - after removal, each comparison spans two matching edges crossing the pairs, so partners determine the second pair and multiplicity is ≤ 2 with weight products 1/2;
  - all removals are o(m²) when L = o(m^{1/3}).
- Corollary (6): after removing a maximum P₃-packing the rest has maximum degree at most 1, and e ≤ τ. The algebra qu − q²t = qx + q(1−q)t and the factor 1/144 = (1/9)(1/16) are right.
- Crossover corollary: recomputed in [C].
  - The root is unique in (0.964, 0.965), since f′ > 0 there.
  - Both coefficient brackets hold at θ = 0 and θ = 1, using rational bounds on √2.
  - Maximization paragraph: d/dt[(at − λ)²/t] = a² − λ²/t² ∈ [0, a²]. The slope below the crossover is q(96(1−q) − 1) − c(96a − 1)²/96 > 0, the slope above it is −q² + O(c), and the value at λ = b/95 is the displayed equation.

**§3, distance packing (7). Checked.**

- Two distinct images g₁(S), g₂(S) meet in at most J points: a translate gives a difference count, a reflection gives an ordered sum count.
- Cauchy–Schwarz on mark multiplicities: bh² ≤ |B|h + |B|bJ and |B|J ≤ h²/2 give b ≤ 2|B|/H.
- The inverse-closed list has at most 4|B|/H maps, so at most 8|B|²J/H² outsiders lie in two listed images. Each carries at most |S| incidences.
- Every incidence whose distance lies in D(S) is a 3-AP (O(P)), an edge-free quadruple (O(Q₄)), or has an outsider–seed edge with ≤ 3J completions.
- For comparisons, the crossed-edge isometry is determined by its sign and the first image, and an unlisted map has fewer than H preimages in B. This gives 2·2·2·H·E ≤ 8HE.
- Survivors: the unique listed map at x fixes the partner in both crossing cases (for ya through the inverse). So each incidence has at most one equal-distance partner.
- The constants 100, 300, 48, 8 are generous for 24 orderings per 4-set and 6 per progression, charging both incidences.

**(8). Checked.** Σ_{d≥1} W(Rd/M) ≤ M/(2R) because W decreases on (0, ∞) with ∫₀^∞ W = 1/2. Seed differences cost at most 2V·W(0) beyond multiplicity one, and the diagonal costs |S|·W(0).

**§4, Lemma 4. Checked by my own certificate ([K], [G], [X]).**

- [K] checks the kernel identities exactly:
  - W(d/12) = ((72 − |d|)_+ + 1728[d = 0])/576 from the definitions of T_h;
  - W is linear on mesh cells, so randomized rounding with a common shift is exact in expectation for both terms of (9);
  - Σ_d w_d = 12;
  - 576G = 1728I + BBᵀ with B the length-72 window incidences, so G is PSD;
  - the integer convolution matches the direct sum.
- Charge inequality: (v′ − c)ᵀG(v′ − c) ≥ 0 together with (Gc)_j + (25/4)w_{j−i} ≥ 1 gives (9) whenever cᵀGc ≤ n/12 − 2 − 1/50. Note that 1/50 + 2 − R + 2Rx is what the corollary needs.
- Exact form used in [G]: with c = C/Q, Q = 12·2^18, the checks are 4(gC)_j + 25Q·g_{j−i} ≥ 2304Q and 300·Cᵀ(gC) ≤ 576Q²(25n − 606), in Python integers.
- My charges: a projected-gradient solve of min ½cᵀGc − bᵀc, c ≥ 0 (G has spectrum in [3, 12]), rounded up and repaired upward.
- Blocks of centres use g at the farther endpoint, with the spike only for singletons. The tent is quasi-concave in i, so its minimum over a block is at an endpoint.
- Coverage: reflect so that a = i ≤ b = n − i.
  - Every (a, b) with b ≤ 719 and n ≥ 150: 253,860 cases in 21,127 blocks, n = 150…1440.
  - Every (a, 720), a = 0…720: 721 cases.
- Cut lemma, my version: if c = 1/12 on [m − 70, m + 71], inserting r nodes of charge 1/12 after m leaves every old potential unchanged and gives each new node potential 12·(1/12) = 1. The energy and the budget both grow by r/12, and the local term only helps.
  - Each (a, 720) charge vector has such a plateau at the midpoint of its 720-arm, and (720, 720) has one in both arms. So every (a, b) with b ≥ 720 (and a ≥ 720) follows.
  - [X] stretches 8 cut cases by r ∈ {1, 5, 72, 143, 1000} per cut and recertifies all 40 vectors from scratch.
  - NOTES additionally asks the local score to vanish near the cut. That is not needed.
- Least margins: 0.00426 (n = 257, a block) and 0.0126 for cut cases. A per-centre float optimum gives about 0.0135 at i = 0, which is the binding case. My case count, 254,581, equals the one in NOTES.

**Terminal-width corollary. Checked.**

- R = ⌈12/λ⌉/12 gives 1/λ ≤ R ≤ 1/λ + 1/12, and R ≥ 25/2 since λ ≤ 2/25.
- R|B|/m ≥ s, so the left side of (8) is at least the average of (9). That gives 2Rx − R + 2.02 ≥ R + 1/50 − λ/6 > R, since λ/6 ≤ 1/75.
- The exponents 59/32, 31/16 and so on are right for H ~ m^{7/8}, L ~ m^{1/16}, J ~ m^{19/32}.
- The x = 1 endpoint is right.

**§5. Checked ([F], [L]).**

- Outer row: upper-large-deficit, the τ = 2/25 row with s = 2400. Containers have size ≤ (1 + 2·2400·2/25)m = 385m ≤ 401m. The fingerprint rate (324 log M/(rτm))^{1/3} with r = 10⁻⁴ equals the stated p₀ = (3240000 log M/(σm))^{1/3}. The count is M^{⌊2p₀m⌋+1}.
- Replay: F determines the run, because a yes query P ⊆ F and a no query P ⊄ I ⊇ F. The subset count Σ_{k≤βn} C(n,k) ≤ exp(βn(1 + log 1/β)) with β = 32/L.
- (11): the uncorrected graph mean gives q(x + δt) ≤ q(1 + (sδ − 1)(1 − x)).
- Limit: at σ = 1/s, B(κ − d) = κ − (1 − q)d. At σ = 1/32 the positive part vanishes for q > 23/25.
- Concentration: upper-deletion-constant Lemma 4 with a = 2 and z ≤ 4δ, giving exp(−z²m/(8δ)). The exact-size mode is right, and M = ⌊N/q⌋ ≥ N gives m ≥ 2^512.
- Finite calculation, all exact in [F]:
  - L ≥ 2^46, L² ≤ m, f ≥ 32A/L;
  - x ≤ 1 + 10⁻⁶;
  - the R range [25/2, 1000];
  - |B| ≤ 14m/R;
  - packing 28·m₀J₀ ≤ H₀²;
  - (12) = 3.736·10⁻⁴ < 4·10⁻⁴ < 1/50 − 2(σ/12 + 1000f) = 0.006666;
  - the seven y-exponents;
  - u < 2 in every branch;
  - the mean 0.9198696713 < κ − 0.00013;
  - z = 10⁻⁴;
  - log 2 < 0.7, via e^{0.7} > 2;
  - p₀³ < 2^{−474};
  - total normalized log 5.416·10⁻⁹ < 6·10⁻⁹ < z²/(8δ) = 1.532·10⁻⁸;
  - κ/√q = 24/25.

**§6, Proposition 5. Checked.**

- With v ≤ M < 2v the doubled residues form a cyclic interval of length M − v. Translating by one moves j by at most 1, and the average is k(M − v)/v.
- Every additive quadruple of C is a rectangle on two doubled residues (cyclic Sidon with repeated summands).
- Rules 1–3 never fire. Rule 4 queries fibre pairs, which get the answer no, while b − 1 ≥ L². Rule 5 stays below threshold.
- The result is a matching of j − L² edges with α = k + L² and |U| = k + j, so (x, u) → (a, 1/a). At a = 1/√2, x + (√2 − 1)t = 1.

## Remarks (no effect on the bounds)

1. Line 16's "slope 23/2" refers to u = x + t ≤ 1 + (s − 1)(1 − x). The task text's 25/2 is the slope of t. They are consistent.
2. Several constants have little room (above). They are verified exactly, so this is not a gap, but any later change to A, L or q should rerun [F].
3. Lemma 3 and (7) state the removal constants loosely ("24 orderings", "6 per progression"). I checked that the totals fit the stated allowances. Only the o(m²) or explicit totals matter.
