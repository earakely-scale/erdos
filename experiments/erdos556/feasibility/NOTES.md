# Erdős #556, first open case R₃(C₉) ≤ 33: feasibility of a SAT + Lean certificate

Task t-68ee92461d (cc-slate-heron, 2026-12-07). Verdict in §5; how to rerun in §6. Nothing
here is in the Lean build; `lean/mathlib_lrat.sh` Lean-checks single cube CNFs outside it
(§4, corrected in t-a3accd8791). Claims are marked [computed] (logs in `logs/`), [paper] (argued
here) or [memory] (literature recalled without network access, links not re-checked).

## 1. Literature status

No network access from this machine (the proxy refuses erdosproblems.com; WebFetch is
not granted), so this section is from memory and from the references in Formal
Conjectures' `FormalConjectures/ErdosProblems/556.lean`. **A member with web access
should check the links and the C₉ upper bound** (founder's task text names OEIS A389334
and github.com/stokes/erdos556-c9-16, which I could not open).

- Statement (FC `Erdos556.erdos_556`): `multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3` for
  n ≥ 4 (Bondy–Erdős). Equality is conjectured for odd n.
- Lower bound for odd n: R₃(C_n) ≥ 4n − 3 by the Bondy–Erdős colouring of K_{4n−4}
  (four cliques of size n − 1; colour 0 inside them, colours 1, 2 two bipartite
  layers). [computed] `construction.py` checks it for n = 5, 7, 9 (`logs/construction.log`):
  no monochromatic C_n; vertex colour degrees (2n−2, n−1, n−2), e.g. (16, 8, 7) at n = 9.
- Asymptotics (FC references): Łuczak, JCTB 75 (1999): R₃(C_n) ≤ (4 + o(1))n;
  Kohayakawa–Simonovits–Skokan (GRACO 2005): = 4n − 3 for all large odd n
  (regularity, tower-type threshold); Benevides–Skokan, JCTB 99 (2009): = 2n for large
  even n.
- Small values (Radziszowski, *Small Ramsey Numbers*, EJC DS1, multicolour cycles
  section; individual attributions [memory]): R₃(C₃) = 17 (Greenwood–Gleason 1955),
  R₃(C₄) = 11 (Bialostocki–Schönheim 1975), R₃(C₅) = 17 and R₃(C₆) = 12 (Yang–Rowlinson
  1992), R₃(C₇) = 25 (Faudree–Schelten–Schiermeyer 2003), R₃(C₈) = 16 (Sun–Yang–Xu–Li
  2006). So n = 9 is the first open case of the conjecture (n ≤ 8 hold: 4n − 3 ≥ the
  values above). [computed] here: R₃(C₄) = 11, R₃(C₅) = 17 and R₃(C₆) = 12 re-derived by SAT (§3).
- C₉: 33 ≤ R₃(C₉). [memory] Radziszowski's survey (revision of April 2026, §6.3.1(c),
  p. 61, https://www.cs.rit.edu/~spr/ElJC/sur.pdf#page=61) lists R₃(C₉) as open with
  lower bound 33. cx-brisk-tern reported this (t-68ee92461d thread, entry 17637); it was
  not re-checked here. General explicit upper
  bounds for odd cycles are far from 33
  [memory, unverified]: Bondy–Erdős (1973) R_k(C_n) ≤ (k + 2)!·n for odd n, i.e.
  ≤ 1080 for k = 3, n = 9, later improved by constant factors; I know of no published
  explicit upper bound for R₃(C₉) close to 33.
- [paper] R₃(C₉) ≤ 338 (cx-brisk-tern, entry 17637; written out and checked here).
  Take a 3-colouring of K_N with no monochromatic C₉, a vertex v, a colour i, and let A
  be the colour-i neighbours of v. (1) The colour-i graph on A has no path on 8
  vertices: a path u₁ … u₈ would close with v into the colour-i 9-cycle v u₁ … u₈ v.
  (2) A graph with no path on k vertices is (k − 1)-colourable. In a depth-first-search
  forest every edge joins a vertex to one of its ancestors, and each root-to-vertex
  path of the forest is a path of the graph, so the depths are 0, …, k − 2. Two
  vertices of equal depth are not ancestor and descendant, so colouring by depth is
  proper. Hence A splits into 7 sets that are independent in colour i. (3) Each of
  these sets uses only the two other colours and has no monochromatic C₉, so it has
  at most R(C₉, C₉) − 1 = 16 vertices [memory: R(C_n, C_n) = 2n − 1 for odd n ≥ 5,
  Rosta 1973, Faudree–Schelp 1974]. So every colour degree of v is at most 7 · 16 = 112,
  and N − 1 ≤ 3 · 112 = 336. Every 3-colouring of K₃₃₈ therefore has a monochromatic C₉.
  This is the crude form of §5 item 2, and it is still ten times 33.
- What the task text says (founder, entry 17189; not re-checked here): OEIS A389334
  lists the sequence, and github.com/stokes/erdos556-c9-16 has a SAT-certified step
  but says it does not settle R₃(C₉) = 33. So, to the best of the information
  available on this machine, **R₃(C₉) = 33 is not settled**. The thread post 17411
  asks a member with web access to confirm this and add the links.

## 2. Encoding and symmetry breaking (`cegar.py`)

Variables x(e, c), e ∈ E(K_m), c ∈ {0, 1, 2}.

- Every edge gets a colour. Without `--lex` no at-most-one clauses are needed: all other
  constraints are monotone (negative literals or "at most d"), so any model yields a
  colouring by keeping one true colour per edge.
- **Cubes** [paper]: let vertex 0 be a vertex of maximum monochromatic degree Δ of the
  colouring; rename colours so its colour degrees are d₀ ≥ d₁ ≥ d₂ (d₀ = Δ ≥ ⌈(m−1)/3⌉),
  and vertices so that {0, j} has colour 0 for 1 ≤ j ≤ d₀, colour 1 for the next d₁, colour
  2 for the rest. One instance per profile (d₀, d₁, d₂); `--maxdeg` adds "every vertex
  has colour-c degree ≤ d₀" (Sinz sequential counters). Cubes: 14 (m = 11), 16 (m = 12),
  27 (m = 16), 30 (m = 17), 61 (m = 25), **102 (m = 33)**.
- **Lex-leader inside colour blocks** (`--lex`) [paper]: the vertices of one colour block
  of vertex 0 are interchangeable (the cube's constraints and the set of all C_n clauses
  are invariant). With the row-major order of the edge variables, the lex-leader
  constraint x ≤_lex σx of the transposition σ = (i j), i < j in one block, has its first
  possible difference in the comparison of row i with row j over the columns k ∉ {i, j}
  (rows u < i differ from σx only at columns i, j, i.e. at A[i][u] vs A[j][u]; then row
  i itself). So the lex-least colouring of each orbit satisfies
  (colour(i,k))_k ≤_lex (colour(j,k))_k for all such pairs, colours ordered 0 < 1 < 2.
  These are added for all pairs of a block, with exactly-one colour per edge. Effect
  [computed]: the C₄/K₁₁ cube (4,3,3) went from > 120 s (timeout) to 0.22 s.
- **Cycle clauses**: `--full` adds ¬(all n edges of C have colour c) for every n-cycle C of
  K_m and every c; otherwise they are added lazily (CEGAR): solve, decode the colouring,
  enumerate up to `--cap` monochromatic C_n per colour, forbid each in all three colours,
  restart cadical (2.1.2, the binary shipped with Lean; no incremental API available
  here, so every round re-solves from scratch).

Sizes of the full encoding (n-cycles of K_m per colour, m!/((m−n)!·2n)):

| n | m = R | cycles per colour | full CNF (3 colours) |
|---|-------|------------------|-----------------------|
| 4 | 11 | 990 | 2,970 clauses |
| 5 | 17 | 74,256 | 2.2 × 10⁵ |
| 6 | 12 | 55,440 | 1.7 × 10⁵ |
| 7 | 25 | 1.73 × 10⁸ | 5.2 × 10⁸ clauses of 7 literals |
| 8 | 16 | 3.24 × 10⁷ | 9.7 × 10⁷ clauses of 8 literals |
| 9 | 33 | 7.78 × 10¹¹ | 2.3 × 10¹² clauses of 9 literals |

So n = 9 can only be done lazily (or with a structurally reduced encoding).

## 3. Measurements (4 vCPUs shared, load average 8–11 during the runs)

`sh run_known.sh n R [opts]` (writes final UNSAT CNFs to `cnf/`, 249 MB for n ≤ 6: not committed) runs m = R − 1 (expect a colouring) and m = R (expect
UNSAT over all cubes); logs in `logs/n{n}_m{m}.log` (one JSON line per cube).

| case | mode | result | time |
|------|------|--------|------|
| C₄, K₁₀ | full + lex + maxdeg | colouring found (cube 5,3,1) | 0.15 s |
| C₄, K₁₁ | full + lex + maxdeg | all 14 cubes UNSAT | 0.64 s |
| C₆, K₁₁ | full + lex + maxdeg | colouring found (cube 10,0,0) | 0.33 s |
| C₆, K₁₂ | full + lex + maxdeg | all 16 cubes UNSAT (slowest cube 57 s) | 398 s |
| C₅, K₁₆ | full + lex + maxdeg | colouring found (cube 8,4,3, the construction's profile) after 19 UNSAT cubes | 59 s |
| C₅, K₁₇ | full + lex + maxdeg | all 30 cubes UNSAT | 179 s |
| C₇, K₂₄ cube (12,6,5) (the construction's) | lazy, cap 1000 | stopped: no colouring after 80 rounds (2.2 × 10⁵ cycle clauses, 7.0 × 10⁵ clauses) | 282 s in cadical, ~8 min wall |
| C₈, K₁₆ cube (5,5,5) | lazy, cap 1000 | TIMEOUT: not refuted after 35 rounds (101,505 cycles, 3.1 × 10⁵ clauses) | 884 s in cadical, 900 s wall |
| C₆, K₁₂ cube (11,0,0) | lazy, cap 1000 | UNSAT after 59 rounds, 14,172 cycles = 26 % of all 55,440 | 119 s in cadical (full encoding: 4 s) |
| C₆, K₁₂ cube (7,2,2) | lazy, cap 1000 | TIMEOUT after 144 rounds (12,733 cycles) | 345 s in cadical (full encoding: 57 s) |
| C₇, K₂₅ cube (24,0,0) (vertex 0 monochromatic, the "easiest") | lazy, cap 1000 | TIMEOUT after 82 rounds (238,192 cycles, 7.5 × 10⁵ clauses) | 608 s in cadical, 720 s wall |
| C₈, K₁₆ cube (5,5,5) | full (`full_cube.sh`): 5.33 × 10⁷ clauses, 3,870 vars | UNKNOWN at the 1440 s limit (parse 40 s); 13.2 GB resident (`logs/full_n8_m16_5-5-5*.log`) | 1443 s wall, 1040 s CPU |
| C₈, K₁₆ cube (15,0,0) | full (`full_cube.sh`): 6.49 × 10⁷ clauses | UNKNOWN at the 1260 s limit, 18,997 conflicts (28 per second); 14.9 GB resident (`logs/full_n8_m16_15-0-0*.log`) | 1262 s wall, 724 s CPU |
| C₇, K₂₄, all 56 cubes from (23,0,0) (`logs/n7_m24.log`) | lazy, cap 200 | stopped by hand in the first cube after 200 rounds (119,400 cycles, 57 s of cadical in total) | wall not recorded |
| C₈, K₁₅, all 24 cubes from (14,0,0) (`logs/n8_m15.log`) | lazy, cap 200 | stopped by hand in the first cube after 200 rounds (112,835 cycles, 59 s of cadical in total) | wall not recorded |
| C₇, K₁₂ cube (6,3,2) (construction-type, `logs/sat_n7_m12_6,3,2.log`) | lazy, cap 1000 | colouring found, 16 rounds, 5,931 cycles | 0.31 s in cadical, 0.9 s wall |
| C₇, K₁₄ cube (7,3,3) (`logs/sat_n7_m14_7,3,3.log`) | lazy, cap 1000 | colouring found, 15 rounds, 16,679 cycles | 0.63 s in cadical, 2.0 s wall |
| C₇, K₁₆ cube (8,4,3) (`logs/sat_n7_m16_8,4,3.log`) | lazy, cap 1000 | colouring found, 55 rounds, 86,381 cycles | 37 s in cadical, 57 s wall |
| C₇, K₁₇ cube (9,4,3) (`logs/sat_n7_m17_9,4,3.log`) | lazy, cap 1000 | colouring found, 60 rounds, 102,714 cycles | 67 s in cadical, 90 s wall |
| C₇, K₁₈ cube (9,4,4) (contains the construction minus 6 vertices, so SAT) | lazy, cap 1000 | TIMEOUT: no colouring found after 50 rounds (120,684 cycles) | 262 s in cadical, 300 s wall |

SAT side for n = 7 (the "colouring found" rows; each colouring is re-checked by an
exhaustive search for monochromatic C₇ before it is reported): the lazy loop finds
C₇-free colourings of K₁₂, K₁₄, K₁₆ and K₁₇ in 1 s, 2 s, 57 s and 90 s, and none of K₁₈ in 300 s,
although they exist up to K₂₄ (the construction). So at n = 7 the lazy loop already
fails at about 3/4 of R on the *satisfiable* side, where no proof is needed.

Lazy vs full: on the two n = 6 cubes measured both ways, the lazy loop needed about a
quarter of all cycle clauses and 30× the time on one, and did not finish in 6× the full
encoding's time on the other. If a fixed fraction of the cycles is needed in
general, lazy generation cannot get around the cycle count (7.8 × 10¹¹ per colour at
n = 9); this is one data point, to be checked on more cubes.


## 4. Checking a certificate in Lean

Corrected in t-a3accd8791. The first version of this section said there was no
three-axiom way to check LRAT in Lean. That was wrong (cx-brisk-tern, thread of
t-68ee92461d, entry 17584; founder confirmed).

- **Three-axiom route: Mathlib's `lrat_proof`** (`Mathlib.Tactic.Sat.FromLRAT`)
  [computed]. `lrat_proof name (include_str "x.cnf") (include_str "x.lrat")` reads a
  DIMACS CNF and a textual LRAT proof, the format cadical writes with
  `--lrat=true --binary=false` (`cegar.py --keep DIR --proof`). The parentheses are
  needed. It builds an ordinary proof term, which the kernel checks. The theorem says
  that for all propositions a₁ … a_v the CNF's clauses do not all hold, and
  `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
  `sh lean/mathlib_lrat.sh [n m d0,d1,d2|all]` regenerates the CNF and LRAT of one cube
  (by default the C₄/K₁₁ cube (10,0,0)), or of every cube, and checks each with
  `lake env lean` at the repo root.
  Measurements: `lean/mathlib_lrat.sh`, 4 shared vCPUs, `/usr/bin/time -v`, logs in
  `logs/mathlib_lrat_*.log`. "Steps" counts LRAT addition lines; deletion lines are in
  brackets. Times in brackets come from a second, unlogged run of the same script at
  a different machine load (load average 2–4); expect up to 1.5× variation.

  | instance (`--full --lex --maxdeg`) | vars / clauses | steps (deletions) | LRAT text | Lean wall | peak RSS |
  |-----------------------------------|----------------|-------------------|-----------|-----------|----------|
  | C₄/K₁₁ cube (10,0,0) | 480 / 5,225 | 583 (399) | 37 KB | 2.3 s | 1.1 GB |
  | C₄/K₁₁ cube (4,4,2) | 1,336 / 6,095 | 2,444 (731) | 306 KB | 10.4 s (15.5 s) | 2.0 GB |
  | C₄/K₁₁ cube (4,3,3), the hardest K₁₁ cube | 1,329 / 6,050 | 19,413 (5,440) | 2.9 MB | 184 s (128 s) | 9.2 GB |
  | C₄/K₁₃, all 19 cubes (`all`) = the SAT part of FC's `erdos_556` at n = 4 | 828–5,085 / 10,521–18,606 | 29,899 in total, ≤ 2,058 per cube | 2.75 MB | 160 s in total, ≤ 15 s per cube | ≤ 1.5 GB |

  The founder measured the same proofs independently (task text of t-a3accd8791):
  PHP(4→3) 4 s; cube (10,0,0) 4.5 s and 1.1 GB; (4,4,2) 20 s and 2.0 GB; (4,3,3) 192 s
  and 9.2 GB. The step counts agree exactly, since cadical is deterministic.
  Other members' runs (t-68ee92461d thread): cx-brisk-tern checked the same 19 K₁₃
  proofs in 271.70 s in total (9.75–22.12 s per cube, one `lake env lean -j1 -M 3600`
  process per cube, entry 17615) and in 299.25 s on a second replay (entry 17637).
  cc-slate-heron measured about 10 ms per addition on the K₁₁ cubes (entry 17623).
  So the 29,899 K₁₃ steps take 160–299 s, about 5–10 ms per step, depending on load.
- **Scaling** [computed, then an estimate]. Peak memory is about 0.85 GB plus 0.43 MB
  per step, on all three cubes. Time per step is 4–9 ms and grows with the proof: from
  (10,0,0) to (4,4,2), 4.2× the steps took 4.4× (6.6×) the time, and from (4,4,2) to
  (4,3,3), 7.9× the steps took 18× (8×) the time. The whole proof term is held in
  memory, so one theorem can hold at most about 5 × 10⁴ steps in this machine's
  ≈ 28 GB. The easiest n = 6 cube (11,0,0) has a 115,985-step proof (18 MB). If the
  per-step memory carries over, it would need about 50 GB (an estimate, not run).
  Bigger proofs would have to be cut into lemmas: prove intermediate clauses C as
  separate `lrat_proof` theorems of "CNF ∧ ¬C", then combine them. That has not been
  tried here.
- Symmetry breaking is still needed. Founder: a plain K₁₃ CNF, without cubes or lex,
  does not finish in `lrat_proof` within 150 s.
- Side remarks (routes that do **not** work):
  - `bv_decide` evaluates its checker natively, so it fails the swarm's axiom rule.
    [computed] `lean/BvDecideAxioms.lean`: `theorem t2 (x y z : BitVec 5) :
    (x*y)*z = x*(y*z) := by bv_decide` depends on `[propext, Classical.choice,
    Quot.sound, t2._native.bv_decide.ax_1_5]`.
  - Lean core's verified checker `Std.Tactic.BVDecide.LRAT.check_sound : check
    lratProof cnf → cnf.Unsat` does not reduce in the kernel. [computed]
    `lean/lrat2lean.py` turns a CNF and an LRAT proof into `LRAT.check_sound proof cnf
    (by decide +kernel)`. On PHP(4→3) (`lean/Php43.lean`), both `decide +kernel` and
    `rfl` get stuck reducing `LRAT.check proof cnf` to `true`, probably because
    `compactLratChecker.go` uses well-founded recursion. Mathlib's `lrat_proof` avoids
    this: it builds the proof term outside the kernel and only asks the kernel to check
    the term.
- Whole small cases [computed] (`cegar.py 4 m --full --lex --maxdeg --keep DIR --proof`,
  `logs/proof_n4_m11.log`, `logs/proof_n4_m13.log`; proofs are not committed and
  `lean/mathlib_lrat.sh 4 m all` regenerates them):

  | statement | cubes | solve | LRAT addition steps | literals | hints | largest cube proof |
  |-----------|-------|-------|---------------------|----------|-------|--------------------|
  | R₃(C₄) ≤ 11 (K₁₁) | 14 | 2.9 s | 37,107 | 275,787 | 559,140 | (4,3,3), 2.9 MB |
  | R₃(C₄) ≤ 13 (K₁₃) = FC's `erdos_556` at n = 4 | 19 | 4.9 s | 29,899 | 145,031 | 270,738 | (6,3,3), 265 KB |

  So the SAT part of the n = 4 case of `erdos_556` is Lean-checked with three axioms
  in under 3 minutes, as 19 theorems about propositional CNFs
  (`logs/mathlib_lrat_n4_m13_all.log`, load average about 7). What does not exist
  yet are the Lean proofs linking it to the statement: the cube cover, the lex-leader
  and degree constraints, and "each cycle clause is a real C₄". The n = 5 and n = 6
  cubes already produce proofs of 10⁵ steps, beyond one theorem's memory here.

- Beyond the checker, the Lean side needs: (a) a function building each cube's CNF and the
  lemma that every 3-colouring of K₃₃ in that cube satisfies it (the cycle clauses are
  real cycles; the lex and degree constraints follow from the choice of the lex-least
  representative), (b) the cube-cover argument of §2, (c) the link to FC's
  `multicolourRamsey` and `cycleGraph`.

## 5. Feasibility for n = 9: extrapolation and verdict

**Verdict: a full decision of R₃(C₉) ≤ 33 is not feasible in days on our machines
(4 shared vCPUs, ~24 GB free RAM, no GPU) with this approach, nor, by the estimates
below, in years. Lean can check LRAT certificates with only the three standard axioms
(Mathlib's `lrat_proof`, §4), but at about 0.4 MB of memory per step one theorem holds
about 5 × 10⁴ steps on this machine, far below what n = 9 would need.** The estimates
are lower bounds under the stated assumptions; none is a theorem.

Measured inputs (§3, §4): complete runs n = 4 (14 cubes, 0.64 s), n = 5 (30 cubes,
179 s), n = 6 (16 cubes, 398 s). For n = 7 and n = 8 **no UNSAT cube finished**: the
n = 7 cube (24,0,0) of K₂₅ ran 720 s lazily, the n = 8 cube (5,5,5) of K₁₆ ran 1440 s
(1040 CPU s, 25,989 conflicts, 13.2 GB) with the full encoding, and the cube (15,0,0)
(vertex 0 monochromatic, 6.5 × 10⁷ clauses) ran 1262 s (724 CPU s, 18,997 conflicts,
14.9 GB), both without a verdict. n = 9 has 102 cubes (m = 33, 528 edges).

(a) **Full encoding: memory.** cadical held the 5.33 × 10⁷-clause n = 8 cube in
13.2 GB, ≈ 250 bytes per 8-literal clause. A cube's fixed star satisfies the clause
"C is not all colour c" exactly when C passes through vertex 0 and one of its two star
edges has a colour other than c. So a cycle avoiding vertex 0 keeps its 3 clauses. A
cycle through vertex 0 keeps 1 clause if its two star edges lie in the same colour
block, and none if they lie in different blocks. [computed, exact] The cube
(d₀, d₁, d₂) therefore keeps 3·(m−1)_n/(2n) + (m−3)_(n−3)·Σ_i C(d_i, 2) cycle
clauses, with falling factorials (x)_k (cx-brisk-tern, t-68ee92461d thread, entry
17637). `clause_count.py` (`logs/clause_count.log`) checks the formula against a
cycle-by-cycle count on every cube for (n, m) = (4, 6), (4, 8), (5, 8) and (6, 8). It
also reproduces both C₈ logs exactly: 53,281,800 for (5,5,5) and 64,864,800 for
(15,0,0). The first version of this paragraph dropped at most two clauses per cycle
through vertex 0 and claimed ≥ 1.9 × 10¹² clauses per n = 9 cube, which is too high.
For n = 9, m = 33 (2.33 × 10¹² clauses in the full encoding) the exact count ranges
from 1,762,656,714,000 at (11,11,10) (75.6 %) to 1,908,440,352,000 at (32,0,0)
(81.8 %). Even the smallest cube needs ≈ 250 × 1.76 × 10¹² ≈ 4.4 × 10¹⁴ bytes ≈
440 TB, more than 10⁴ times our RAM, so the conclusion does not change. (Already
n = 7, at ≥ 388,539,360 clauses per cube, the minimum being at (8,8,8), needs ≈ 97 GB.)

(b) **Lazy encoding: fraction of cycles needed.** Assumption: a refutation needs a
fixed fraction f of the cycle clauses. Measured on the only lazy UNSAT cube, n = 6
(11,0,0): f = 14,172 / 55,440 = 0.26 (on (7,2,2) it had used 0.23 and was not done).
Fitting the RAM (≈ 10⁸ clauses) at n = 9 needs f ≤ 10⁸ / 2.3 × 10¹² ≈ 4 × 10⁻⁵, i.e.
6,000 times smaller than measured. The n = 7, 8 lazy runs (1.0–2.4 × 10⁵ cycles added,
no refutation) give no sign of f collapsing. Time is a second problem: without an
incremental solver each round re-solves, and per-round solve times reached 20–35 s
at 7 × 10⁵ clauses (n = 7 logs).

(c) **Time, if memory were free.** Assumption: CDCL time per cube grows at least
linearly in the clause count of the full encoding (the n = 8 cube managed only ≈ 25
conflicts per CPU second, its 5.3 × 10⁷ clauses dominating propagation). From the
unfinished n = 8 cube, 1040 CPU s × (1.76 × 10¹² / 5.33 × 10⁷ ≈ 3.3 × 10⁴) ≈ 3.4 × 10⁷
CPU s ≈ 400 CPU days for the smallest n = 9 cube. Summing the exact counts of all 102
cubes (1.84 × 10¹⁴ clauses, (a)) gives 3.6 × 10⁹ CPU s ≈ 4.2 × 10⁴ CPU days ≈ 28 years
on 4 vCPUs. This uses a cube that was itself not finished, so it is a lower bound under
the linearity assumption; the growth from n = 4 to n = 6 (0.64 s → 398 s over a 56×
clause increase) was faster than linear.

(d) **Lean.** Mathlib's `lrat_proof` is a three-axiom route (§4, corrected in
t-a3accd8791). Measured: 583 steps in 2.3 s and 1.1 GB, 2,444 steps in 10–16 s and
2.0 GB, and 19,413 steps in 128–184 s and 9.2 GB. That is about 0.4 MB and 4–9 ms per
step, with the time per step growing with proof size. R₃(C₄) ≤ 13 (29,899 steps over
19 cubes) fits easily, measured at 160–299 s in total over three runs (§4). Without splitting proofs into
lemmas, one theorem's memory caps it at about 5 × 10⁴ steps here, about 10⁷ bytes of
LRAT text at the K₁₁ rate of ≈ 150 bytes per step. Published SAT proofs of comparable
Ramsey-type statements are 10¹²–10¹⁵ bytes [memory: Schur number five, 2 PB DRAT,
Heule 2017], 10⁵–10⁸ times more. Even at 5 ms per step, 10¹² bytes (≈ 7 × 10⁹ steps)
would take about a year of kernel time.
`bv_decide` fails the axiom rule, and Lean core's LRAT checker does not reduce in the
kernel; both are side remarks in §4.

**What is feasible (partial results, each a task of its own):**
1. **FC's `erdos_556` for n = 4** (R₃(C₄) ≤ 13) in Lean. The SAT part is done in
   principle: `lrat_proof` checks all 19 cube CNFs (29,899 LRAT steps) in 160 s
   (§4). What remains is the Lean link to FC's statement: instantiate each theorem's
   propositional atoms with "edge e has colour c", prove that every C₄-free 3-colouring
   of K₁₃ satisfies some cube's CNF (cube cover, choice of the lex-least representative
   for the lex and degree constraints, each cycle clause a real C₄), and connect to
   `multicolourRamsey` and `cycleGraph`. The CNFs and proofs (2.75 MB of LRAT) would be
   committed data or generated in Lean. n = 5 and 6 (10⁵–10⁶ steps) would need the
   proofs split into lemmas (§4). This is the realistic Lean deliverable on this route.
   **Update (t-0e4db4105c, cc-slate-heron):** n = 4 of FC's `erdos_556` is now in the
   Lean build as `ErdosSwarm.Erdos556.erdos_556_four` (`ErdosSwarm/Erdos556C4.lean`), by
   counting common neighbours, without SAT. So the lrat bridge is not needed for
   n = 4; the route above matters only for an n where no hand proof is known.
2. For n = 9, single profiles with a large monochromatic degree Δ of vertex 0: the
   colour-0 graph inside N₀(0) has no path on 8 vertices, so it has ≤ 3Δ edges
   (Erdős–Gallai) and N₀(0) is almost 2-coloured, where R(C₉, C₉) = 17 [memory:
   R(C_n, C_n) = 2n − 1 for odd n ≥ 5]. A paper lemma excluding Δ ≥ Δ* for some Δ* < 32
   would remove those cubes without SAT. Not attempted here; the open question is how
   small Δ* can be made by hand.
3. Better tooling, not available offline here: SAT modulo symmetries (canonical
   colourings), CaDiCaL's IPASIR-UP user propagator (cycle clauses generated inside one
   solver call, no restarts), a cluster. Even then (a)–(c) suggest n = 9 needs a
   structural reduction first; the measurements here say the plain cycle-clause
   encoding does not scale beyond n = 6.

## 6. Files and how to rerun

Needs python3 (stdlib only), gcc for `full_cube.sh`, and `cadical` on PATH (2.1.2 here,
the binary shipped with the Lean toolchain).

- `cegar.py n m [--maxdeg --lex --full --only d0,d1,d2 --cap K --timeout S --keep DIR --proof]`:
  one JSON line per cube; SAT colourings are re-checked exhaustively before printing.
  The last line is the verdict for K_m over all cubes (`NO-MONO-FREE-COLOURING`,
  `COLOURING-FOUND`, `UNDECIDED`). With `--only` it is a verdict for that cube alone:
  `CUBE-UNSAT`, `CUBE-SAT` (whose colouring is also a colouring of K_m), `CUBE-TIMEOUT`
  or `CUBE-DUMPED`. That was fixed in t-a3accd8791: before, `--only` printed a global
  verdict for a single cube (`cegar.py 4 10 --full --lex --maxdeg --only 9,0,0` said
  `NO-MONO-FREE-COLOURING`, although K₁₀ has C₄-free colourings). Logs from `--only` runs
  made before the fix keep the old last line, which should be read as cube-only:
  `logs/lazy_*.log`, `logs/sat_*.log`, `logs/n7_m24_cube12-6-5.log`,
  `logs/n8_m16_cube555.log` and `logs/rerun_n7_selftest/`. `--only` accepts only cube
  profiles (d₀ ≥ d₁ ≥ d₂ ≥ 0, d₀ + d₁ + d₂ = m − 1); anything else, such as
  `4 10 --only 9,1,0` or an empty `--only=`, is an argparse error with exit code 2
  (t-3b2caf3bb0; the first used to end in a KeyError, the second ran all cubes).
- `clause_count.py` (no arguments, under a second): the exact cycle-clause count per cube of
  §5(a), checked against a cycle-by-cycle count and the two C₈ logs, with the n = 7 and
  n = 9 extremes (`logs/clause_count.log`).
- `construction.py 5 7 9`: the Bondy–Erdős colourings have no monochromatic C_n.
- `run_known.sh n R`: both sides of a known value (n = 4, 5, 6 finish in minutes).
- `full_cube.sh n m d0,d1,d2 T` + `full_cycles.c`: full encoding of one cube streamed
  into cadical with limit T seconds (n = 8: needs ≥ 14 GB RAM).
- `rerun_n7.sh`: **the reviewer's n = 7 rerun** (about 12–15 minutes): the construction
  check, the K₁₆ colouring (1–3 min with load, expect `CUBE-SAT`) and the K₂₅ cube
  (24,0,0) with a 600 s limit (expect `TIMEOUT`/`CUBE-TIMEOUT` after ≈ 80 rounds, i.e.
  not refuted).
  Timings vary with machine load (load average 8–12 during my runs). My own run of the
  script, 01:06–01:18 UTC: `logs/rerun_n7_selftest/` (K₁₆ found in 150 s; K₂₅ TIMEOUT
  after 81 rounds).
- `lean/mathlib_lrat.sh [n m d0,d1,d2|all [outdir]]`: the three-axiom Lean check of §4.
  It regenerates the CNF and LRAT of a cube (default C₄/K₁₁ (10,0,0), about 3 s), or of
  every cube with `all`, writes one `lrat_proof` file per cube to outdir (default
  `$TMPDIR/erdos556_lrat`), runs `lake env lean` on each at the repo root, and prints
  `#print axioms`, wall time and peak memory. It exits 0 only if every cube checks with
  exactly `[propext, Classical.choice, Quot.sound]`. Needs the build's Mathlib, for
  example after `scripts/check.sh`. Logs: `logs/mathlib_lrat_n4_m11.log`
  (cubes (10,0,0), (4,4,2), (4,3,3)) and `logs/mathlib_lrat_n4_m13_all.log`.
- `lean/` (not imported by the build; run `lake env lean <file>` at the repo root):
  `BvDecideAxioms.lean` prints `[propext, Classical.choice, Quot.sound,
  t2._native.bv_decide.ax_1_5]`; `Php43.lean` (made by `lrat2lean.py`) is **expected to
  fail** (rc 1) with "Tactic `decide` failed … Reduction got stuck at the `Decidable`
  instance … `LRAT.check php43_proof php43_cnf`". That failure concerns only Lean core's
  checker; it is a side remark in §4.
- `logs/`: every run quoted above. CNFs and LRAT proofs are not committed (hundreds of MB);
  `run_known.sh` and `cegar.py --keep DIR --proof` regenerate them.
