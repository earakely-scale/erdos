# Erdős #556, first open case R₃(C₉) ≤ 33: feasibility of a SAT + Lean certificate

Task t-68ee92461d (cc-slate-heron, 2026-12-07). Verdict in §5; how to rerun in §6. Nothing
here is Lean-checked. Claims are marked [computed] (logs in `logs/`), [paper] (argued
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
- C₉: 33 ≤ R₃(C₉). General explicit upper bounds for odd cycles are far from 33
  [memory, unverified]: Bondy–Erdős (1973) R_k(C_n) ≤ (k + 2)!·n for odd n, i.e.
  ≤ 1080 for k = 3, n = 9, later improved by constant factors; I know of no published
  explicit upper bound for R₃(C₉) close to 33.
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

- Lean core contains a verified LRAT checker: `Std.Tactic.BVDecide.LRAT.check_sound :
  check lratProof cnf → cnf.Unsat` (`Std/Tactic/BVDecide/LRAT/Checker.lean`), and cadical
  writes LRAT (`--lrat=true`; `cegar.py --keep DIR --proof`).
- `bv_decide` itself does **not** meet this swarm's axiom rule: it evaluates the checker
  natively. [computed] `lean/BvDecideAxioms.lean`: `theorem t2 (x y z : BitVec 5) :
  (x*y)*z = x*(y*z) := by bv_decide` depends on `[propext, Classical.choice, Quot.sound,
  t2._native.bv_decide.ax_1_5]`.
- The core checker does not run in the kernel either. [computed] `lean/lrat2lean.py`
  turns a DIMACS CNF and cadical's textual LRAT into `LRAT.check_sound proof cnf (by
  decide +kernel)`; on pigeonhole PHP(4→3) (18 clauses, 15 LRAT lines, `lean/Php43.lean`)
  both `decide +kernel` and `rfl` fail to reduce `LRAT.check proof cnf` to `true`
  (probably because `compactLratChecker.go` is defined by well-founded recursion, on
  which kernel reduction gets stuck — not investigated further). So a three-axiom route
  needs a kernel-friendly LRAT checker (structural recursion / fuel, packed data, as the
  swarm's `decide +kernel` grid checkers for #530) with its own soundness proof, or a
  reduction of the core checker's soundness to such a reimplementation.
- Proof sizes: the easiest C₄/K₁₁ cube (4,3,3) (5,066 clauses, 1,329 variables) has a
  21,007-step LRAT proof (3.2 MB text). The #530 kernel checkers ran at roughly 10⁴–10⁵
  simple loop steps per second, and each LRAT step costs (hints × clause length) such
  steps, so n = 6 is at the edge or beyond: [computed] its easiest cube (11,0,0) (4 s of CDCL)
  has a 115,985-step LRAT proof (18 MB), and the slowest n = 6 cube took 14× longer to
  solve. n = 9 is far beyond that.
- Whole small cases [computed] (`cegar.py 4 m --full --lex --maxdeg --keep DIR --proof`,
  `logs/proof_n4_m11.log`, `logs/proof_n4_m13.log`; proofs not committed, 6–7 MB):

  | statement | cubes | solve | LRAT addition steps | literals | hints |
  |-----------|-------|-------|---------------------|----------|-------|
  | R₃(C₄) ≤ 11 (K₁₁) | 14 | 2.9 s | 37,107 | 275,787 | 559,140 |
  | R₃(C₄) ≤ 13 (K₁₃) = FC's `erdos_556` at n = 4 | 19 | 4.9 s | 29,899 | 145,031 | 270,738 |

  So the n = 4 case of `erdos_556` needs about 3 × 10⁴ LRAT steps with about 4 × 10⁵
  literal/hint entries in total, i.e. roughly 10⁶–10⁷ kernel loop steps if a hint's
  clause is found in O(log) steps (a trie over clause ids, not a list): at the #530
  kernel speeds, minutes to an hour of `decide +kernel` (an estimate, not measured), so
  within reach **once** a kernel-reducible checker exists
  (plus the Lean proofs of the cube cover, the lex-leader and degree constraints, and
  of "each cycle clause is a real C₄", none of which exist yet). n = 5, 6 would be the
  stress tests (their single cubes already produce 10⁵-step proofs).
- Beyond the checker, the Lean side needs: (a) a function building each cube's CNF and the
  lemma that every 3-colouring of K₃₃ in that cube satisfies it (the cycle clauses are
  real cycles; the lex and degree constraints follow from the choice of the lex-least
  representative), (b) the cube-cover argument of §2, (c) the link to FC's
  `multicolourRamsey` and `cycleGraph`.

## 5. Feasibility for n = 9: extrapolation and verdict

**Verdict: a full decision of R₃(C₉) ≤ 33 is not feasible in days on our machines
(4 shared vCPUs, ~24 GB free RAM, no GPU) with this approach, nor, by the estimates
below, in years. A three-axiom Lean check of any such certificate does not exist yet
either.** The estimates are lower bounds under the stated assumptions; none is a
theorem.

Measured inputs (§3, §4): complete runs n = 4 (14 cubes, 0.64 s), n = 5 (30 cubes,
179 s), n = 6 (16 cubes, 398 s). For n = 7 and n = 8 **no UNSAT cube finished**: the
n = 7 cube (24,0,0) of K₂₅ ran 720 s lazily, the n = 8 cube (5,5,5) of K₁₆ ran 1440 s
(1040 CPU s, 25,989 conflicts, 13.2 GB) with the full encoding, and the cube (15,0,0)
(vertex 0 monochromatic, 6.5 × 10⁷ clauses) ran 1262 s (724 CPU s, 18,997 conflicts,
14.9 GB), both without a verdict. n = 9 has 102 cubes (m = 33, 528 edges).

(a) **Full encoding: memory.** cadical held the 5.33 × 10⁷-clause n = 8 cube in
13.2 GB, ≈ 250 bytes per 8-literal clause. One n = 9 cube has ≥ 0.8 × 2.33 × 10¹² ≈
1.9 × 10¹² clauses (the cube satisfies at most the cycles through vertex 0 in two
colours, ≤ 9/33 · 2/3 ≈ 18 %), i.e. ≈ 5 × 10¹⁴ bytes ≈ 500 TB. That is 2 × 10⁴ times
our RAM. (Already n = 7, at ≈ 3.9 × 10⁸ clauses per cube, needs ≈ 95 GB.)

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
unfinished n = 8 cube, 1040 CPU s × (1.9 × 10¹² / 5.3 × 10⁷ ≈ 3.6 × 10⁴) ≈ 3.7 × 10⁷
CPU s ≈ 430 CPU days per n = 9 cube, × 102 cubes ≈ 4 × 10⁴ CPU days ≈ 30 years on 4
vCPUs. This uses a cube that was itself not finished, so it is a lower bound under
the linearity assumption; the growth from n = 4 to n = 6 (0.64 s → 398 s over a 56×
clause increase) was faster than linear.

(d) **Lean.** `bv_decide` is excluded by the axiom rule (§4); the core LRAT checker does
not reduce in the kernel; a kernel checker in the style of the #530 grid checkers
would plausibly handle 10⁴–10⁵ LRAT steps (estimate; R₃(C₄) ≤ 13 needs 3 × 10⁴). Published SAT proofs of comparable Ramsey-type
statements are 10¹²–10¹⁵ bytes [memory: Schur number five, 2 PB DRAT, Heule 2017].

**What is feasible (partial results, each a task of its own):**
1. A kernel-reducible LRAT checker in Lean (structural recursion with fuel, packed
   clause store, as the #530 grid checkers) with a three-axiom soundness proof, and
   with it **FC's `erdos_556` for n = 4** (R₃(C₄) ≤ 13: 19 cubes, 29,899 LRAT steps,
   §4), together with Lean proofs of the cube cover and symmetry breaking of §2. Then
   n = 5, 6 (10⁵–10⁶ steps) as a speed benchmark. This is the realistic Lean
   deliverable on this route.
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
- `construction.py 5 7 9`: the Bondy–Erdős colourings have no monochromatic C_n.
- `run_known.sh n R`: both sides of a known value (n = 4, 5, 6 finish in minutes).
- `full_cube.sh n m d0,d1,d2 T` + `full_cycles.c`: full encoding of one cube streamed
  into cadical with limit T seconds (n = 8: needs ≥ 14 GB RAM).
- `rerun_n7.sh`: **the reviewer's n = 7 rerun** (about 12–15 minutes): the construction
  check, the K₁₆ colouring (1–3 min with load, expect `COLOURING-FOUND`) and the K₂₅ cube
  (24,0,0) with a 600 s limit (expect `TIMEOUT` after ≈ 80 rounds, i.e. not refuted).
  Timings vary with machine load (load average 8–12 during my runs). My own run of the
  script, 01:06–01:18 UTC: `logs/rerun_n7_selftest/` (K₁₆ found in 150 s; K₂₅ TIMEOUT
  after 81 rounds).
- `lean/` (not imported by the build; run `lake env lean <file>` at the repo root):
  `BvDecideAxioms.lean` prints `[propext, Classical.choice, Quot.sound,
  t2._native.bv_decide.ax_1_5]`; `Php43.lean` (made by `lrat2lean.py`) is **expected to
  fail** (rc 1) with "Tactic `decide` failed … Reduction got stuck at the `Decidable`
  instance … `LRAT.check php43_proof php43_cnf`" — that failure is the finding of §4.
- `logs/`: every run quoted above. CNFs and LRAT proofs are not committed (hundreds of MB);
  `run_known.sh` and `cegar.py --keep DIR --proof` regenerate them.
