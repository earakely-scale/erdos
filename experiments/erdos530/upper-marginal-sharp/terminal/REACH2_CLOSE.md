# REACH2_CLOSE — closing the cells REACH2_OPEN left [open] (t-e0d3fbef77)

Scripts and logs are in `reach2_close/`. Everything is stdlib Python, run as `python3 -IB`. Accepted files are imported, not edited.

## Summary

The 14 still-open atoms of REACH2_OPEN (a)+(b) are 9 distinct labelled graphs (`open_graphs.json`, written by `extract.py`).

| graph n/edges | atoms (copies) | verdict | method |
|---|---|---|---|
| 19/33 | 5: (a) rows 1 L1=5, 1 L1=6, 10 L1=5, 14 L1=5; (b) row 14 L1=6 final, L5 ordinary | **h-perfect** | [exact computation] complete vertex enumeration of the clique + odd-hole polytope (`hdd.py`, `dd0.log`): 3,318 vertices, all integral, equal to the 3,318 stable sets |
| 24/29 | 1: (a) row 1 L1=6 final, L5 final, atom 2 | **h-perfect** | [paper proof] chain lemma below, plus [exact computation] DD of the 12/17 reduced graph (`red.log`): 196 vertices, 0 fractional. **Also confirmed without the lemma**: complete DD of the unreduced 24/29 (`ddv2_2.log`) gives 63,092 vertices, all integral, equal to the stable-set count; 1,735 CPU-s |
| 24/30 | 1: (a) row 23 | **h-perfect** | chain lemma, plus DD of the 18/24 reduced graph: 3,469 vertices, 0 fractional |
| 79/84 | 1: (b) row 13 | **h-perfect** | chain lemma (30 shortenings), plus DD of the 19/24 reduced graph: 5,801 vertices, 0 fractional |
| 66/71 | 1: (b) row 14 L1=6 final, L4 final | **NOT h-perfect** | [exact computation] fractional vertex of the 18/23 reduced graph, lifted to the 66-site atom (`lift7.log`). There w·x = 114 > α_w = 113, accepted by `census.check_point` |
| 25/44 | 2: (a) rows 1, 10 (L1=6 ordinary) | [open] | triangle-free. DD ran 28 min (turn 1) and then 40 min (bounded). The second run stopped at row 165/255 with 61,031 rays (rc 124) |
| 24/41 | 1: (a) row 14 L1=6 ordinary | [open] | triangle-free. DD ran 28 + 40 min (bounded); the second run stopped at row 129/183 with 66,985 rays (rc 124) |
| 30/41 | 1: (a) row 11 L1=3 | [open] | 777,000 stable sets, beyond the Python DD. Chain reduction does not apply (no chain has ≥ 4 interior vertices). LP / hole-union clip found no certificate (REACH2_OPEN) |
| 139/153 | 1: (b) row 16 | [open] | reduces to 63/77, too big for DD. No hole-union certificate (REACH2_OPEN) |

The DD progress numbers in the [open] rows are from bounded runs whose logs are not committed. These budgets depend on CPU speed.

**(c)**
- 10/6/final block 8: [open]. There were two bounded attempts, >45 min (t-7ed0aa47c4) and 43:00 wall (this task, rc 124, peak 1.61 GB). Both timed out in the final refinement, so per the task it stays [open] with that cost.
- 12/6/final: **its one undecided graph (row 12, L1=6 final, L5 final) is NOT h-perfect** [exact computation]. Its atoms screen was rerun with `reach2_atoms_ckpt.py --fast-alpha CK reach2_runs/12_6_final.log` and finished (`reach2_close/c12_screen.log`, rc 0). Atom 1 (n=10) contains an induced M15, with check_point w·x = 12 > α_w = 11. Atom 0 (n=119/152) stays [open], which doesn't matter for the graph. Cost: 51 s for the atom list, and 1,624 s for atom 0, from the checkpoint that t-7ed0 left. So 12/6/final has 9 h-perfect graphs and 1 NOT.

**Totals** (`tally.py` → `tally.log`)
- The formerly undecided graphs go to 8 h-perfect, 1 NOT and 5 undecided.
- Correction to REACH2_OPEN: `reach2_atoms.log` + `reach2_atoms_b.log` give **14** distinct undecided graph headers (10 from (a), 4 from (b)), not 13. The 10 open (a) atoms sit in 10 different graphs.
- So, on REACH2_OPEN's 1,430 / 57 baseline: **1,438 h-perfect, 58 NOT, 5 undecided** among these graphs.

## Chain lemma [paper proof]

HSTAB(G) is {x ≥ 0 : x(K) ≤ 1 for every maximal clique K, x(C) ≤ (|C|−1)/2 for every odd hole C}. G is h-perfect iff HSTAB(G) = STAB(G).

A *chain* is an induced path s, x₁, …, x_m, t whose interior vertices x_i have degree 2 in G. Shortening it by 2 means deleting x_i and x_{i+1} and adding the edge x_{i−1}x_{i+2}. Here x₀ = s and x_{m+1} = t; s = t is allowed.

**Lemma.** Let m ≥ 4, and let G' be G with the chain shortened by 2. If G' is h-perfect, then G is h-perfect.

*Proof.* Let z be a vertex of HSTAB(G). The interior vertices appear only in the rows x_j ≥ 0, the edges x_jx_{j+1}, and odd holes. Every odd hole through one interior vertex contains the whole chain.

*Case A: z_{x_i} + z_{x_{i+1}} = 1 for some 1 ≤ i < m.* Let G'' = G − {x_i, x_{i+1}} + x_{i−1}x_{i+2}. Then G'' ≅ G'. It has no new triangle because m ≥ 4. Its maximal cliques are those of G that avoid x_i and x_{i+1}, plus the new edge. Its odd holes are those of G that avoid the chain, plus the images of the chain holes, each 2 shorter. Let z'' be z restricted to V(G'').
- For the new edge: z_{x_{i−1}} + z_{x_{i+2}} ≤ (1 − z_{x_i}) + (1 − z_{x_{i+1}}) = 1.
- For a chain hole C: z''(C'') = z(C) − 1 ≤ (|C|−1)/2 − 1 = (|C''|−1)/2.

So z'' ∈ HSTAB(G'') = STAB(G''). Write z'' = Σ λ_S 1_S, and extend each S:
- if S ∋ x_{i−1}, add x_{i+1};
- if S ∋ x_{i+2}, add x_i;
- otherwise add x_i or x_{i+1}.

S is stable and contains at most one of x_{i−1}, x_{i+2}, so these sets are stable in G. The marginals can be matched:
- z_{x_{i+1}} = 1 − z_{x_i} ≥ z_{x_{i−1}};
- z_{x_i} ≥ z_{x_{i+2}};
- the free mass 1 − z_{x_{i−1}} − z_{x_{i+2}} equals (z_{x_{i+1}} − z_{x_{i−1}}) + (z_{x_i} − z_{x_{i+2}}).

So z ∈ STAB(G).

*Case B: z_{x_i} = 0 for some interior i.* G − x_i is G₁ = G − {x₁..x_m}, an induced subgraph of G' and so h-perfect, with a pendant path glued at s and another at t. Gluing at one vertex keeps h-perfection: odd holes and cliques do not cross a cut vertex. If z ∈ STAB(G₁) and z ∈ STAB(path), decompose both and pair the sets with and without the cut vertex; both have mass z_v. So z restricted to G − x_i lies in STAB(G − x_i), and z ∈ STAB(G) with x_i never used.

*Otherwise.* Every z_{x_j} > 0, and every interior pair has slack. Then δ = e_{x₂} − e_{x₃} moves z in both directions inside HSTAB(G): x₂ and x₃ are interior because m ≥ 4. δ is 0 on x₁ and x_m, so it does not affect sx₁ or x_mt. It leaves x(C) unchanged on every chain hole and x₂ + x₃ unchanged. The remaining touched rows, x₁x₂ and x₃x₄, have slack. So z is not a vertex.

Hence every vertex of the polytope HSTAB(G) is in STAB(G). ∎

`chain_reduce.py` only shortens chains of ≥ 4 interior degree-2 vertices: it removes inner[1] and inner[2] and joins inner[0] to inner[3]. So every reduction step satisfies the hypothesis, and the lemma applied backwards along the steps lifts "h-perfect" from the reduced graph to the atom. The converse direction is not used. For the NOT verdict, the certificate is checked on the original atom directly. (`chain_evidence.py`: on random small graphs, shortening never changed h-perfection in either direction. That is evidence only.)

## Files and reruns (`reach2_close/`)

| command | log | time / peak RSS (load about 6) |
|---|---|---|
| `python3 -IB extract.py` | `extract.log`, `open_graphs.json` | <5 s / 20 MB |
| `python3 -IB hdd.py open_graphs.json 0` | `dd0.log` (19/33) | 31 s / 19 MB |
| `python3 -IB red_dd.py open_graphs.json 2 5 6 7` | `red.log` (24/29, 24/30, 79/84, 66/71) | 15 s / 18 MB |
| `python3 -IB lift.py open_graphs.json 7` | `lift7.log` (66/71 certificate, check_point) | 5 s / 22 MB |
| `python3 -IB hdd_selftest.py` | `selftest.log`: on 100 seeded random graphs, the DD vertex set equals the brute-force vertex set (4 have fractional vertices) | 58 s / 14 MB |
| `python3 -IB hdd.py open_graphs.json 2` | `ddv2_2.log` (24/29 unreduced; optional) | 1,735 CPU-s / ~100 MB |
| `python3 -IB tally.py` | `tally.log` | <5 s |
| `cd ..; python3 -IB reach2_atoms_ckpt.py --fast-alpha CKDIR reach2_runs/12_6_final.log` (fresh CKDIR) | `reach2_close/c12_screen.log` | about 28 min / see `c12_screen.err` |

- `hdd.py` is an integer double-description method with a combinatorial adjacency test and a bit-sliced prefilter. Rows are clique rows and odd-hole rows (from `census.max_cliques` and `census.atom_status`), sorted by largest index.
- A run is h-perfect only if every vertex is integral and the vertex count equals the number of stable sets.
- Timings go to stderr, so the `.log` files rerun byte for byte.
