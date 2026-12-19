# A planted S1 through the second and final reductions of the Erdős #530 chain

[REACH.md](REACH.md) shows that a planted S1 gadget survives the **first** reduction in a common surviving row. This note follows the same gadget through the genuine **second** reduction (at $L_1$) and the **final** refinement (at $L$), in every common row of a scaled instance. It reports which rule and query removed each core site, and what the final graphs contain.

**Summary.**
- **[exact computation]** The data support the placement hypothesis. Under the ordinary table the second reduction kills the core (0/9 sites, all four marks recorded) in rows 0–21. Only the top rows 22–23 keep some of it. Under the final table the core survives intact (9/9, no marks recorded) in the top rows 21–23 at every $L_1$, in rows 18–23 at $L_1\ge4$, and at $L_1=6$ in 15 of the 17 finished rows (8/9 in row 8, 6/9 in row 11; rows 10 and 12 are open cells).
- **[exact computation]** The S1 point is never certified on a final graph: a fully live core has at most 7 of S1's 13 edges (0 in 96 of 108 tests). The final stage starts afresh on $C_2$, and S1's edges need its Yes answers on the two marked pairs, which do not happen when the core survives.
- **[exact computation]** Some final graphs contain other non-h-perfect atoms: 41 certified obstructions in the 81 undecided graphs that were screened, at final $L=4$ (ordinary), $L=5$ (both tables) and $L=6$ (ordinary). They are listed below with full inputs. The atoms screen of 3 of the 150 finished jobs (10 undecided graphs) did not finish and is open.
- **[open]** These are statements about one instance at $M=600$ with free $L_1, L$. They are not statements about the chain's $L$, and no density or asymptotic claim rests on them.

## Construction

**[exact computation]** The labelling is REACH's: modulus $q=25$, core offsets $(25,21,1,5,11,13,17,3,9)$, marked pairs $(4,6)$ and $(12,16)$, seed residue 7.

The seed class is $\{25j+7 : j\in B\}$ for the Bose–Chowla set $B$ with $p=5$. This gives $h=5$, $N=24$ and $M=qN=600$. Here $\lceil m^{1/4}\rceil=3$ for $m=\sqrt{600}$, so $L_1=3$ is the chain's value and $L_1\in\{4,5,6\}$ are free.

The genuine first reduction (`chain.first_reduction`, $T$ drawn by `Random(0)`) gives $T=J=\{32,257,357,382,432\}$ with no records and $|C_1|=484$. The common surviving rows of the 13 needed residues are
$$R=\{0,1,2,3,4,6,8,10,11,12,13,14,16,18,19,20,21,22,23\}\quad(19\text{ rows}).$$

For each row $j\in R$:
- The four marks $25j+\{4,6,12,16\}$ join the target, and the enlarged target is asserted Sidon.
- A seed drawing the same $T$ is found, and the first reduction is rerun with it.
- The assertion that $C_1$, $T$ and the records are unchanged holds in all 19 rows.

**[exact computation]** Smaller moduli don't work. An exhaustive search (`reach2_labels.py`) finds no one-row labelling of S1 by two Sidon marked pairs in $[1,q]$ for $14\le q\le 24$ that leaves at least one residue free for the seed class. Below $q=14$ the 13 sites and the seed residue don't fit.

**Sweep.**
- Each row × $L_1\in\{3,4,5,6\}$ × table (ordinary, `Thresholds.final`) is one job: 152 second reductions on the genuine $C_1$ (7,200,074 four-sets). 150 finished; 2 are open cells (below).
- Each output $C_2$ goes through the final refinement at $L\in\{2,\dots,6\}$ under both tables: 1,500 final graphs from the 150 finished jobs.
- `reach_fastrefine.refine` is imported unchanged. Each planted site's fate is read with `sys.monitoring` from the caller frames at the start of refine's inner `remove`.
- `fate_check` asserts that the traced and plain outputs agree.

**[exact computation] Controls.** REACH's two rows reproduce, with assertions inside `reach.plant_small` and `reach.residue_replay`:
- $M=128$: 4/9 core sites are retained at $L_1=2$.
- $M=10{,}440$: 2,174 queries, $|C_2|=110$, site 13 kept, site 14 dropped.

## Survival by row and $L_1$

**[exact computation]** Each cell gives the core sites in $C_2$ (out of 9) · the marks recorded at stage 2 (out of 4). Rows run bottom to top.

| row | L1=3 ord | L1=3 fin | L1=4 ord | L1=4 fin | L1=5 ord | L1=5 fin | L1=6 ord | L1=6 fin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 0 · 4 | 0 · 4 | 9 · 0 |
| 1 | 0 · 4 | 1 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 1 · 4 | 0 · 4 | 9 · 0 |
| 2 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 5 · 3 | 0 · 4 | 9 · 0 |
| 3 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 7 · 3 | 0 · 4 | 9 · 0 |
| 4 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 6 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 7 · 2 | 0 · 4 | 9 · 0 |
| 8 | 0 · 4 | 0 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 5 · 4 | 0 · 4 | 8 · 2 |
| 10 | 0 · 4 | 1 · 4 | 0 · 4 | 3 · 4 | 0 · 4 | 9 · 2 | 0 · 4 | - |
| 11 | 0 · 4 | 0 · 4 | 0 · 4 | 4 · 2 | 0 · 4 | 7 · 2 | 0 · 4 | 6 · 4 |
| 12 | 0 · 4 | 0 · 4 | 0 · 4 | 7 · 3 | 0 · 4 | 6 · 3 | 0 · 4 | - |
| 13 | 0 · 4 | 0 · 4 | 0 · 4 | 6 · 3 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 14 | 0 · 4 | 2 · 4 | 0 · 4 | 8 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 16 | 0 · 4 | 1 · 4 | 0 · 4 | 7 · 2 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 18 | 0 · 4 | 7 · 2 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 19 | 0 · 4 | 7 · 1 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 20 | 0 · 4 | 6 · 1 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 21 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 | 0 · 4 | 9 · 0 |
| 22 | 0 · 4 | 9 · 0 | 2 · 4 | 9 · 0 | 2 · 4 | 9 · 0 | 1 · 4 | 9 · 0 |
| 23 | 4 · 2 | 9 · 0 | 5 · 2 | 9 · 0 | 7 · 2 | 9 · 0 | 9 · 1 | 9 · 0 |

- = **[open]**: the two cells 10/6/final and 12/6/final did not finish. See "Open cells" below.

- **Ordinary table.** The core dies in rows 0–21 at every $L_1$, with all four marks recorded. Only rows 22–23 keep sites (row 23: 4, 5, 7, 9 at $L_1=3,4,5,6$).
- **Final table.** Survival grows with both the row and $L_1$. At $L_1=3$ the core is intact only in rows 21–23. At $L_1=4$ it is intact in rows 18–23. At $L_1=5,6$ it is intact in most rows.
- **Core vs marks.** Only two cells have a 9/9 core together with any recorded mark:
  - 10/5/final (marks 6 and 12)
  - 23/6/ordinary (mark 6, by rule 5 at the last step)

  Only two cells have all four marks recorded with at least 4 core sites: 8/5/final (5/9) and 11/6/final (6/9).

**[exact computation] How the core dies.** Every core site removed at stage 2 is removed by rule 1. It is either queried with answer No, or deleted as a neighbour of a recorded mark (12 or 16). The only other removals are three by rule 3 No and three by rule 5 No in row 22, and one by rule 5 No in row 23, all under the ordinary table. The deletion steps climb with the row: under the ordinary table the earliest core deletion over the four $L_1$ is at step 4 in row 0, 392 in row 4, 1,008 in row 13 and 1,780 in row 23. This is the mechanism behind the placement effect: the rule-4/5 passes reach the top rows last, after the lower queries have exhausted the eligible sets. Per row, summed over $L_1$:

| row | table | U | rule 1 No | rule 1 nbr | rule 3 No | rule 5 No | deletion steps |
|---:|---|---:|---:|---:|---:|---:|---|
| 0 | ordinary | 0 | 34 | 2 | 0 | 0 | 4..227 |
| 0 | final | 12 | 22 | 2 | 0 | 0 | 4..113 |
| 1 | ordinary | 0 | 29 | 7 | 0 | 0 | 104..367 |
| 1 | final | 14 | 17 | 5 | 0 | 0 | 104..221 |
| 2 | ordinary | 0 | 34 | 2 | 0 | 0 | 192..440 |
| 2 | final | 17 | 14 | 5 | 0 | 0 | 192..296 |
| 3 | ordinary | 0 | 34 | 2 | 0 | 0 | 292..611 |
| 3 | final | 19 | 13 | 4 | 0 | 0 | 292..401 |
| 4 | ordinary | 0 | 34 | 2 | 0 | 0 | 392..792 |
| 4 | final | 21 | 13 | 2 | 0 | 0 | 392..526 |
| 6 | ordinary | 0 | 34 | 2 | 0 | 0 | 516..1009 |
| 6 | final | 19 | 15 | 2 | 0 | 0 | 446..681 |
| 8 | ordinary | 0 | 34 | 2 | 0 | 0 | 616..1184 |
| 8 | final | 16 | 18 | 2 | 0 | 0 | 21..793 |
| 10 | ordinary | 0 | 29 | 7 | 0 | 0 | 720..1327 |
| 10 | final | 13 | 11 | 3 | 0 | 0 | 720..896 |
| 11 | ordinary | 0 | 34 | 2 | 0 | 0 | 808..1493 |
| 11 | final | 17 | 17 | 2 | 0 | 0 | 158..1005 |
| 12 | ordinary | 0 | 34 | 2 | 0 | 0 | 908..1668 |
| 12 | final | 13 | 9 | 5 | 0 | 0 | 803..1082 |
| 13 | ordinary | 0 | 34 | 2 | 0 | 0 | 1008..1843 |
| 13 | final | 24 | 9 | 3 | 0 | 0 | 1008..1146 |
| 14 | ordinary | 0 | 29 | 7 | 0 | 0 | 1108..1990 |
| 14 | final | 28 | 7 | 1 | 0 | 0 | 1108..1159 |
| 16 | ordinary | 0 | 27 | 9 | 0 | 0 | 1196..2140 |
| 16 | final | 26 | 8 | 2 | 0 | 0 | 1172..1232 |
| 18 | ordinary | 0 | 26 | 10 | 0 | 0 | 1288..2268 |
| 18 | final | 34 | 2 | 0 | 0 | 0 | 1286..1294 |
| 19 | ordinary | 0 | 34 | 2 | 0 | 0 | 1380..2431 |
| 19 | final | 34 | 1 | 1 | 0 | 0 | 1362..1374 |
| 20 | ordinary | 0 | 34 | 2 | 0 | 0 | 1480..2606 |
| 20 | final | 33 | 2 | 1 | 0 | 0 | 1396..1413 |
| 21 | ordinary | 0 | 34 | 2 | 0 | 0 | 1580..2781 |
| 21 | final | 36 | 0 | 0 | 0 | 0 | - |
| 22 | ordinary | 5 | 23 | 2 | 3 | 3 | 1680..2908 |
| 22 | final | 36 | 0 | 0 | 0 | 0 | - |
| 23 | ordinary | 25 | 10 | 0 | 0 | 1 | 1780..2584 |
| 23 | final | 36 | 0 | 0 | 0 | 0 | - |

Rows 10 and 12 under the final table sum over $L_1=3,4,5$ only (their $L_1=6$ cells are open).

**[exact computation] When the marks are recorded.** Under the ordinary table the marks are recorded early in the bottom rows: in row 0, (4,6) by rule 4 at steps 14–23 (by $L_1$), and at $L_1=3$, 12 and 16 by rule 1 at steps 36 and 39. In row 23, 12 and 16 stay in $U_1$ at every $L_1$.

## Why the S1 point never certifies

**[exact computation]** With vertices indexed by the core offsets $o=(25,21,1,5,11,13,17,3,9)$, S1's 13 edges split by origin:
- The Yes on $(4,6)$ gives 5 edges: difference 2 (2–7, 3–7, 4–5, 4–8) and sum 10 (2–8).
- The Yes on $(12,16)$ gives 8 edges: difference 4 (0–1, 1–6, 2–3, 3–8, 5–6, 5–8) and sum 28 (0–7, 4–6).

The final refinement starts afresh on $C_2$, so these edges exist only if the final stage itself answers Yes on the marked pairs. Whenever all 9 core sites are live in a final graph, REACH's S1 point is tested with `census.check_point`. It is certified in none of the 108 tests. The live core has 0 induced edges in 96 of them, 1 in 8, 2 in 2, 5 in 1 and 7 in 1. The two cells with the most edges are row 13, $L_1=6$ final, at final $L=4$ final (5 edges), and row 23, $L_1=3$ final, at final $L=6$ ordinary (7 edges).

## Final graphs

**[exact computation]** `census.hperfect_report` classifies the 1,500 final graphs:
- 1,408 h-perfect
- 1 not h-perfect: a W5
- 91 undecided

The W5 is in row 3, $L_1=4$ under the final table, at final $L=6$ under the ordinary table. Its certificate and full input are on the `NONHP` line of `reach2.log`.

**Undecided atoms.** `reach2_atoms.py` reruns each undecided final refinement from the logged $C_2$ and target, asserting $|F|$, $|U|$, $|E|$, the four-set count and the open-atom summary against the log. It then screens each open atom, in this order.

**[open]** The screen covers 147 of the 150 finished job logs: 81 of the 91 undecided graphs, with 106 open atoms. The logs 13/6/final, 14/6/final and 16/6/final (2, 4 and 4 undecided graphs, at final $L\in\{4,5,6\}$) did not finish. Each ran for more than 40 min in one process in two separate attempts, with 3–4 workers on a shared 4-core host. Each has 5.3M four-sets per final stage. A profile of the similar log 8/6/final put the time in `census.holes` on large atoms, and the screen has no per-atom checkpoint. Resume with `python3 -B reach2_atoms.py --cache DIR 3 reach2_runs/1[346]_6_final.log`. The counts below are over the 147 screened logs.

| Screen | Label | Atoms |
|---|---|---:|
| (i) at most 2 edge lengths ⇒ h-perfect ([TWO_LENGTHS.md](TWO_LENGTHS.md)) | [paper proof, accepted] | 3 |
| (ii) one $(s,d)$ covers every edge ⇒ h-perfect ([SINGLE_PAIR.md](SINGLE_PAIR.md)) | [paper proof, accepted] | 0 |
| (iii) contains an induced minimal non-h-perfect graph $M_1$–$M_{26}$ of [REALIZE.md](REALIZE.md) ⇒ **not** h-perfect; the certificate is rechecked on the induced copy by `census.check_point` (h-perfection is hereditary) | [exact computation] | 36 |
| (iv) $n\le 8$ and no $M_i$ ⇒ h-perfect (REALIZE.md part 1) | [paper proof, accepted + exact check] | 0 |
| (v) exact cube clipping for $n\le 14$ (`realize.clip`): integral ⇒ h-perfect; else a least-support fractional vertex gives a certificate | [exact computation] | 5 h-perfect, 3 not |
| (vi) no $K_4$ minor ⇒ t-perfect ⇒ h-perfect [Boulala–Uhry 1979] | [literature + exact check of the hypothesis] | 11 |
| (vii) $G-v$ bipartite for some $v$ ⇒ t-perfect [Fonlupt–Uhry 1982] | [literature + exact check of the hypothesis] | 25 |
| (viii) 10 weights $w$ (cut from 100 to bound the screen time on large open atoms): exact LP over clique and odd-hole rows; $w\cdot x>\alpha_w$ ⇒ **not** h-perfect, by `census.check_point` | [exact computation] | 2 |
| none of the above | [open] | 21 |

t-perfect implies h-perfect. Split an odd cycle at a chord into an odd cycle and an even cycle, and use the edge inequalities on the interior of the even path. Inducting down leaves only triangles and odd holes. By clique-sum gluing (SINGLE_PAIR.md, "Componentwise bound"), a final graph whose open atoms are all closed as h-perfect is h-perfect.

**[exact computation]** The certified obstructions (full sites and edges in `reach2_atoms.log`):

| row | $L_1$ table | final $L$ table | $n$ | edges | certificate |
|---|---|---|---|---|---|
| 0 | 3 final | 6 ordinary | 35 | 68 | induced M2 (E`]o) |
| 0 | 6 final | 5 final | 40 | 54 | induced M15 (GL?I[W) |
| 1 | 5 final | 6 ordinary | 30 | 56 | induced M6 (GKQHhs) |
| 1 | 6 final | 5 final | 17 | 23 | LP weight #0, exact LP |
| 1 | 6 final | 5 final | 9 | 13 | induced M2 (E`]o) |
| 1 | 6 final | 5 final | 9 | 13 | induced M2 (E`]o) |
| 1 | 6 final | 6 ordinary | 30 | 56 | induced M6 (GKQHhs) |
| 2 | 5 final | 5 ordinary | 19 | 28 | induced M15 (GL?I[W) |
| 3 | 3 final | 6 ordinary | 28 | 44 | induced M15 (GL?I[W) |
| 3 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 4 | 3 final | 6 ordinary | 24 | 42 | induced M17 (GK?X]O) |
| 4 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 6 | 3 final | 6 ordinary | 35 | 68 | induced M2 (E`]o) |
| 6 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 8 | 3 final | 6 ordinary | 35 | 68 | induced M2 (E`]o) |
| 8 | 6 final | 5 final | 97 | 137 | induced M2 (E`]o) |
| 10 | 3 final | 5 ordinary | 14 | 16 | exact clipping |
| 10 | 5 final | 6 ordinary | 30 | 56 | induced M6 (GKQHhs) |
| 12 | 3 final | 6 ordinary | 21 | 30 | induced M9 (GWDK_{) |
| 14 | 4 final | 6 ordinary | 30 | 56 | induced M6 (GKQHhs) |
| 14 | 5 final | 6 ordinary | 30 | 56 | induced M6 (GKQHhs) |
| 16 | 3 final | 5 ordinary | 25 | 33 | induced M15 (GL?I[W) |
| 18 | 3 final | 6 ordinary | 11 | 16 | exact clipping |
| 18 | 5 final | 6 ordinary | 30 | 47 | induced M15 (GL?I[W) |
| 18 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 18 | 6 final | 6 ordinary | 30 | 47 | induced M15 (GL?I[W) |
| 19 | 3 final | 5 ordinary | 20 | 27 | induced M4 (F@U^?) |
| 19 | 5 ordinary | 4 ordinary | 12 | 14 | exact clipping |
| 19 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 20 | 3 final | 5 ordinary | 21 | 25 | induced M2 (E`]o) |
| 20 | 3 final | 6 ordinary | 29 | 56 | LP weight #0, exact LP |
| 20 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 21 | 3 final | 6 ordinary | 34 | 64 | induced M9 (GWDK_{) |
| 21 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 22 | 3 final | 6 ordinary | 28 | 39 | induced M13 (G@Ue@{) |
| 22 | 4 final | 6 ordinary | 6 | 9 | induced M1 (ELpw) |
| 22 | 5 final | 6 ordinary | 6 | 9 | induced M1 (ELpw) |
| 22 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |
| 22 | 6 final | 6 ordinary | 6 | 9 | induced M1 (ELpw) |
| 23 | 3 final | 6 ordinary | 25 | 42 | induced M16 (GKCiSK) |
| 23 | 6 final | 5 final | 9 | 12 | induced M17 (GK?X]O) |

**[open]** The atoms that pass no screen are printed in full (sites, edges, $n$) in `reach2_atoms.log`:

| row | $L_1$ table | final $L$ table | $n$ | edges |
|---|---|---|---|---|
| 1 | 5 final | 5 ordinary | 19 | 33 |
| 1 | 6 ordinary | 5 ordinary | 25 | 44 |
| 1 | 6 final | 5 ordinary | 19 | 33 |
| 1 | 6 final | 5 final | 24 | 29 |
| 2 | 3 final | 6 ordinary | 33 | 49 |
| 2 | 5 final | 6 ordinary | 30 | 47 |
| 10 | 5 final | 5 ordinary | 19 | 33 |
| 10 | 6 ordinary | 5 ordinary | 25 | 44 |
| 11 | 3 final | 6 ordinary | 30 | 41 |
| 11 | 4 final | 6 ordinary | 30 | 44 |
| 14 | 5 final | 5 ordinary | 19 | 33 |
| 14 | 6 ordinary | 5 ordinary | 24 | 41 |
| 16 | 3 final | 6 ordinary | 15 | 23 |
| 16 | 4 final | 5 ordinary | 20 | 27 |
| 16 | 4 final | 6 ordinary | 30 | 47 |
| 16 | 5 final | 5 ordinary | 20 | 27 |
| 16 | 5 final | 6 ordinary | 30 | 47 |
| 18 | 5 final | 5 ordinary | 20 | 27 |
| 18 | 6 final | 5 ordinary | 20 | 27 |
| 19 | 3 final | 6 ordinary | 35 | 63 |
| 23 | 6 ordinary | 5 ordinary | 24 | 30 |

## Open cells

**[open]** The jobs 10/6/final and 12/6/final (row 10 and row 12, $L_1=6$, final table) did not finish. Each ran for more than 40 min wall in one attempt and more than 49 min in another, on a shared 4-core host at load 9–11. For scale, the final stage alone of 8/6/final took 1,357 s. `run_reach2.sh parts` splits such a job into 11 blocks: the header, then one block per final $(L,\text{table})$. Each block reruns the second reduction (about 70–90 s) and writes a stamp keyed by an input hash. Blocks 0–7 of both jobs finished; block 8 (final $L=5$, final table) ran for more than 25 min. Run them from this directory with

~~~sh
./run_reach2.sh parts 10 6 final
./run_reach2.sh parts 12 6 final
~~~

Each resumes at its first missing block and joins the blocks into `reach2_runs/<job>.log` when done. Nothing above depends on these two cells.

## Reproducing

**[exact computation]** Run from this directory. Every log is deterministic, and timings go to stderr / `reach2_time.log`.

~~~sh
python3 -B reach2.py controls          # REACH controls + fate_check
./run_reach2.sh 3                      # 152 jobs -> reach2_runs/, resumable (skips finished jobs)
./run_reach2.sh assemble               # reach2.log = controls + setup + all jobs in row order
cmp reach2.log <(...)                  # or compare reach2_runs/*.log one by one
python3 -B reach2_atoms.py 3 $(ls reach2_runs/*_*_*.log | grep -vE '/1[346]_6_final\.log$') > reach2_atoms.log   # the 147 screened logs
python3 -B reach2_labels.py > reach2_labels.log
python3 -B reach2_table.py             # the survival and fate tables above
~~~

**Runtime.** [exact computation] `reach2_time.log` records every job (last record per job). The 150 finished jobs took 6.1 h of CPU in total; the slowest was 8/6/final at 1,400 s. Peak memory was 1,565 MB per job. Jobs ran 3–4 at a time on a shared 4-core host at load 9–11. The atoms screen of the 147 logs took about 22 min wall with 4 workers once screen (iii) was rechecked on the induced copy. It was cached in a `--cache` directory, which is not committed, and a cached rerun takes under 1 s. `reach2_labels.py` and `reach2_table.py` take seconds.
