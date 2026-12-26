# MOBTERM_LK46: τ_nhp(H′) ≥ 12 for the 138-edge covers

Erdős #530, BOUND P9ck (t-1207a4d630). This note raises the lower bound of [MOBTERM_LK21 §2](MOBTERM_LK21.md) for the two hosts $H'=G[X]\cup S'$ of [MOBTERM_LK17](MOBTERM_LK17.md), S138 and S138P (2,473 sites, 2,721 edges each). [Script](mobterm_lk46.py) · [Log](mobterm_lk46.log) · [Data](mobterm_lk46.json)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

**Outcome.** For both covers
$$12\ \le\ \tau_{\rm nhp}(H')\ \le\ 18\qquad(\text{LK21: }\ge 7).$$
The lower bound is this note's, **[exact computation + paper proof]**. The upper bound is [MOBTERM_LK39](MOBTERM_LK39.md)'s. The exact values are **[open]**. No bound on $c$ and no asymptotic Sidon bound changes.

## 1. The witnesses [exact computation]

`mobterm_lk46.json` (SHA-256 checked) lists 611 vertex sets for S138 and 581 for S138P. The script rebuilds $H'$ with `mobterm_lk17.host` and takes the full induced subgraph $H'[U]$ for each, $S'$ edges included. `mobterm_lk31.k4_certified` then checks that $H'[U]$ is exactly a $K_4$ subdivision with four odd faces of length ≥ 5, and that `ep3.certify` gives $x\ge0$ satisfying all edge and odd-hole inequalities and $w\ge0$ with $w\cdot x>\alpha_w$. Such a graph has no triangle, so its cliques are its sites and edges.

If $H'-T$ is h-perfect, then $T$ meets every $U$, because h-perfection passes to induced subgraphs **[paper proof]**. So $\tau_{\rm nhp}(H')$ is at least the hitting number of the family. LK39's 18-set has $H'-T$ h-perfect, and the script asserts that it meets every witness.

## 2. Rows and cuts [paper proof]

Put sites that lie in the same witnesses into one class. A site can be replaced by one whose class contains its class, so only the inclusion-maximal classes matter (as in LK12 §2). Let $x\in\{0,1\}^{\text{classes}}$ mark a hitting set.

- **Witness rows.** For each witness, $a\cdot x\ge1$, where $a$ marks the classes meeting it.
- **Cuts.** Add some earlier rows to get $a\cdot x\ge b$. Then $\lceil a/2\rceil\cdot x\ge\lceil b/2\rceil$, since the left side is an integer and at least $b/2$ (Chvátal–Gomory). A coefficient above the right-hand side $r$ can be lowered to $r$: if that class is chosen the row holds anyway, and otherwise the coefficient does not count.
- **Weights.** Give row $c$ an integer $y_c>0$ so that $\sum_c y_ca_{cq}\le10^6$ for every class $q$ (asserted). Then $|T|\ge\sum_c y_cb_c/10^6$. This alone gives at least 9 sites for both covers.

The data file stores the cuts as lists of earlier row numbers, together with the weights. The script derives every cut again in integers. The weights came from an LP, but only the asserted inequalities are used.

## 3. No 11-set hits the family [exact computation + paper proof]

`refute` is a complete branch and bound. A node has chosen classes $C$, $j$ picks left, a set of allowed classes, and residuals $b'_c=\max(b_c-\sum_{q\in C}a_{cq},0)$. Any completion $R$ satisfies $\sum_{q\in R}a_{cq}\ge b'_c$, so $\sum_cy_cb'_c\le10^6|R|\le10^6j$.

1. A node that breaks this inequality is pruned.
2. A class whose own child would break it is removed from the allowed set. It cannot be in any completion.
3. The search branches on an unhit witness with the fewest allowed classes. If there are none, the node is dead. Otherwise it tries each such class in turn, and later branches forbid the classes already tried.

**Two levels.** The global weights are used until two classes are chosen. This leaves 88 subproblems for S138 and 91 for S138P. Each has its own weight list, fitted to it, and runs the same search with 9 picks. In a subproblem a row $a\cdot x\ge b$ becomes $a\cdot x\ge r$ with $r=b-a(C)$, on the allowed classes only and with coefficients lowered to $r$; rows with $r\le0$ are dropped. The weight condition is asserted again for each list.

Every hitting set with at most 11 classes would survive these steps, and none does: 9,991,452 nodes for S138 and 8,118,991 for S138P. The search branches on the first 500 witnesses only, which is enough for the refutation; the other witnesses enter through the cuts.

**Arithmetic.** Nodes are processed in numpy batches. The float32 matrix products only add non-negative integers, and every sum is at most $10^6<2^{24}$, so they are exact. **No solver is used in the check.** On 150 random small families the script also compares `derive`, `refute` and `no_cover` with brute force.

## 4. How the witnesses were found (not part of the check)

- **Routing.** A C++ search picks four nearby branch vertices of $H'$ and joins them by shortest paths under random site costs. Each path avoids the neighbours of the earlier ones, and the last paths are routed with the parity that makes the faces odd.
- **Weights.** Column generation: solve the fractional hitting-set LP, use its solution as site costs, add witnesses of small cost, and repeat. This took the LP value from about 3.3 to 7.85 (S138) and 7.77 (S138P). The cuts of §2 raised it to 8.51 and 8.47. More cuts were then added for each subproblem.
- **Hitting sets.** Local search proposed small hitting sets, and new witnesses avoiding them were added.

**[evidence]**
- **Same family, 13 is out of reach.** Each listed family is hit by a 12-set, so its hitting number is exactly 12, and a larger bound needs more witnesses. The script does not check these sets; each was checked once against the whole family.
  - S138: 16125, 17835, 17853, 17889, 18808, 18999, 19527, 20909, 21100, 21318, 23019, 24747.
  - S138P: 10977, 12714, 14406, 16134, 16707, 17853, 19572, 20336, 21282, 21864, 23055, 26430.
- **A larger family may give 13.** The search families these were cut down from (1,454 and 1,387 witnesses, not in the repository) are hit by 13-sets. A local search of 8 s per size found no 12-set for either. That is not a proof.

## 5. What remains [open]

- **The exact values.** The gap is 12 to 18 for both covers.
- **A larger bound.** The witness search had not stalled when it was stopped. The limit was the size of the branch and bound, which grew by a factor of about 25 or more for each extra site.

No Lean changes. Imported modules are unchanged. The only other change is a one-line link in LK21 §4.

## Reproduce

From this folder, with NumPy and SciPy installed (SciPy only for the unchanged imports):

```sh
python3 -IB mobterm_lk46.py | cmp - mobterm_lk46.log
```

The measured run took 126 s with peak RSS 206,268 KiB per process (two processes, one per cover), on a 4-CPU host with load about 9. Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
