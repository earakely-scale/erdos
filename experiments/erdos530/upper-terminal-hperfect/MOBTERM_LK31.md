# MOBTERM_LK31: τ_nhp(H) ≥ 10 for the L = 11 host

Erdős #530, BOUND P9br (t-4ee5299bde). This note answers the first item of [MOBTERM_LK25 §4](MOBTERM_LK25.md) [open], which asked for τ ≥ 8. $H=G[X]\cup S$ is built by `mobterm_lk7.build()`: 2,473 sites, 2,583 edges of $G[X]$ and 187 $S$ edges, with $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. [Script](mobterm_lk31.py) · [Log](mobterm_lk31.log) · [Witnesses](mobterm_lk31_witnesses.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a).**
$$10\ \le\ \tau_{\rm nhp}(H)\ \le\ 21\qquad(\text{LK25: }\ge 7).$$
The lower bound is this note's, **[exact computation + paper proof]**. The upper bound is [MOBTERM_LK29](MOBTERM_LK29.md)'s and is not touched here. The exact value is **[open]**.

## 1. The witnesses

`mobterm_lk31_witnesses.txt` lists 493 vertex sets $U\subseteq X$ (SHA-256 checked). Each $H[U]$ is the full induced subgraph of $H$, with every $S$ edge inside $U$ included. Each is certified non-h-perfect **[exact computation]**:

- **466 odd-$K_4$ subdivisions.** `ep3.k4_structure` asserts that $H[U]$ is exactly a $K_4$ subdivision, and its four faces are odd of length ≥ 5. `ep3.certify` gives $x\ge0$ satisfying all edge and odd-hole inequalities, and $w\ge0$ with $w\cdot x>\alpha_w$. **413 of them run through $S$ edges**; the other 53 contain none.
- **27 ball atoms.** These are the S-atoms of [MOBTERM_LK12](MOBTERM_LK12.md), and all contain $S$ edges. They are certified by `mobterm_lk7.certify_exact` ($w=1$, rational $x$, checked by `census.check_point`).

**Which certifier.** `certify_exact` computes $\alpha_w$ by brute-force branching and is not practical on witnesses with hundreds of vertices. The large ones therefore use `ep3.certify`, as LK25's families B and C do. It is also exact, and has no solver. As a second check, the script also tries `certify_exact` on the 37 subdivisions with at most 30 vertices. It certifies 22 of them; it finds no certificate for the other 15 because it only tries $w=1$, so those rest on `ep3.certify`.

If $H-T$ is h-perfect, then $T$ meets every $U$, because h-perfection passes to induced subgraphs **[paper proof]**. So $\tau_{\rm nhp}(H)$ is at least the hitting number of the family.

## 2. No 9-set hits the family [exact computation]

There are 513 incidence classes, 254 of them inclusion-maximal. As in LK12 §2, only the maximal ones matter. No solver is used in the check, which has two parts:

1. **Weights.** The witness file stores an integer weight for each witness. The script asserts that the weights sum to at most $10^6$ on every class, so $k$ vertices meet total weight at most $k\cdot10^6$. The total is 7,383,773, so every hitting set has at least 8 vertices. **This alone gives τ ≥ 8 with no search.** The weights came from an LP, but only the asserted inequalities are used.
2. **Branch and bound.** An exact search over the maximal classes shows that no 9-set hits the family (842,129 nodes). It branches on one unhit witness and prunes in four ways:
   - the weight bound above;
   - a greedy packing of witnesses no two of which share a class;
   - dropping a class from later branches once its own branch has failed;
   - skipping a class whose unhit part lies inside that of a failed class.

**Consistency.** LK29's 21-set $T$ has $H-T$ h-perfect, so it must meet every witness. The script asserts that it does.

**Development test (not in the script).** On 1,500 random small families, for each $k=0,\dots,7$, the branch and bound agreed with brute force and with `mobterm_lk12.can_hit`.

## 3. How the witnesses were found (not part of the check)

- **Witnesses without $S$ edges stalled at 7.** Continuing LK25 §3's search took its family from 729 to 940 witnesses, and the hitting number stayed 7. Seventeen distinct 7-sets hit the whole family at the time and survived 20,000 random routings each. All of them contain the sites 18617 and 21291. This is an observation about that search, not a proof that the class cannot reach 8.
- **Allowing $S$ edges.** The new search routes directly in $H-T$. It picks four nearby branch vertices and joins them by randomised BFS paths. Each path avoids every neighbour of the earlier ones, so the result is induced. $S$ edges are used like any other edge. Adding 2 such witnesses to the 940 already gave τ ≥ 8.
- **The final family** came from repeating this against successive hitting sets, starting from several seed families. It includes the witnesses that carry weight in the LP.

## 4. What remains [open]

- **τ ≥ 11.** I did not find the exact hitting number of this family, so it may already give more than 10. The search had not stalled when it was stopped. **[open]**
- **The upper bound.** It is still 21, so the gap is 10 to 21. **[open]**
- **Other hosts.** The same search could be tried on the $L=10$ final graph and the 138-edge covers. It was not run there. **[open]**

No Lean changes. Imported modules (`ep3`, `mobterm_lk7`, `mobterm_lk29` and their imports) are unchanged. The only other change is a one-line link in LK25 §4.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk31.py | cmp - mobterm_lk31.log
```

The run takes between 1 and 3 minutes on a shared 4-core machine, most of it rebuilding $H$. Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
