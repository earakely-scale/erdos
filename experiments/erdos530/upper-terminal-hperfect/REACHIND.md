# REACHIND: INDUCED_TERM's F(a,b) hosts survive the preceding ordinary stage (Erdős #530, BOUND P5e, t-cd79c89aad)

This answers the first half of the reachability line of [INDUCED_TERM.md §3](INDUCED_TERM.md). It is the analogue of [REACHMOB.md](REACHMOB.md) for MOBTERM's Möbius hosts. [Script](reachind.py) · [Log](reachind.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: option (a), yes, for both placements [exact computation].** Each placement has a published-input row and a both-stages-active row. In all four rows the final graph has $G[X]=F(a,b)$ as one connected component on the placement's prescribed sites: INDUCED_B's $F(5,15)$ (22 sites; sums $112,117$; lengths $1,37$) and INDUCED5's $F(5,13)$ (20 sites; lengths $1,4,13$). Options (b) and (c) are not attempted. No rule or eligibility test broke the component in any run.

## 1. The two stages

We use REACHMOB's handoff. Write $m=\sqrt M$, $\ell=\lceil m^{1/4}\rceil$ and $L=\lceil m^{1/8}\rceil$. The ordinary five-rule table runs at $\ell$. The union $F_1\cup U_1$ that it returns is then passed to a fresh run of the final table at $L$. Both calls use the same Sidon target $I$ (the recorded pairs) and the same integer coordinates in $[1,M]$. The graph and the stored triples belong to each run. Both runs call the accepted refiner `reach_fastrefine.refine` unchanged, with `check=True`.

- **Published rows**, $M=7^{16}$, $(\ell,L)=(49,7)$. The input is INDUCED_TERM's own final-table host, built by `induced_term.build` with $T_4=784$. It has the same pads, recorded pairs and dummy, so the final stage replays INDUCED_TERM's final-table rows.
- **Active rows**, $M=26^8$, $(\ell,L)=(26,6)$. The placement is the same, the recorded pairs sit at scale $A_0=\lfloor M/12\rfloor$, and the dummy is at $M$. Each label's pads raise its **single-label** pairs to the ordinary $T_4=\ell^2=676$, as in INDUCED_TERM §1. This exceeds the final $T_4=16\cdot6^2=576$. The pad centres are $149(h+e_j)$, as in `reachmob.active_layout`, with Erdős–Turán indices $e_j$ and $h=\max_j e_j$. The spacing $149$ exceeds every label value, so pads of different labels never share a site. The script asserts $I$ Sidon and $3\max|\text{pad}|<A_0$. It runs the refiner on **all** additive four-sets of the input, including those that mix pads of different labels.

The $(\ell,L)$ pairs are REACHMOB's. They satisfy $(\ell-1)^8<M\le\ell^8$ and $(L-1)^{16}<M\le L^{16}$, which the script asserts.

## 2. The runs [exact computation]

`reachind.py` asserts the following on every stage of every row:
1. The run takes $q+1$ steps, where $q=0$ for the published ordinary stage and $q=|\Lambda|$ (4 or 3) otherwise. If $q>0$, then $F$ lists the recorded pairs in query order, deepest first (the order of their least sites), and $F=I$ as sets. If $q=0$, then $F$, $E$ and the origins are all empty. In both cases $U=C\setminus F$, so nothing is removed, and the union passed on equals $C$.
2. If $q>0$, the edge set is exactly $E(G[X])\cup\{\text{pad pairs}\}$, where $E(G[X])$ was checked equal to `induced.family(a,b)` on the sites. Every edge is tagged `4yes` by a recorded pair whose label the edge carries. INDUCED_B's two-label edge is tagged by its first-queried label. No edge leaves $X$. A traversal from $\min X$ recovers exactly $X$. Pad sites have degree 1 and the dummy has degree 0.
3. Terminality is re-checked from scratch on the output. Rule 1: $\Delta<T_1$ and $\Delta<L$. Rules 2 and 3: no triple is stored, since every tag is `4yes`. Rules 4 and 5: on the edge-free additive four-sets of $U$, the max pair load is $<T_4$ and the max vertex load is $<T_5$.
4. (T0): $|U|\le24m$ and $|F|\cdot\text{level}\le12|C|$. (T2): every four-set count is at most $24mL^3$. (T3) uses REACHMOB's nonedge multiplicity budget: $\max(2r_s+1,r_d)\le J$, with $J=3\ell^2$ (ordinary) or $12\ell$ (final). (T5): every edge sum lies in $F+F$, or every edge length in $(F-F)_+$.

| Row | Placement | $\lvert C\rvert$ | Ordinary queries | Ordinary end loads (pair / vertex) vs $T_4$ / $T_5$ | Final queries | Final $\lvert E\rvert$ | Final end loads | Nonedge $r_s/r_d$ after final |
|---|---|---:|---:|---|---:|---|---|---|
| published | INDUCED_B $F(5,15)$ | 6,257 | 0 | 1,569 / 3,170 vs 2,401 / 117,649 | 4 | 24 + 3,113 | 10 / 130 | 6 / 14 |
| published | INDUCED5 $F(5,13)$ | 4,687 | 0 | 785 / 2,359 vs 2,401 / 117,649 | 3 | 22 + 2,330 | 5 / 514 | 5 / 6 |
| active | INDUCED_B $F(5,15)$ | 5,393 | 4 | 10 / 30 vs 676 / 17,576 | 4 | 24 + 2,681 | 10 / 30 | 6 / 14 |
| active | INDUCED5 $F(5,13)$ | 4,039 | 3 | 5 / 13 vs 676 / 17,576 | 3 | 22 + 2,006 | 5 / 13 | 5 / 6 |

On the published inputs the ordinary stage stops on its first eligibility test. Its largest pair load is $1{,}569<\ell^2=2{,}401$, and the idle graph has no edges. The final stage then reproduces INDUCED_TERM's final-table rows: the same $|E|$ and the same end loads $10/130$ and $5/514$.

On the active inputs, the ordinary stage answers one rule-4 "Yes" per label and records all of $I$. The fresh final run on $F_1\cup U_1=C$ then repeats the same queries and builds the same edge set: 2,705 and 2,028 edges. As in REACHMOB, passing only $U_1$ would lose every mark that the second run needs. The ordinary outputs on the active rows also meet the final (T3) budget $12\ell=312$, since $\max(2r_s+1,r_d)\le14$.

**Why the active rows work [paper proof of the load count; the order is exact computation].** Recorded pairs sit at $-iA_0-7^i$, below every pad and every site of $X$. Each recorded pair's load is at least the number of single-label pairs of its label. An edge inserted under another label kills only the quadruples containing it (INDUCED_TERM §1), so the load stays at least $676\ge T_4$ in both stages until the pair is queried. Its "Yes" turns its whole label class into edges. The exact runs certify the rest: the recorded pairs are queried first, deepest first; no other pair is queried; and rules 1, 2, 3 and 5 stay ineligible throughout.

## 3. Scope and what stays open

- **Not re-checked here.** (T2′), (T3) beyond the nonedge multiplicity budget, and (T4) are not re-checked. REACHMOB re-checks these on its own rows. Terminality (no eligible rule) is asserted directly.
- **No general lemma [open].** Option (b) is not given: a proof that the ordinary stage preserves every MOBTERM-style padded input. REACHMOB's sufficient size condition ($n\le L^3$ makes the ordinary stage idle) does not cover these rows, since $|C|\ge4{,}039>7^3$. The published rows are idle by the measured loads above, not by that lemma. **Update (P5f):** [REACHIND2.md](REACHIND2.md) proves the ordinary-stage lemma under a structural hypothesis (S) and explicit load bounds, and checks both on these four rows; (S1\*) stays [open] for general $7^i$ hosts.
- **Full-chain reachability [open].** Reachability from $[1,M]$ (P8h's kind of question) is out of scope, as in REACHMOB's [open] line. The rows above have $|C|<\lceil4m/5\rceil$, so a density-$4/5$ target does not fit inside them.
- **Other pairs.** Only $F(5,15)$ and $F(5,13)$ are replayed. P5d (all odd $a\le b$ at a level $L(a,b)$) is a separate task.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind.py | cmp - reachind.log     # ~8 min wall (460 s measured), single core
```
The script uses the standard library and NumPy, plus SciPy through `mobterm` → `ep` at import. It is deterministic, prints timings on stderr only, and refuses to run without assertions. It imports `reach_fastrefine`, `induced_term`, `induced`, `reachmob` and `mobterm` from the accepted tree, with nothing copied.
