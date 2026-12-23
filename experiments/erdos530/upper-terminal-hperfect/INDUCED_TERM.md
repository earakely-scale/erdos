# INDUCED_TERM: the F(a,b) placements of INDUCED_B and INDUCED5 are components of terminal graphs (Erdős #530, BOUND P9o, t-27b9863d2e)

This follows up the [open] lines of [INDUCED_B.md](INDUCED_B.md) and [INDUCED5.md](INDUCED5.md). The construction is [MOBTERM.md](MOBTERM.md)'s, applied to these label sets. The terminal properties are those of [terminal/NOTES.md §1](../upper-marginal-sharp/terminal/NOTES.md). [Script](induced_term.py) · [Log](induced_term.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer: option (a), yes, for both placements [exact computation].** We run the accepted refiner `reach_fastrefine.refine` unchanged. The host is $C\supset X$ with Sidon target $I$, where $X$ is the placement on its **own** sites:
- INDUCED_B's $F(5,15)$: 22 sites, sums $112,117$, lengths $1,37$;
- INDUCED5's $F(5,13)$: 20 sites, lengths $1,4,13$.

Each run answers exactly one rule-4 query "Yes" per label (4 and 3 queries), removes no vertex and stops. In the terminal graph, $G[X]$ is a single connected component, and its edge set **equals** $F(a,b)$ as labelled by `cover.family`, through `induced.family`. Every other component is a pad $K_2$ or the isolated dummy site. This holds under the final table (`Thresholds.final`) at $L=7$ and the ordinary table at $L=12$. A sweep under the ordinary table at $L=12$ repeats the full check for every odd $5\le a\le b\le21$: all 45 INDUCED_B pairs and the 44 INDUCED5 pairs with $b\ge7$.

[cited] $F(a,b)$ is minimally non-h-perfect ([COVER.md](COVER.md)). So these terminal graphs contain an induced non-h-perfect component with $a+b+2$ vertices, here 22 and 20, built from two sums and two lengths, or from three lengths.

## 1. Construction

This is MOBTERM §1 with any finite label set $\Lambda$. A sum label $s$ joins $x\sim y$ when $x+y=s$, and a length label $d$ when $|x-y|=d$.
- **Recorded pairs.** For the $i$-th label, set $f=-iA_0-7^i$ with $A_0=\lfloor L^{16}/12\rfloor$. Take the pair $(f,\,s-f)$ for a sum label and $(f,\,f+d)$ for a length label. $I$ is the union of these pairs. It is asserted Sidon (all sums $x+y$ with $x\le y$ distinct).
- **Pads.** Write $B_0=4(\max X+\max\Lambda)+1$. For each label, add pairs of that label at $B_0t$, with $t$ from the Erdős–Turán Sidon set (`mobterm.sidon_et`). They raise the label's single-label pairs to $T_4$. The script asserts $3\max|\text{pad}|<A_0$.
- **Dummy.** One site at $L^{16}$ after the shift. The run is on $C+\text{shift}\subset[1,L^{16}]$. Additive quadruples are translation invariant, so the result is stated in the placement's own coordinates.

**A two-label edge needs one more pad [exact computation, observed; reason by paper proof].** In INDUCED_B's $F(5,15)$, branch edge $13$ carries both a sum label and a length label (INDUCED_B, "All edges"). The first version counted all $X$-pairs of a label toward $T_4$. Then the length-37 query, which is asked first, inserted edge $13$. That killed the quadruple of $13$ with the sum-117 recorded pair, whose load fell to $T_4-1$. Rule 4 then answered "No" on three $X$-pairs with sum 117, and the sum-117 recorded pair was never queried. The fix counts only **single-label** pairs of $X$ toward $T_4$. An edge inserted under one label kills exactly those quadruples that contain it, so a recorded pair keeps at least $T_4$ live quadruples until it is queried.

## 2. The runs [exact computation]

`induced_term.py` asserts the following on every row, including every sweep row:
1. $F=I$, $U=C\setminus I$, and the run takes $|\Lambda|+1$ steps: $|\Lambda|$ rule-4 queries, then termination.
2. The terminal edge set is exactly $E(G[X])\cup\{\text{pad pairs}\}$. Before the run, $E(G[X])$ is checked equal to the edges of `induced.family(a,b)` on the placement's sites. Every edge is tagged `4yes` by a recorded pair whose label the edge carries. No edge leaves $X$, $G[X]$ is connected, pad sites have degree 1 and the dummy has degree 0.
3. Terminality is re-checked from scratch on the output. Rule 1: $\Delta=3<T_1$. Rules 2 and 3: no triple is stored, since every tag is `4yes`. Rules 4 and 5: over the edge-free additive four-sets of $U$, the max pair load is $<T_4$ and the max vertex load is $<T_5$.
4. (T0): $|U|\le n_0=24L^8$ and $|F|\le12|C|/L$. (T2): the number of edge-free four-sets is at most $Q_4=n_0L^3$. (T5): every edge sum lies in $F+F$, or every edge length in $(F-F)_+$.

| Placement | Table | $L$ | $\lvert X\rvert$ | $\lvert C\rvert$ | 4-sets of $C$ | Single-label $X$-pairs per label | Pads | Queries | Terminal $\lvert E\rvert$ | Max pair / vertex load at end | $T_4$ / $T_5$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| INDUCED_B $F(5,15)$ | final | 7 | 22 | 6,257 | 1,232,765 | 8, 6, 7, 2 | 776, 778, 777, 782 | 4 | 24 + 3,113 | 10 / 130 | 784 / 351,232 |
| INDUCED_B $F(5,15)$ | ordinary | 12 | 22 | 1,137 | 42,232 | 8, 6, 7, 2 | 136, 138, 137, 142 | 4 | 24 + 553 | 10 / 47 | 144 / 1,728 |
| INDUCED5 $F(5,13)$ | final | 7 | 20 | 4,687 | 923,918 | 8, 4, 10 | 776, 780, 774 | 3 | 22 + 2,330 | 5 / 514 | 784 / 351,232 |
| INDUCED5 $F(5,13)$ | ordinary | 12 | 20 | 847 | 31,494 | 8, 4, 10 | 136, 140, 134 | 3 | 22 + 410 | 5 / 104 | 144 / 1,728 |

The log prints all $X$-pairs per label ($8,7,7,3$ for INDUCED_B), including the two-label edge. The single-label counts above are $T_4$ minus the pads. Label order is sums $112,117$, then lengths $1,37$ for INDUCED_B, and lengths $1,4,13$ for INDUCED5. The sweep rows list $|C|$ and the end loads for each pair.

## 3. Scope and what stays open

- **Not re-checked here.** (T2′), (T3) and (T4) are what the chain derives for its outputs. MOBTERM re-checks them on its rows, in `mobterm_t3.py`. This note does not re-check them on these outputs. Terminality, meaning no rule is eligible, is asserted directly.
- **Levels.** $L=7$ (final) and $L=12$ (ordinary) are MOBTERM's levels for its $k=3$ rows. They are not claimed to be minimal.
- **All pairs [open].** The exact rows cover odd $5\le a\le b\le21$ under the ordinary table at $L=12$, plus $F(5,15)$ and $F(5,13)$ under the final table. End loads grow slowly with $a+b$: the largest pair load is 24 and the largest vertex load is 143 at $(21,21)$. A proof for all $(a,b)$ at some level $L(a,b)$ is not given. MOBTERM_LK's translated pads are the likely route. *Update (P5d):* [INDUCED_TERM2.md](INDUCED_TERM2.md) proves it for every odd $5\le a\le b$ and both placements [paper proof], at an explicit level $L(a,b)=O((a+b)^{2/3})$. It uses a modified host: base-5 recorded digits and translated pads.
- **Reachability [open].** Out of scope: the preceding ordinary stage (as in [REACHMOB.md](REACHMOB.md)) and full-chain reachability from $[1,M]$ (P8h's kind of question). *Update (P5e):* [REACHIND.md](REACHIND.md) settles the preceding ordinary stage for $F(5,15)$ and $F(5,13)$ [exact computation]: both a published-input row and a both-stages-active row keep $G[X]=F(a,b)$ as a component. Full-chain reachability stays [open].

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B induced_term.py | cmp - induced_term.log     # ~4.5 min wall, peak RSS ~4.7 GB
```
Two runs reproduced the log byte for byte (`cmp`). The script uses the standard library, plus scipy through `mobterm` → `ep` at import. It imports the accepted refiner `reach_fastrefine.py`, `induced.py`, `induced_b.py`, `induced5.py` and `mobterm.sidon_et`, with nothing copied. It is deterministic, prints timings on stderr only, and refuses to run without assertions. `python3 -B induced_term.py INDUCED_B:final` (or `sweep`, etc.) runs a single row.
