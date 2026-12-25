# MOBTERM_LK12 — a larger certified family for τ_nhp of the L=11 host H = G[X] + S (Erdős #530, BOUND P9aw, t-ff295a3cff)

Erdős #530, BOUND P9aw. This note follows up [MOBTERM_LK9 §4](MOBTERM_LK9.md) [open], the τ item. Notation is that of MOBTERM_LK6/LK7/LK9: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $S$ is the 187 rule-4 No edges in [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt), and $H=G[X]\cup S$. [Script](mobterm_lk12.py) · [Log](mobterm_lk12.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (c), a sharp reduction.** A family with 5.4× as many S-atoms still has minimum hitting set **6**. So $\tau_{\rm nhp}(H)\ge6$ stands, and it no longer rests on the MILP: a solver-free exact branch shows that no 5-set hits the family. The bound is not raised. Radius-4 balls above about 40 vertices cost too much to certify with `census.check_point`; the measurements are in §3.

## 1. The family [exact computation]

- **Lemma F witnesses.** These are the 124 clean certified Lemma F witnesses of LK9, from `mobterm_lk9.lemma_f_witnesses` (unchanged). Each is an induced $K_4$ subdivision in $H$ with no $S$ edge inside, certified by `ep3.certify`.
- **S-atoms.** Balls of radius 2, 3 and 4 in $H$ are taken around each of the 205 $S$ vertices and around each of the 187 $S$ edges (the union of the two end balls), giving 392 centres. A ball is kept only if it has at most 36 vertices. LK9 used S vertices only, radius ≤ 3, ≤ 40 vertices, and only the first certifying radius. Every certifying ball is shrunk twice: once by `mobterm_lk7.shrink` (ascending deletion order) and once by the same loop in descending order. That gives 761 distinct balls, 14 of them certified, and **27 distinct atoms** with 8 to 22 vertices (listed in the log).
- **Checks.** The script asserts the following for every atom. It is re-certified by `mobterm_lk7.certify_exact` (`census.check_point` with $w=1$ and a rational $x$, checking every clique and induced odd hole, with $\alpha$ by brute force). It contains an $S$ edge. It is induced in $H$, because the certificate uses `nb[v] & U` and every $S$ edge is asserted to be in `nb`.

The family has 151 witnesses.

## 2. Minimum hitting set: 6, checked without the solver [exact computation + paper proof]

Any $T$ with $H-T$ h-perfect meets every member of the family, because h-perfection passes to induced subgraphs. HiGHS gives a minimum hitting set of size 6 (mip_gap 0), and the returned set is checked to hit every witness.

**Solver-free check.** Group the vertices of the family by incidence class, the set of witnesses containing the vertex. This gives 125 classes. If class $c\subseteq d$, a vertex of class $c$ in a hitting set can be swapped for one of class $d$ [paper proof]. So it suffices to search over the 58 inclusion-maximal classes. An exact branch search then takes an unhit witness lying in the fewest maximal classes, tries each such class, and recurses with depth bound $k$. It shows that no 5-set hits the family and that some 6-set does. So $\tau_{\rm nhp}(H)\ge6$ independently of the MILP. This is the check from my P9at review (72475), now in the script.

The 27 S-atoms alone need only 2 vertices. Adding them to the Lemma F witnesses, which need 5 on their own (LK9 §3), raises the minimum by only one, as LK9's 5 atoms already did. LK9 capped balls at 40 vertices and this script caps them at 36, so an LK9 atom shrunk from a 37–40-vertex ball may be missing here. That does not affect the bound, because every member here is certified independently.

## 3. Cost of the larger search [exact computation]

- The full run takes 3:45 wall-clock with 100 MB peak RSS (`/usr/bin/time -v`, host load about 7 on 4 CPUs). Building $H$ takes about 62 s, and the 392 centres take about 160 s.
- A cap of 56 vertices does not fit. With radius-4 balls up to 56 vertices, the first 40 of the 392 centres did not finish in 6 min. A single `certify_exact` on the 50-vertex radius-4 ball around the first $S$ vertex ran more than 140 s without finishing. Radius-4 balls range from 21 to 80 vertices, and edge radius-3 balls from 19 to 69. The odd-hole enumeration in `census.check_point` dominates the cost, so balls above about 40 vertices are out of reach with this certifier.

## 4. What remains [open]

- **τ ≥ 7** needs witnesses that avoid every 6-set hitting the present family. Atoms near $S$ hit by 2 vertices will not do it. The candidates are large witnesses spread across $X$: the no-$S$-chord TAU5-style odd-$K_4$ search (not run here), or S-atoms from balls with more than 40 vertices, which need a cheaper certifier than `census.check_point` (for example `ep3.certify` on a detected $K_4$ subdivision). **[open]** *Answered in [MOBTERM_LK25](MOBTERM_LK25.md) (P9bj): 578 more certified odd-$K_4$ witnesses across $X$ give $\tau_{\rm nhp}(H)\ge7$.*
- **τ = 6**, route (b), needs a 6-set $T$ with $H-T$ h-perfect. Since $H-T$ still has more than 2,400 vertices, this needs a structural h-perfection proof. **[open]**
- ν (P9av), minimality (P9au), $L\le10$ (P9as) and fractional τ* are out of scope.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk7`, `mobterm_lk9` and their imports) are unchanged.

## Reproduce

```sh
python3 -IB mobterm_lk12.py | cmp - mobterm_lk12.log
```
The run takes about 3.7 min (timing goes to stderr). The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
