# MOBTERM_LK38 — The least admissible maximum degree is 15

Erdős #530, BOUND P9cb (t-1a401e6c68), [LK18 §4](MOBTERM_LK18.md). [Checker](mobterm_lk38.py) · [Log](mobterm_lk38.log) · [Extra edges](mobterm_lk38_H.txt)

**Outcome (a) [paper proof + exact computation].** The remaining interval for $\Delta^*$ is $[15,15]$. Eleven edges at one vertex certify the lower bound. For the upper bound, a graph with 6,624 edges has maximum degree 15 and maximum pair load 1,599.

## 1. Fixed instance and counting rule [paper proof]

Use [LK15](MOBTERM_LK15.md)'s $X$ from `ep2.embed_mobius(11,11,9,5,5,30,5)` and its designated graph $G=G[X]$. The load $\ell_J(p)$ counts additive four-sets in $X$ containing the pair $p$ and no edge of $J$. Fix $T_4=1600$. A pair is **heavy** if $\ell_\varnothing(p)\ge1600$ and **loaded** in $J$ if $\ell_J(p)\ge1600$. Let $V$ consist of the heavy pairs outside $G$. We minimize $\Delta(H)$ over $H=G\cup S$ with $S\subseteq V$ and no loaded pair. This is an edge-set problem. We make no claim that `refine` reaches the witness.

For $p=\{a,b\}$ with $a<b$, write the complementary pair as $c<d$. A partition into two pairs of equal sum gives either $c+d=a+b$ or $d-c=b-a$. The third pairing would require $a+c=b+d$, impossible by the two strict orderings. The first two cases can coincide only at $(c,d)=(a,b)$. Thus `completions` tries exactly $d=a+b-c$ and $d=c+b-a$ for each $c$, retaining four distinct sites, $c<d$ and no edge on the four sites. Each surviving four-set occurs once.

Equivalently, for the empty graph, count the unordered distinct-site pairs of sum $a+b$ and of difference $b-a$. Subtract $p$ from each count, and subtract one for each of $2a-b,2b-a$ present in $X$ to remove overlapping difference pairs. This is the heavy-pair test in `lk15.setup`. Adding edges only decreases loads, so checking all heavy pairs suffices.

**[Exact computation]** There are 2,473 sites, 2,583 designated edges, 5,490 heavy pairs and 4,879 elements of $V$.

## 2. Forcing a single edge [paper proof]

Suppose $\Delta(H)\le14$ and no pair is loaded. Let $F\subseteq S$ be edges already proved necessary, $J=G\cup F$, and $p=\{z,y\}\in V\setminus F$. Assume $p\notin S$. We upper-bound how many of the $\ell_J(p)$ four-sets can be destroyed by further edges.

1. Allow the destruction of **every** four-set whose complementary pair belongs to $V\setminus F$. Write $D_p$ for their number. We charge no degree cost for these four-sets.
2. For every remaining four-set the only possible destroying edges join $z$ or $y$ to one of the two complementary sites. For $v\in\{z,y\}$, give each available edge $\{v,w\}\in V\setminus F$ with $w\notin p$ weight equal to the number of these remaining four-sets containing $w$. Let $B_v$ be the sum of the largest $14-\deg_J(v)$ weights, padding with zeros.
3. At most $14-\deg_J(v)$ further edges can be chosen at $v$. Summing their weights can count the same destroyed four-set several times, so
$$
\ell_H(p)\ \ge\ \ell_J(p)-D_p-B_z-B_y .
$$

If the right side is at least 1,600, absence of $p$ contradicts feasibility. This gives the valid integer cut $x_p\ge1$ for the indicator of $S$. The deduction uses the binary choice of $p$.

## 3. The eleven cuts [exact computation + paper proof]

Take $z=19572$, of designated degree 4. The checker first uses $F=\varnothing$ for each of the first ten rows. Then it uses those ten forced edges as $F$ for the last row, so $B_z=0$.

| $y$ | $\ell_J(p)$ | $D_p$ | $B_z$ | $B_y$ | Lower bound if absent |
|---:|---:|---:|---:|---:|---:|
| 18044 | 1745 | 93 | 20 | 23 | 1609 |
| 18235 | 1781 | 133 | 11 | 17 | 1620 |
| 18426 | 1809 | 156 | 10 | 14 | 1629 |
| 18617 | 1850 | 221 | 10 | 12 | 1607 |
| 19563 | 1809 | 179 | 10 | 12 | 1608 |
| 19581 | 1809 | 179 | 10 | 13 | 1607 |
| 20527 | 1853 | 221 | 10 | 12 | 1610 |
| 20718 | 1812 | 156 | 10 | 14 | 1632 |
| 20909 | 1790 | 134 | 11 | 16 | 1629 |
| 21100 | 1750 | 93 | 20 | 23 | 1614 |
| 21482 | 1650 | 26 | 0 | 24 | 1600 |

The final equality suffices because loading starts **at** 1,600. For the eleven distinct pairs $P$ in the table, the degree row restricted to $P$ is $\sum_{p\in P}x_p\le14-4=10$ by nonnegativity. The integer Farkas certificate after adding the cuts has multiplier one on this row and on each $-x_p\le-1$. The sum gives $0\le-1$. Hence $\Delta^*\ge15$.

## 4. Attainment [exact computation]

The file `mobterm_lk38_H.txt` lists 4,041 distinct extra edges by site value. The checker verifies membership in $V$, forms $H=G\cup S$, and counts degrees and loads from scratch. Exactly 183 sites have degree 15 and none has larger degree. The largest heavy-pair load is 1,599, attained 16 times, including at $\{16707,17853\}$. Section 1 now gives $\Delta^*\le15$.

The witness came from a degree-capped greedy start followed by local exchanges. The search favored heavily loaded pairs with few other pairs of the same difference, then gave extra weight to the excess at $\{17662,19572\}$. Verification uses the edge list alone.

## 5. Reproduction

From this directory with the same Python environment as LK15, run

~~~sh
set -o pipefail
python3 -IB mobterm_lk38.py | cmp - mobterm_lk38.log
~~~

The checker requires assertions and calls no solver. A measured run took 47 s with 94,584 KiB peak RSS on Linux. Timing goes to stderr. LK15 and LK18 are imported unchanged. The result combines a paper proof with exact integer computation. There is no Lean change.

**Scope [open].** The minimum under any additional ordering or reachability constraints is outside this calculation. The finite result does not change the asymptotic bounds for #530. For context, see Phal–Gemini (Formal Conjectures PR #8984) for the upper bound, Bailleul–Riblet (arXiv:2605.03181) for the $1/(3\sqrt3)$ lower bound, and the October 2026 sidon-palomar report (*Affine compression and largest Sidon subsets*, earliest proof found so far) and Park (Zenodo 10.5281/zenodo.24528338) for $2/(3\sqrt3)$.
