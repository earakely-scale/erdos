# MOBTERM_LK34 — both transversal minima are 21 for both 138-edge covers

Erdős #530, BOUND P9bu, outcome (a). [Checker](mobterm_lk34.py) · [Cycles](mobterm_lk34.json) · [Log](mobterm_lk34.log)

**[paper proof + exact computation]** For each of S138 and S138P, let
$H'=G[X]\cup S'$ be the graph of [LK17](MOBTERM_LK17.md). Write $b$ for
the minimum number of vertices whose removal makes every block containing
an $S'$ edge bipartite ([LK9 §1](MOBTERM_LK9.md)). Then
$$b=\operatorname{OCT}(H')=21.$$
Indeed $b\le\operatorname{OCT}(H')$, and the checker verifies the
[LK21 §1](MOBTERM_LK21.md) 21-sets by two-colouring. We prove $b>20$ below.
This settles the first two questions of [LK28 §5](MOBTERM_LK28.md).
The best bounds on $\nu_{\rm nhp}$ from the two formulas $1+|T'|$ and
$|T|$ for these covers are therefore 22 and 21 respectively.

**[open]** The actual value of $\nu_{\rm nhp}$ remains open. The calculation
does not give a lower bound of 21 on the packing or on the number of
deletions needed for h-perfection. There are no Lean changes.

## 1. A common subgraph [paper proof + exact computation]

Use rows and columns indexed by $r,c=0,\ldots,10$ and heights $0\le t\le90$. Write a vertex
as $100c+t$. Row $r$ consists of the eleven vertices at height $9r$.
Include all row vertices, with horizontal edges between neighbours and
a closing edge from column 10 in row $r$ to column 0 in row $10-r$.

In each column include the extra heights in the table and join consecutive
retained heights. Also include the **marked** edges from $t$ to $t+d$
for the indicated starts. Intervals include both endpoints.

| $c$ | extra heights | starts for $d=9$ | starts for $d=2$ |
|---|---|---|---|
| 0–2, 8–10 | — | — | — |
| 3, 7 | 36–54 | 36–45 | — |
| 4, 6 | 28–63 | 28–54 | 44 |
| 5 | 21–69 | 21–60 | 35–53 |

The checker rebuilds both hosts using `mobterm_lk17.base` and `host`.
It verifies that this 261-vertex graph embeds in each with vertex map
$191(57+t)+9(5+c)$, with all 506 edges replaced by internally disjoint
odd-length paths avoiding the other model vertices. The 135 marked edges
map directly to $S'$. Other paths use $G[X]$. The model admits reflection
$c\mapsto10-c$ preserving the markings.

Suppose a valid LK9 set has size at most 20. Project its vertices on path
interiors to either endpoint, retaining model vertices and dropping any
unused sites. Write $D$ for the resulting set of at most 20 vertices.
Survival below means avoiding $D$. A surviving model cycle lifts intact
and preserves parity. Call a cycle marked if it uses at least one
marked edge. Thus $D$ must hit every marked odd cycle. More
generally, **a surviving odd cycle cannot share an edge with any surviving
cycle containing a marked edge**. Their lifts would lie in one block since
the two cycles share an edge. That block would contain both an odd cycle
and an $S'$ edge. This observation allows even cycles in much of the certificate.

## 2. Local costs [exact computation]

Every list of cycles in the data gives their vertices in cyclic order.
The checker verifies every edge, including the closing edge, and simplicity
after lifting. For each hitting calculation it starts at the empty set.
For a missed constraint it branches on **each** of its vertices, discarding
the node if the budget is already spent. It stops a branch when every
constraint is hit and visits identical sets just once. Every feasible set
contains some output by following branches within that set. This also
explains why supersets must sometimes be added back.

The 63 marked odd cycles in `centre` give the following counts.

| Part of column 5 | Cycles contained | Budget | Distinct nodes | Result |
|---|---:|---:|---:|---|
| heights 28–62 excluding 36, 45, 54 | 27 | 7 | 3,434 | impossible |
| heights 28–62 | 40 | 8 | 9,839 | impossible |
| whole column | 63 | 10 | 88,395 | 78 possible sets including extensions |

For the last row the checker includes every one-vertex extension in column
5 of each size-9 output. In columns 4 and 6 use the marked odd cycles
with height lists $(44,45,46)$, $(37,38,\ldots,44,46)$ and
$(44,46,47,\ldots,53)$. The second lies entirely off the rows.
Thus there are at least **ten off-row deletions**, eight in column 5 and
one on each side. Also at least nine deletions lie in the central band
of column 5 (heights 28–62).

## 3. How a marked cycle forces row hits [paper proof + exact computation]

At column $k$ take the arc starting in row $r\ne5$, running right across
the closing edge and returning to $k$ in row $10-r$. For the ten choices of $r$ at fixed $k$
the interiors are disjoint and partition the nonmiddle rows outside $k$.
Closing each arc vertically in $k$ gives an odd cycle. For $k=3,4$ use
the two marked jumps $36,45,54$ in place of that portion of the vertical
path. The checker verifies all 50 closures for $k=0,\ldots,4$.
Reflection supplies the other side.

**The ten arcs cannot all be hit in their interiors.** Together with the ten off-row
deletions they would use the entire budget. Row 5 would survive as an
odd cycle. Rows 4 and 6 together would contain just two deletions, so
one of them would have at most one. Between that row and row 5 take the
two squares on column pairs $(3,4)$ and $(6,7)$ using marked vertical
edges. At least one survives and shares an edge with row 5, a contradiction.

Consequently column 3 has a deletion, since otherwise each arc would
need an interior hit by its marked closure. Column 4 has at least two.
A single deletion there would be off-row and in the triangle, hence at
44 or 46, and the jumps skip both. Again all ten arcs would need hits.
The same bounds apply to columns 7 and 6.

For $k=0,1,2$ call the vertical path in an untouched column $k$ a spine.
If a surviving marked cycle uses a spine edge between rows $i$ and $10-i$
($0\le i\le4$), **at least $2(i+1)$ arc interiors are hit**. Indeed the
closures for $r\le i$ or $r\ge10-i$ all use that edge. Every hit counted
this way lies in those rows. In particular $i=4$ is impossible.

In fact **$i=3$ is impossible too**. Eight hits in rows 0–3 and 7–10,
nine in the central band of column 5 and the off-row hits in columns
4 and 6 cost at least 19 with no overlap. At most one deletion remains
in columns $k$ through 3 at heights 36–54. Take three rectangles between
the spine and column 3 on row pairs $(4,5),(5,6),(4,6)$. On column 3
use respectively the two direct marked jumps and, for the last rectangle,
the path of heights $36,37,46,47,\ldots,54$. The checker verifies that
all three use a spine edge between rows 4 and 6 and have no common
vertex outside the spine. At least one survives, giving the forbidden
$i=4$ case.

## 4. Closing the tree [paper proof + exact computation]

Consider the left side (columns 0–4) if it has at most five deletions.
There is an untouched column among 0–2, since otherwise the costs in
columns 0–4 alone are at least $1+1+1+1+2=6$. Take the largest such
$k$. In columns $k+1$ through 4 the deletions must meet

- each whole column from $k+1$ through 3 by maximality and §3,
- the three local cycles of column 4 from §2,
- each cycle in group $k$ of the data after removing its spine vertices
  from the constraint. Each such cycle lies in columns $k$ through 4,
  contains a marked edge and uses a spine edge between rows 3 and 7.
  Thus §3 forces a hit and the spine is untouched.

The same tree procedure with budget five gives the following results.

| $k$ | Marked cycles in group | Distinct nodes | Output sets |
|---|---:|---:|---:|
| 0 | 78 | 11,498 | 6 |
| 1 | 81 | 3,908 | 26 |
| 2 | 52 | 689 | 38 |

Every output has size five, avoids column 0 and avoids rows 0–2 and 8–10.
In particular the entire side must be one of these 70 sets. Reflection
gives the same conclusion on the right. Each side therefore costs at
least five. As column 5 costs at least nine and the budget is 20, some
side costs exactly five. Reflect if necessary to make it the left side.
Column 5 now has at most ten hits, hence one of the 78 sets in §2.

For every one of these $70\cdot78$ pairs, the checker finds a surviving
cycle in `last`. These 55 cycles stay in columns 0–5, use a marked edge
and share an edge with the column 0 spine between rows 2 and 8. By §3
at least six hits are needed in rows 0–2 and 8–10. But none are on the
left, at least nine in column 5 are outside these rows, and the right
side needs an off-row hit. At most $20-5-9-1=5$ hits are available there.
This contradiction proves the claim.

## 5. Reproduction [exact computation]

From this directory, with NumPy and SciPy available for the LK imports, run

```sh
python3 -IB mobterm_lk34.py | cmp - mobterm_lk34.log
```

The checker took 42.11 s wall time and 148,612 KiB peak RSS under
`/usr/bin/time -v`. The JSON is 26,605 bytes. The search for cycles is
outside the check. I added odd cycles left by tentative centre sets,
then looked for blocks containing both a marked edge and a designated
spine edge on the sides. Deleting vertices and edges while preserving
such a block yielded individual cycles. Only the listed cycles and the
explicit families in §§2–3 enter the proof. The checker needs neither a
solver nor the block search.
