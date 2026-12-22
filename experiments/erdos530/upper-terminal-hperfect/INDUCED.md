# INDUCED: do the long atoms F(a,b) survive in the induced model? (Erdős #530, BOUND P5)

Task t-8bfd54c6af, following [COVER.md](COVER.md) §4 item 3. Files: `induced.py` (imports
`realize.py` and `cover.py`, copies neither), `induced.log`.
Rerun: `python3 induced.py > induced.log` takes about 5 min 15 s, and the output is byte-identical.

**Answer: outcome (i).** The induced model does **not** bound atom size. Two explicit families of minimal
non-h-perfect graphs are realized **induced**: $B_m$ with two pairs (mode (b)) for every $m\ge1$, and $A_m$ with three lengths
(mode (a)) for $2\le m\le 20$. Both families are $F(3,2m+1)$, so they have $n=2m+6$ and $\Delta=3$. COVER §2 proves on paper that
every $F(a,b)$ is minimal non-h-perfect.

## Model

$H$ is realized *induced* in mode $M$ when there are distinct integer sites $p_v$, sums $S$ and lengths $D$ within $M$'s budget
(mode (a): $S=\emptyset$, $|D|\le3$; mode (b): $|S|\le2$, $|D|\le2$) with $uv\in E(H)\iff p_u+p_v\in S$ or $|p_u-p_v|\in D$.

**Search.** It uses the label model of REALIZE.md (`realize.Span`, `realize.MODES`, `Mode.labels`, `Mode.param_forms`). Each
edge gets a label $s_j$ or $\pm d_j$, each closed cycle adds a linear relation, and realize's nonzero forms must stay off the
relation span. The induced mode adds, for every **non-edge** $uv$ and every parameter of the mode, the forms
$p_u+p_v-s_j$ and $p_u-p_v\mp d_j$. A labelling is feasible iff none of these forms lies in the span, because $\mathbb Q^k$ is not
a finite union of proper subspaces. A generic integer point is then a witness. Unused parameters are free, hence generic, and
create no edges. Vertices are placed greedily (most placed neighbours first), so cycles close early. There is a cap of 8000
nodes per search; a search that hits it is reported as *undecided*.

**Checks.** Every "realizable" line comes with integer sites. The script recomputes the **full induced edge set** from the
sites, the used sums and the used lengths, and asserts that it equals $E(H)$. "NOT realizable" means the search was
exhaustive. The independent **box check** (`box_search`) uses no linear algebra. It places sites in $[1,14]$, takes sums and
lengths as edges demand them, and forbids every non-edge value. It ran on all of M1–M26 ($n\le8$) in both modes.

## Results [computed]

**M1–M26** (Part 1, with the box check in Part 2):

| mode | realizable induced | not realizable (exhaustive) |
|---|---|---|
| (a) three lengths | M1, M2, M6, M8, M9, M12, M13, M15, M16, M17, M21, M22, M25 (13) | M3, M4, M5, M7, M10, M11, M14, M18, M19, M20, M23, M24, M26 (13) |
| (b) two pairs | the other 23 | M5, M14, M26 (3) |

Node counts are in the log: each "no" took at most 1066 nodes and each first witness at most 474. The box check agrees on all
52 cases. It finds a witness in $[1,14]$ for every "yes" and none for every "no" (13+13 in mode (a), 23+3 in mode (b)).

**F(a,b), odd $3\le a\le b$, $n=a+b+2\le20$** (Part 3; F(3,3) = M16 by canonical form):

| | mode (b) | mode (a) |
|---|---|---|
| search yes | all 16 members | F(3,3), F(3,5), F(3,7), F(5,5), F(5,7), F(5,9), F(7,7), F(5,11), F(7,9), F(7,11), F(9,9) |
| undecided at 8000 nodes | none | F(3,9), F(3,11), F(3,13), F(3,15), all realizable by $A_4..A_7$; **F(5,13)** stays undecided |
| not realizable | none | none |

So every F(a,b) with $n\le20$ is realizable induced in mode (b). In mode (a), F(5,13) was the only member left undecided by this search and the explicit families below. The subsequent construction covers every odd $3\le a\le b$ in mode (a). [Three-length proof](INDUCED5.md)

## The explicit families

Label F(3,2m+1) as in `cover.family`: branch vertices $v_0,v_1,v_2,v_3$, the 3-path $v_0,v_4,v_5,v_3$ and the
$(2m+1)$-path $v_1\to v_2$.

**$B_m$, mode (b)** (`family_b`): the sums are $9m+5$ and $9m+8$; the lengths are $3m+2$ and $1$.
$v_0=6m+2$, $v_1=3m+3$, $v_2=3m$, $v_3=6m+5$, $v_4=6m+3$, $v_5=6m+4$. The long path is
$v_1,\;1,\;2,\;A_1,B_1,A_2,B_2,\dots,A_{m-1},B_{m-1},\;v_2$ with $A_k=3k$ and $B_k=9m+5-3k$.

**$A_m$, mode (a)** (`family_a`): the lengths are $\{1,3,8\}$ and $c=8m-1$.
$v_0=c+3$, $v_1=c+2$, $v_2=c$, $v_3=c+1$, $v_4=c+6$, $v_5=c-2$. The long path goes down from $v_1$ in steps of 8 to $c+2-8m=1$, then
by $+3,+3$ to $c+8-8m$, then up in steps of 8 to $v_2=c$.

**[computed]** For $m=1..20$ ($n$ up to 46), Part 4 recomputes the full induced edge set and finds it equal to
$E(F(3,2m+1))$. This holds for $B_m$ at every $m\le20$ and for $A_m$ at every $2\le m\le20$. $A_1$ fails ($v_5=5$ is at length 3 from $v_1=9$), and F(3,3) is
covered by the search witness instead.

**[proved on paper] $B_m$ is an induced realization of F(3,2m+1) for every $m\ge2$.** The sites split into a low part
$L=\{1,2\}\cup\{3k:1\le k\le m-1\}\subseteq[1,3m-3]$, a middle part $\{3m,3m+3\}$, a high part $[6m+2,6m+5]$ and the lane
$B=\{9m+5-3k\}\subseteq[6m+8,9m+2]$. They are distinct.
- *Length 1.* The only consecutive integers among the sites are $1,2,3$ ($v_1$'s path, edges $1\!-\!2$ and $2\!-\!3$) and
  $6m+2,\dots,6m+5$ (edges $v_0v_4,v_4v_5,v_5v_3$). Within $L$, $B$ and the middle the gaps are $3$. The gaps between parts are
  $3m-3\to3m$, $3m+3\to6m+2$ (gap $3m-1\ge5$) and $6m+5\to6m+8$, none of which is 1.
- *Length $3m+2$.* From $L$: $1\mapsto3m+3=v_1$ is an edge; $2\mapsto3m+4$ is not a site; $3k\mapsto3k+3m+2\in[3m+5,6m-1]$ holds
  no site. From the middle: $3m\mapsto6m+2$ gives $v_2v_0$ and $3m+3\mapsto6m+5$ gives $v_1v_3$, both edges. From the high part and
  from $B$: every image exceeds $9m+3>\max$.
- *Sums $9m+5$ and $9m+8$.* Pairs inside $L\cup$middle sum to at most $6m+3$. Pairs of $L$ with the high part sum to at most
  $9m+2$. Pairs among high$\,\cup B$ sum to at least $12m+5$. $\{1,2\}+B$ is $\equiv0,1\pmod3$, while both sums are
  $\equiv2$. $A_k+B_j=9m+5+3(k-j)$ hits exactly at $j=k$ (edge $A_kB_k$) and $j=k-1$ (edge $B_{k-1}A_k$). Middle plus high:
  $3m+(6m+5)$ gives $v_2v_3$, $(3m+3)+(6m+2)$ gives $v_1v_0$ and $(3m+3)+(6m+5)$ gives $v_1v_3$, while the other five sums lie in
  $\{9m+2,9m+3,9m+4,9m+6,9m+7\}$. Middle plus $B$: $3m+B_k=12m+5-3k$ hits $9m+8$ only at $k=m-1$ (edge $B_{m-1}v_2$) and $9m+5$
  only at $k=m$ (absent). $(3m+3)+B_k=12m+8-3k$ would need $k\in\{m,m+1\}$.

This list of edges is exactly the $2m+1+4+3$ edges of F(3,2m+1). For $m=1$, check $B_1$ directly; the computation does.

## What this means for P1/P2

- **[proved on paper]** In the induced model too, minimal non-h-perfect graphs of unbounded size (with $\Delta=3$) are realized,
  both by two recorded pairs ($B_m$) and, for every $2\le m\le20$ [computed], by three lengths. A disjoint packing of $o(m)$
  atoms therefore cannot become an $o(m)$ deletion set by deleting a bounded number of vertices per atom. Induced-ness was
  COVER's last structural hope for a size bound, and it does not supply one.
- The deletion step still needs one of COVER §4's routes. One is an Erdős–Pósa-type cover for odd-$K_4$ subdivisions (bad
  $K_4$'s), in the induced setting. The other uses terminal-graph structure that neither model encodes. The latter would have
  to rule out configurations like $B_m$, which uses two sums that differ by 3 and the length 1, with every site in
  $[1,9m+2]$. **[remark]**
- **[paper proof and exact computation]** Three lengths realize F(5,13) and every F(a,b) for odd $3\le a\le b$. [Construction and no-chord proof](INDUCED5.md)
- **[paper proof]** Two sums and two lengths induce every $F(a,b)$ for odd $5\le a\le b$, extending $B_m$ to all odd $3\le a\le b$. [Construction and no-chord proof](INDUCED_B.md)
