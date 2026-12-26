# MOBTERM_TAU6 — toward τ_nhp ≥ k−1 for every odd k: two explicit odd-K4 families, what they leave, and the k=11 transfer (Erdős #530, BOUND P9ac, t-cffc6c2c22)

Follow-up to [MOBTERM_TAU5.md §4](MOBTERM_TAU5.md) and [MOBTERM_TAU4.md §4](MOBTERM_TAU4.md) (the all-odd-$k$ item). [Script](mobterm_tau6.py) · [Log](mobterm_tau6.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer: option (c)**, plus the transfer. Two explicit bent odd-face $K_4$ families (Lemma F) settle every set $T$ of $k-2$ H-sites that misses a mirror pair of rows or both boundary columns. Up to ${\rm Aut}(H)$ this covers **all of $k=3$** [paper proof], all but **360 of 2,300** sets at $k=5$ and all but **217,728 of 1,906,884** at $k=7$ [exact computation]. The smallest missing statement is Lemma M° (§3). The simplest pigeonhole route, a two-row/two-column frame, fails. The exact frame table is in §2. **The $k=11$ integral transfer is now settled:** the universal factor satisfies $c\ge10$ [paper proof + cited exact] (§4).

Notation. $H=M(k,k)=$ `ep2.mobius(k,k)`, sites $(r,c)$ with $0\le r,c<k$. It has grid edges and the $k$ closure edges $(r,k-1)(k-1-r,0)$. Rows $r$ and $k-1-r$ form a **mirror pair** for $r<m=(k-1)/2$.

## 1. Two facts used throughout [paper proof]

- **Parity.** Colour $(r,c)$ by $r+c \bmod 2$. Grid edges change the colour. A closure edge keeps it, since $r+k-1\equiv k-1-r\equiv r$ ($k$ odd). So a closed walk's H-length, or that of a path whose ends have the same colour, is congruent mod 2 to the number of closure edges it uses. (`parity_lemma`, asserted for $k=3..9$.)
- **Odd-face $K_4$, restated.** Every $K_4$ subdivision is a cycle $C$ through its four branch vertices $x_1,x_2,y_1,y_2$ (in this cyclic order, arcs $a,b,c,d$), plus two crossing $C$-paths $P_1=x_1y_1$ and $P_2=x_2y_2$. Its faces have parities $a+b+P_1$, $b+c+P_2$, $c+d+P_1$ and $d+a+P_2$. So **it is odd-face iff $C$ is even and $P_1\cup(a\cup b)$ and $P_2\cup(b\cup c)$ are odd cycles.** Proof: faces 1 and 3 sum to $C+2P_1$, so $C$ is even. Conversely, if $C$ is even then $c+d\equiv a+b$ and $d+a\equiv b+c$.

By [MOBTERM_TAU4 §4](MOBTERM_TAU4.md) (EP3 §1 certificates plus the domination of path interiors by path ends), $\tau_{\rm nhp}(G[X])\ge k-1$ follows from **(M):** *for every set $T$ of $k-2$ H-sites, $H-T$ contains an odd-face $K_4$ subdivision.* An automorphism of $H$ preserves H-lengths, so it maps odd-face $K_4$s to odd-face $K_4$s. Hence (M) for $T$ follows from (M) for any $g(T)$, $g\in{\rm Aut}(H)$, with $|{\rm Aut}(H)|=2k$ (`mobterm_tau3.automorphisms`, imported).

## 2. The frame route and Lemma F

**Pigeonhole [paper proof].** $|T|=k-2$ misses at least two rows and at least two columns. The *frame* $F(r_1,r_2,c_1,c_2)$ consists of those two free rows (row edges), those two free columns (column edges), and every closure edge with both ends among them. It is a subgraph of $H-T$.

**The bare frame fails [exact computation].** `find_odd_k4` is an exhaustive search: every branch 4-set of frame vertices of degree ≥3, and every choice of six internally disjoint simple frame paths, with face parity checked as soon as a face is complete. It is self-tested against an unpruned brute force on 300 random graphs with random edge parities (agreement asserted, 46 with an odd $K_4$). Every witness it returns is re-verified in $H$ by `ep2.verify_k4` and asserted to lie in the frame.

| $k$ | frames | with an odd-face $K_4$ | without | max search nodes |
|---:|---:|---:|---:|---:|
| 3 | 9 | 5 | 4 | 46 |
| 5 | 100 | 40 | 60 | 483 |
| 7 | 441 | 141 | 300 | 3,122 |
| 9 | 1,296 | 344 | 952 | 28,106 |

So "two free rows and two free columns" alone does not imply (M). (At $k=11$ the same search takes about 90 s more and gives 685 of 3,025. It is not in the committed run, to keep the rerun short.) In every $k$ of the table, **no failing frame has mirror rows $r_1+r_2=k-1$, and none has columns $\{0,k-1\}$**. Lemma F proves both on paper.

**Lemma F [paper proof; checked exactly for $k=3..25$].**

- **(i) Mirror rows.** Let $r<r'=k-1-r$ be free rows and $c_1<c_2$ free columns. Take $x_i=(r,c_i)$ and $y_i=(r',c_i)$. Let $C$ = row $r$ + closure $(r,k-1)(r',0)$ + row $r'$ + closure $(r',k-1)(r,0)$. It uses 2 closure edges, so it is even. Its cyclic order is $x_1,x_2,y_1,y_2$. $P_i$ is column $c_i$ between rows $r$ and $r'$, with no closure edge. The cycle $P_1\cup(x_1\to x_2\to y_1)$ goes along row $r$ to column $k-1$, through one closure edge, then along row $r'$ to $c_1$. It uses exactly one closure edge, so it is odd. The same holds for $P_2$. So by §1 the subdivision is odd-face.
- **(ii) Boundary columns.** Let columns $0$ and $k-1$ be free and $r_1<r_2$ free rows. Take branch vertices $(r_1,0)$, $(r_2,0)$, $(r_1,k-1)$, $(r_2,k-1)$. Let $C$ = column 0 + closure $(k-1,0)(0,k-1)$ + column $k-1$ + closure $(k-1,k-1)(0,0)$. It uses 2 closure edges, so it is even. $P_i$ is row $r_i$ (full row, no closure edge). The cycle through $P_1$ and the arc down column 0, across the closure edge $(k-1,0)(0,k-1)$ and down column $k-1$ to $(r_1,k-1)$ uses one closure edge. The same holds for $P_2$. So it is odd-face.

Both families are built explicitly (`family_mirror`, `family_boundary`) and verified by `ep2.verify_k4` inside their frames for every parameter choice at $k=3,5,\dots,25$: 14,196 odd-face $K_4$s [exact computation]. The proofs need only $k\ge3$ odd.

**Lean (P9cl):** the parity fact of §1 and Lemma F (i), (ii) are Lean-checked for every odd $k$ in [`ErdosSwarm/Erdos530MobiusGrid.lean`](../../../ErdosSwarm/Erdos530MobiusGrid.lean); (M) itself is not. **Lean (P9cm):** the strip shift, the reduction to a free mirror pair or two free adjacent columns, and (M) at $k=3$ are Lean-checked in [`ErdosSwarm/Erdos530MobiusShift.lean`](../../../ErdosSwarm/Erdos530MobiusShift.lean); (M) for $k\ge5$ is not.

**What Lemma F covers [exact computation].** `leftover(k)` enumerates every set $T$ of $k-2$ H-sites. It counts those with no free mirror pair and a site in column 0 or $k-1$ (Lemma F does not apply), and those for which no image $g(T)$, $g\in{\rm Aut}(H)$, is covered:

| $k$ | sets $T$ | not covered by F | not covered by F after any automorphism |
|---:|---:|---:|---:|
| 3 | 9 | 4 | **0** |
| 5 | 2,300 | 1,112 | 360 |
| 7 | 1,906,884 | 819,764 | 217,728 |

**Corollary [paper proof].** $\tau_{\rm nhp}\ge2=k-1$ at $k=3$ follows from Lemma F and Aut alone, with no hitting-set search. This re-derives MOBTERM_TAU2's $k=3$ value on paper.

## 3. The smallest missing statement [open]

By §§1–2, (M) for all odd $k$ is equivalent to:

> **Lemma M° [open].** Let $k\ge5$ be odd and let $T$ be a set of $k-2$ H-sites such that, for every $g\in{\rm Aut}(H)$, $g(T)$ meets a row of every mirror pair $\{r,k-1-r\}$ and meets column $0\cup$ column $k-1$. Then $H-T$ contains an odd-face $K_4$ subdivision.

Such $T$ spend at least $(k-1)/2$ sites on the mirror pairs in every Aut-image. Their free rows are then the middle row $m$ (an odd cycle by itself, with one closure edge) and rows from pairwise different mirror pairs. A natural next family uses the middle row as $P_1$ against an even $C$ built from two free columns and two non-mirror free rows, joined through a closure edge. Exactly 360 sets ($k=5$) and 217,728 ($k=7$) remain for it. They are counted in `mobterm_tau6.log` but not yet listed or tested. That is the next step: run `find_odd_k4` on $H-T$ (not just on the frame) for the 360 sets at $k=5$, and classify the witnesses.

**Update (P9ag):** [MOBTERM_TAU7](MOBTERM_TAU7.md) does this. It characterises these sets (mirror-pair cover plus a column vertex cover of $C_k$). It settles Lemma M° exactly at $k=5$ (36 orbits) and $k=7$ (15,552 orbits) with replayed witnesses, and proves a middle-row family (Lemma G). What is left for all odd $k$ is its Lemma M°° [open].

**Cost of the rows tried.**
- The two-row/two-column frame: exhaustive, at most 28,106 nodes per frame at $k=9$. It fails on 952 of 1,296 frames (table above), so it is ruled out as the whole proof.
- Option (b), $k=13$ by MOBTERM_TAU5's method: **not run**. The case-$r_1$ node count grew from 687,447 ($k=9$) to 234,305,617 ($k=11$), a factor of about 340. The masks would need more than 128 bits (169 sites). The $k=11$ run already took 18:13. A $k=13$ run at the same growth would be about two orders of magnitude longer [estimate, not measured], far above this task's 10-minute rerun budget.

## 4. The $k=11$ integral transfer [paper proof + cited exact]

The universal factor satisfies $c\ge10$.

- **Same core.** [MOBTERM_LK2](MOBTERM_LK2.md) builds its terminal graph on the core of `ep2.embed_mobius(11,11,9,5,5,30,5)`. That is the $G[X]$ of [MOBTERM_TAU5](MOBTERM_TAU5.md), which uses the same call with the same seed. `embed_mobius` is deterministic.
- **Components.** MOBTERM_LK2 §2 checks the following. The queries insert exactly the four classes: 10,816 edges, of which 2,583 lie on $X$. These are the core's $425+425+200+1533$ edges. The pad edges are vertex-disjoint and avoid $X$, and the dummy has degree 0. So the terminal graph $\Gamma$ is the disjoint union of $G[X]$, a matching, and an isolated vertex [cited exact; MOBTERM_LK §3 paper proof].
- **Lower bound.** Let $S$ be a set with $\Gamma-S$ h-perfect. Then $G[X]-(S\cap X)$ is an induced subgraph of $\Gamma-S$, so it is h-perfect too. By MOBTERM_TAU5 §2, $|S|\ge|S\cap X|\ge\tau_{\rm nhp}(G[X])=10$ [exact computation, accepted P9w].
- **Upper bound.** Delete the 10 vertices of MOBTERM_TAU2 §1 from $X$. The rest of $\Gamma$ is h-perfect: a disjoint union of h-perfect graphs is h-perfect, since the stable set polytope of a disjoint union is the product of the parts' polytopes, and each clique, odd-hole and nonnegativity inequality lives in one component. So $\tau_{\rm nhp}(\Gamma)=10$.
- **$\nu_{\rm nhp}(\Gamma)=1$** (MOBTERM_LK2 §3 [paper proof + cited exact]). So any universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs needs **$c\ge10$**.

MOBTERM_LK2 l.56 and MOBTERM_TAU5 §3 now point here.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau6.py > mobterm_tau6.log      # about 1 min wall (56 s at host load ~8), deterministic; timings on stderr
```
Two runs gave byte-identical logs (`cmp`). The script refuses to run without assertions. It imports `ep2.py` and `mobterm_tau3.py` unchanged (`mobterm_tau3` needs NumPy/SciPy). No Lean changes.
