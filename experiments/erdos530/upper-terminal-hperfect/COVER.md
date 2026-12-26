# COVER: realized minimal non-h-perfect graphs have unbounded size (option (c))

Part P2 of PRIORITY t-1f7bae3081 (task t-da4d3209a9). [Script](cover.py) · [Log](cover.log)

**Question.** BOUND needs a deletion set of size $o(m)$ that leaves an h-perfect graph. A maximal packing of $t$ disjoint atoms gives one of size $f\cdot t$ if every minimal non-h-perfect graph that a terminal graph can realize has at most $f$ vertices. Does such an $f$ exist?

**Answer (option (c)).** No, not in the realization model of [REALIZE.md](../upper-marginal-sharp/terminal/REALIZE.md) (edge subsets of integer sites). There is a family $F(a,b)$ of minimal non-h-perfect graphs:

- on $a+b+2$ vertices for all odd $a,b\ge3$;
- each with maximum degree 3 and no triangle;
- realized by two recorded pairs for every size, so there is no bound $f$;
- realized by three lengths for every member tested.

Labels: **[paper proof]** means proved here or by a cited theorem. **[computed]** means checked exactly by `cover.py`, with the range stated. **[conjectured]** means neither.

## 1. The family

$F(a,b)$ starts from $K_4$ on branch vertices $0,1,2,3$. The edges $01, 02, 13, 23$ stay direct. The perfect matching $\{03, 12\}$ is subdivided: $0\to3$ becomes a path of odd length $a\ge3$ and $1\to2$ a path of odd length $b\ge3$. So $n=a+b+2$, $m=a+b+4$ and $\Delta=3$. Each of the four faces (triangles of $K_4$) contains exactly one long path, so all faces have odd length $a+2$ or $b+2$. The faces are induced cycles. $F(3,3)$ is REALIZE's **M16** (`GKCiSK`) (asserted by canonical form).

## 2. $F(a,b)$ is minimal non-h-perfect, for all odd $a,b\ge3$ [paper proof]

**(i) Clique rows are edge rows.** $F(a,b)$ is triangle-free. Its cycles are the 7 cycles of $K_4$: four faces of odd length $\ge5$, and three "quads" of even length ($4$, $a+b+2$, $a+b+2$). So the rows of $H(G)$ are $x\ge0$, $x_u+x_v\le1$ on edges, and $x(C)\le(|C|-1)/2$ on the four faces.

**(ii) A fractional vertex.** Put $x=1/3$ on the branch vertices. Along each long path, starting at its first end ($0$ or $1$), put $2/3,1/3,2/3,\dots,1/3$ on its $a-1$ (or $b-1$) interior vertices.

- Edge rows hold, since each edge sums to $1$ or $2/3$.
- Each face holds with equality. It has three branch vertices ($1$) and one path interior of total $(L-1)/2$, so $x(C)=(L+1)/2=(|C|-1)/2$ with $|C|=L+2$.

Count the tight rows: the 4 faces, plus the $a-1$ and $b-1$ path edges that sum to 1 (all edges of each path except its last). That is $4+(a-1)+(b-1)=n$ rows, and they determine $x$:

1. The tight path edges give each interior value from the path's first end $u$ as $1-x_u, x_u, 1-x_u,\dots$. The interior then sums to $(L-1)/2$ whatever $x_u$ is.
2. Each face row then reads $x_i+x_j+x_k=1$ for its three branch vertices.
3. The four equations $x_i+x_j+x_k=1$ force $x_0=\dots=x_3=1/3$.

So $x$ is a vertex of $H(G)$, and it is fractional, so $H(G)\ne\mathrm{STAB}(G)$. With $w$ the sum of the tight rows, $w\cdot x>\alpha_w$.

**[Lean-checked]** for $a=3$, $b=2m+1$, $m\ge2$ only: `ErdosSwarm/Erdos530FRows.lean` proves that $x$ satisfies every row (`inHStab_x`) and that $F(3,2m+1)$ is not h-perfect (`F_not_hPerfect`); other $F(a,b)$, and the minimality in (iii), are not covered by it.

**(iii) Every $G-v$ is h-perfect.** Every proper subgraph of a $K_4$-subdivision has cycle rank $<3$, unless it is the whole graph. So $G-v$ contains no $K_4$-subdivision and has no $K_4$ minor, which makes it series-parallel. Series-parallel graphs are t-perfect (Boulala–Uhry 1979; see Schrijver, *Combinatorial Optimization*, Ch. 68). $G-v$ is triangle-free, so its clique rows are edge rows. By TWO_LENGTHS.md step 4, its induced odd holes together with its edges imply every odd-circuit row. Hence $H(G-v)=$ the t-perfect relaxation $=\mathrm{STAB}(G-v)$.

**[computed]** `cover.py` checks (ii) and (iii) exactly for **all 81 members with $n\le40$** (every pair $3\le a\le b$, $a+b+2\le40$):

- $x$ satisfies every row;
- the tight rows have rank $n$;
- $w\cdot x>\alpha_w$, with $\alpha_w$ from an exact DP over the four branch vertices and the two paths;
- for $n\le22$, `census.check_point` independently re-checks every clique and every induced odd hole, and computes $\alpha_w$ by brute force;
- every $G-v$ reduces to nothing under series-parallel reductions, while $G$ does not;
- for $n\le12$, `realize.clip` also shows directly that $x$ is a vertex of $H(G)$ and every $H(G-v)$ is integral.

## 3. Two recorded pairs realize $F(2d-1,\,2d+3)$ for every $d\ge2$ [paper proof]

The construction uses sums $S, S+1$ and differences $d, D$. Reflections $R_1(y)=S-y$ and $R_2(y)=S+1-y$ satisfy $R_2R_1(y)=y+1$. A path that alternates the two sums is therefore a zigzag: it climbs one lane by $+1$ every two steps and descends a mirrored lane.

- **Branch vertices:** $p_0=P$, $p_1=P-d$, $p_2=S-P$, $p_3=S-P+d$. The direct edges are $01$ and $23$ (difference $d$), and $02$ and $13$ (sum $S$).
- **Path $0\to3$** (length $2d-1$): $R_2,R_1,R_2,\dots,R_2$. The sites are $P,P-1,\dots,P-d+1$ (even steps) and $S+1-P,\dots,S-P+d$ (odd steps). It ends at $p_3$.
- **Path $1\to2$** (length $2d+3$):
  1. a $+D$ step to $P-d+D$;
  2. the zigzag $R_1,R_2,\dots,R_1$ of $2d+1$ steps. Its sites are $P-d+D,\dots,P+D$ and $S-P-D+d,\dots,S-P-D$;
  3. a final $+D$ step to $S-P=p_2$.

The four site groups lie near $P$, $P+D$, $S-P-D$ and $S-P$, and each spans at most $d+1$ consecutive integers. With $D>2d$ and $S-P-D>P+D+d$ they are disjoint, and every site is distinct. The script uses $P=2d+1$, $D=4d+3$ and $S=2P+2D+4d+2$. The pairs are $(S,d)$ and $(S+1,D)$; REALIZE §2 doubles the sites if a parity match $s\equiv d$ is wanted. **[computed]** `realize.verify` checks every edge of these witnesses for $d=2,\dots,60$ (up to $n=244$). For example, $d=2$ gives $F(3,7)$ with sites $[5,3,37,39,38,4,14,28,15,27,16,26]$, sums $42,43$ and differences $2,11$.

**[computed]** `realize.search` finds witnesses for every member with $n\le20$ in mode (b), two pairs, and every member with $n\le16$ in mode (a), three lengths. In mode (a), F(3,11) already takes 68 044 search nodes, so larger $n$ was not searched. **[conjectured]** Three lengths realize every $F(a,b)$. The log's (a) witnesses mostly use the lengths $\{1,2,6\}$, which suggests an explicit pattern, but none is proved here.

## 4. The census: counts per size do not shrink to zero

| $n$ | minimal non-h-perfect, realizable in (b) | source |
|---|---:|---|
| 6 | 3 | REALIZE (accepted) |
| 7 | 1 (M4; M5 = $\bar C_7$ is not realizable) | REALIZE |
| 8 | 20 of 21 (not M26 = $W_7$) | REALIZE |
| 9 | 9 of the 10 with $\Delta\le6$ | REALIZE9 (t-b2ee6cff4b, submitted, not yet accepted) |
| $n\equiv0\pmod 4$, $n\ge12$ | $\ge1$ for every such $n$ (paper, §3: $F(2d-1,2d+3)$ has $n=4d+4$) | this note |
| even $n$, $8\le n\le20$ | $\ge\lfloor(n-4)/4\rfloor$, all members of $F$ (computed, §3) | this note |

**[computed]** (C) in the log: `realize.census_minimal` reproduces M1–M26 and identifies $F(3,3)$ as M16. Among all graphs on $\le8$ vertices there are exactly two triangle-free $K_4$-subdivisions with four odd faces: M16 = $F(3,3)$, and `G?LTMO`. In `G?LTMO` a perfect matching of $K_4$ stays direct and the other four edges are subdivided once; it is not among M1–M26, so it is h-perfect. This agrees with Gerards–Shepherd, for whom such even-subdivided odd-$K_4$s are t-perfect. It also shows that the parity pattern of $F$ matters, not just "odd $K_4$". The tests used on the family are realize's own `clip` and `census.check_point`, plus the paper criterion of §2.

From $n=8$ to $n=9$ the total drops (26 on $\le8$, 10 at $n=9$). It cannot keep dropping to zero: every $n\equiv0\pmod4$, $n\ge12$, has a realized member of $F$, and for even $n\le20$ every member is realized, giving $\lfloor (n-4)/4\rfloor$ distinct graphs (pairwise non-isomorphic, as the path lengths are invariants).

**Not done:** a full census of minimal non-h-perfect graphs at $n=10$ with $\Delta\le6$. REALIZE9 estimates more than 20 times its 14-minute run, which is outside this task's 15-minute limit.

## 5. What this means for the cover (BOUND)

1. **No size bound $f$.** In the edge-subset model, minimal atoms realized by two recorded pairs have unbounded size, even at $\Delta=3$ and with no triangle. A maximal packing of $t$ atoms therefore does not give a cover of size $f\cdot t$. **[paper proof]**
2. **The long atoms are classical obstructions.** $F(a,b)$ is an odd-$K_4$ subdivision (a "bad $K_4$" of Gerards–Shepherd), and for triangle-free graphs h-perfect = t-perfect. So the deletion step faces the t-perfection analogue of the odd-cycle Erdős–Pósa problem, and should not rely on a per-atom size bound. **[paper proof for the identification; the rest is a remark]**
3. **Remaining routes.** One is (b): a fractional or half-integral cover. Such a cover is plausible for subdivided $K_4$'s at bounded degree, since each atom of size $s$ in an $m$-edge graph with $\Delta\le6$ has $\Theta(s)$ edges. Then $t\le m/8$ disjoint atoms, but the cover cost is what matters. The other uses the terminal graph's extra structure, which edge-subset realization ignores: refinement thresholds, Sidon conditions, and the fact that the terminal graph is *induced* on its sites (every allowed pair is an edge). The zigzag of §3 occupies two lanes of consecutive sites $y, y+(s_2-s_1), \dots$, so in the induced graph the lane pairs at distance $d_i$ add chords. Whether long $F$-type atoms survive as *induced* subgraphs is not decided here. **[open]** (Route (b) on the Möbius hosts: [FRACCOVER.md](FRACCOVER.md) gives $\tau^*_{\rm nhp}\le k/2$ half-integrally for every odd $k$ and exactly $9/8$ at $k=3$, but $\tau^*_{\rm nhp}\ge k(k-1)/(2(2k-1))$ with $\nu_{\rm nhp}=1$ on EP4's two-pair hosts, so it is $\Theta(k)$ there.) This is the natural next task: an induced-realization check of $F(a,b)$, or a proof that the induced model bounds atom size.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB cover.py > cover.log
```

Stdlib Python, one process. It imports `realize.py` (and through it `census.py`, `graphs.py`) unchanged and refuses to run without assertions. The log is deterministic; timing goes to stderr only. One run took 2 min 47 s wall (peak RSS 18 MB); a second run reproduced `cover.log` byte for byte (`cmp`).
