# EP3 — are EP2's odd-$K_4$ atoms non-h-perfect? (Erdős #530, BOUND P9b, t-b343b50bea)

Follow-up to [EP2.md](EP2.md) (P9, t-a227601d8f). [Script](ep3.py) · [Log](ep3.log)

**Question.** EP2 measures $\tau$ for its family of odd-$K_4$ atoms in the Möbius-grid two-pair hosts. It never checks that those atoms are non-h-perfect, but BOUND needs $\tau$ over the minimal non-h-perfect induced subgraphs. EP2 §5 item 2 also leaves $\tau_{\rm family}\ge(k-1)/2$ open on paper.

**Answer.**
- **Every member is non-h-perfect.** That covers all $7+170+1183+4764=6124$ members of EP2's family in the hosts $k=3,5,7,9$. Each one carries an exact certificate [exact computation]. So $\tau_{\rm nhp}=\tau_{\rm family}=(k-1)/2$ for $k\le9$, with the same hitting sets.
- **No member is h-perfect.** The h-perfect odd-$K_4$ type `G?LTMO` (COVER §4) cannot occur in the hosts, because every routed path has length $\ge5$. So $\tau$ does not drop.
- **$\tau_{\rm family}\ge(k-1)/2$ inside $H=M(k,k)$ for every odd $k$** [paper proof, §3]. With EP2's upper bound this gives $\tau_{\rm family}=(k-1)/2$ in $H$, which closes EP2 §5 item 2. It uses a sub-family of "column" members, which `ep3.py` also finds inside EP2's family in every host.

Labels: **[paper proof]**, **[exact computation]**, **[conjectured]**, **[open]**.

## 1. The certificate

**Setup.** Let $U$ be a member. By `ep.check_atom`, $G[U]$ is a triangle-free subdivision of $K_4$ with four odd faces; `ep3.k4_structure` recovers its four branch vertices and six paths.

**The relaxation $H(G[U])$.** For a triangle-free graph the clique rows are the edge rows. A $K_4$ subdivision has exactly 7 cycles: the 4 faces and 3 "quads". A quad's length is the sum of two face lengths minus twice a shared path, so the quads are even. Therefore $H(G[U])=\{x\ge0,\ x_u+x_v\le1 \text{ on edges},\ x(F)\le(|F|-1)/2 \text{ on the 4 faces}\}$. For $k\le5$, `census.holes` re-checks that the only induced odd holes are the four faces.

**The point.** Choose a stable set $Z$ (the "heavy" vertices) with $|Z\cap F|=(|F|-3)/2$ on every face $F$. Put $x=1/3$ off $Z$ and $x=2/3$ on $Z$. Then:
- every edge row holds, because $Z$ is stable;
- every face row is **tight**: $x(F)=|F|/3+|Z\cap F|/3=(|F|-1)/2$;
- $x$ is fractional.

**The weight.** Let $w$ be the sum of the rows tight at $x$; it is an integer vector. `cover.alpha_dp` computes $\alpha_w$ exactly (16 branch states, then a DP along each path). `ep3.certify` asserts $w\cdot x>\alpha_w$. So $x\in H(G[U])\setminus\mathrm{STAB}(G[U])$, and $G[U]$ is not h-perfect.

For $|U|\le22$, `census.check_point` re-checks the point independently, with all cliques, all odd holes and a brute-force $\alpha_w$. In the log this applies to the Part 0 controls.

**Existence of $Z$ [paper proof].** The parity pattern of an odd-$K_4$ is the set $E'$ of $K_4$-edges whose paths are even. Every triangle meets $E'$ evenly, so $E'$ lies in the cut space of $K_4$. That leaves three types: **all-odd** ($E'=\emptyset$), **star** (the three edges at a vertex $a$), and **C4** (a 4-cycle, whose complement is a matching $\{ad,bc\}$).

Take the branch part of $Z$ to be $B=\emptyset$, $\{a\}$, or $\{a,d\}$ respectively; the last needs path $ad$ to have length $\ge3$. Fill each path interior greedily with as many heavy vertices as fit next to its heavy ends. If a path of length $\ell$ has $e$ heavy ends, it receives $\lceil(\ell-1-e)/2\rceil=(\ell-1)/2+\delta$ heavies, where:
- odd $\ell$: $\delta=0,0,-1$ for $e=0,1,2$;
- even $\ell$: $\delta=+\tfrac12,-\tfrac12,-\tfrac12$ for $e=0,1,2$.

The face condition $|Z\cap F|=(|F|-3)/2$ becomes $|B\cap F|+\sum_{p\subset F}\delta_p=0$. Check each type:
- **All-odd:** $0+0=0$.
- **Star**, faces through $a$: $1-\tfrac12-\tfrac12=0$.
- **Star**, the face avoiding $a$: $0$.
- **C4**, faces $abc$ and $bcd$: $1-\tfrac12-\tfrac12+0=0$.
- **C4**, faces $abd$ and $acd$: $2-\tfrac12-\tfrac12-1=0$.

So $x\in H(G[U])$ for every triangle-free odd-$K_4$ except the C4 type in which **both** matching paths have length 1. That exception includes `G?LTMO`, which `realize.clip` shows is h-perfect.

**$w\cdot x>\alpha_w$.** This part is a [paper proof] for the all-odd type, as follows.
- With $B=\emptyset$, every path $u\to v$ has all edges tight except its last.
- Suppose a stable set $S$ meets every tight row with equality. Then $S$ alternates along each path, so $u\in S\Rightarrow v\notin S$. Hence $S$ contains at most one branch vertex.
- A path has a "gap" (an edge with both ends outside $S$) exactly when both of its ends are outside $S$.
- Every face needs exactly one gap. But a face avoiding $S$'s branch vertex, or any face if $S$ has none, has three gaps. That is a contradiction.

For the star and C4 types, $w\cdot x>\alpha_w$ is [exact computation], per member, by `cover.alpha_dp`. This agrees with the Barahona–Mahjoub / Gerards–Shepherd description of t-perfect $K_4$ subdivisions, but that theorem is recalled here, not re-derived. h-perfect = t-perfect on triangle-free graphs. [EP3C.md](EP3C.md) now proves $\alpha_w=w\cdot x-1$ on paper for all three types and checks it exactly for all path lengths $\le9$.

## 2. Results [exact computation]

| host | $n$ | members | types (all-odd / star / C4) | certified non-h-perfect | $\tau_{\rm family}$ | $\tau_{\rm nhp}$ | $\tau_f$ (both) | column members | $\tau_{\rm col}$ |
|---|---|---|---|---|---|---|---|---|---|
| $M(3,3)$ | 161 | 7 | 0 / 4 / 3 | 7 | 1 | 1 | 1.0000 | 3 | 1 |
| $M(5,5)$ | 487 | 170 | 24 / 84 / 62 | 170 | 2 | 2 | 1.6000 | 20 | 2 |
| $M(7,7)$ | 989 | 1183 | 176 / 584 / 423 | 1183 | 3 | 3 | 2.2245 | 63 | 3 |
| $M(9,9)$ | 1667 | 4764 | 700 / 2360 / 1704 | 4764 | 4 | 4 | 2.8532 | 144 | 4 |

- $\tau_{\rm nhp}$ is an exact MILP (`ep.solve_pack_cover`), with the hitting set re-verified on integers; the hitting sets are in the log.
- $\nu_{\rm nhp}=1$, and $\nu\le1$ holds over all non-bipartite subgraphs (EP2 §2).
- **Part 0 controls.** The certificate search finds a certificate for $F(3,3)$, for a C4 type with long matching paths, for a star type, and for an all-odd type. It correctly finds none for `G?LTMO`. Where $n\le13$, `realize.clip` agrees: $H(G)$ has fractional vertices exactly when a certificate exists.

**Item (c).** No member is h-perfect. Every host path has odd length $\ge5$, so the only failing case of §1 (C4 with both matching paths of length 1) never arises, and $\tau$ does not drop. Inside $H$ itself such members do exist: the column members with $c_1=0$, $c_2=L-1$ have both matching paths equal to closure edges. They only matter for $H$, not for the hosts.

## 3. $\tau_{\rm family}\ge(k-1)/2$ in $H=M(k,k)$ for all odd $k$ [paper proof]

**The column family.** Its members are a row-pair loop $A_a$ (rows $a$ and $a'=k-1-a$, for $0\le a<(k-1)/2$) together with the two column segments $(a,c)\dots(a',c)$ for columns $c_1<c_2$.
- The branch vertices $w_0=(a,c_1)$, $w_1=(a,c_2)$, $w_2=(a',c_1)$, $w_3=(a',c_2)$ appear on $A_a$ in this cyclic order. The chords $w_0w_2$ and $w_1w_3$ cross, so the member is a $K_4$ subdivision.
- The arcs $w_0w_1$ and $w_2w_3$ have length $c_2-c_1$. The arcs $w_1w_2$ and $w_3w_0$ have length $L-(c_2-c_1)$, since they pass through a closure edge. Each chord has length $k-1-2a$.
- Every face has two arcs of different types plus one chord, so its length is $L+k-1-2a$, which is odd. (`ep2.verify_k4` asserts this for every member.)

**The column family is a sub-family of EP2's.** EP2's `family` takes the 4-tuple $(c_1,c_2,c_3,c_4)=(c_1,c_2,c_1,c_2)$ with order 0. `parity_path` then returns the shortest $w_0$–$w_2$ walk of the required parity whose interior avoids $A_a$.
- The straight column has length $a'-a$ and the required parity, because the faces are odd.
- Any path that stays in rows $a+1..a'-1$ needs $a'-a$ vertical steps, so it has length $\ge a'-a$, with equality only for the straight column.
- A path through the outer rows needs a closure edge plus horizontal travel to column $L-1$ and from column $0$. That costs at least $L+2>a'-a$.

So $X$ is the straight column, and likewise $Y$ (the other column is disjoint from it). [paper proof; `ep3.py` also finds every column member in EP2's host family for $k\le9$]

**Lower bound.** Let $|Z|\le(k-3)/2$.
- The $(k-1)/2$ loops $A_a$ are disjoint, so some $A_a$ avoids $Z$.
- Each vertex of $Z$ lies in at most one column, so at least $k-(k-3)/2\ge2$ columns avoid $Z$.
- That loop and two such columns form a column member disjoint from $Z$.

Hence $\tau_{\rm col}\ge(k-1)/2$, and so $\tau_{\rm family}\ge\tau_{\rm col}\ge(k-1)/2$. With EP2 §3 (one vertex per loop) this gives $\tau_{\rm family}=\tau_{\rm col}=(k-1)/2$ in $H$. ∎

**Lifting to the host.** Column members map to induced odd subdivisions in the host. Odd subdivision keeps every face odd and puts the members in the C4 type with long matching paths, so $x\in H(G[U])$ by §1 [paper proof]. A host-level statement for all $k$ still needs two things:
1. EP2 §5 item 1, the embedding for all $k$ [open on paper];
2. $w\cdot x>\alpha_w$ for long C4-type members on paper. It is [exact computation] for all 230 column members with $k\le9$, and recalled from the Barahona–Mahjoub / Gerards–Shepherd theorem in general.

## 4. What this means for EP2 §4

EP2 §4 conjectures that there is no $f$ with $\tau\le f(\nu,\Delta)$ on two-pair hosts. **The conclusion survives when restricted to non-h-perfect atoms**, which is the family BOUND actually needs.
- For $k\le9$: $\nu_{\rm nhp}=1$ and $\tau_{\rm nhp}\ge(k-1)/2$ at $\Delta=4$ [exact computation + EP2 §2 paper proof].
- For all odd $k$: the claim reduces to EP2 §5 item 1 (the embedding) plus the paper step $w\cdot x>\alpha_w$ for long C4-type odd-$K_4$s. Until both are done it remains **[conjectured]**. [EP4.md](EP4.md) (P9d) now proves the embedding for all odd $k$ (with $B=13k$) and lifts §3's count to the host, so the claim is conditional only on P9c (t-4043da80f3).

EP2 §6's reading is unchanged: these hosts have $\tau\le k=O(\sqrt n)$, so they do not threaten an $o(n)$ deletion set. What they show is that any bound for terminal graphs must use the scale ($B$, or the window count $w$), not just $\nu$ and $\Delta$.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB ep3.py > ep3.log
```

- **Cost:** one run took 3 min 08 s wall with peak RSS 463 MB (`/usr/bin/time -v`). Most of the time goes to the $k=9$ host, which takes 143 s.
- **Reproducibility:** a second run reproduced `ep3.log` byte for byte (`cmp`).
- **Dependencies:** stdlib plus scipy (through `ep.solve_pack_cover`). It imports `ep.py`, `ep2.py`, `cover.py`, `realize.py` and `census.py` (terminal-census) unchanged.
- **Determinism:** the output is deterministic. Timings go to stderr only, and the script refuses to run without assertions.
