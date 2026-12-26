# MOBTERM_LK42: the 39-vertex piece of −24513 is h-perfect, and τ_nhp(F) ≤ 64

Erdős #530, BOUND P9cf (t-05f1d7573b). This note decides the smallest case left by [MOBTERM_LK36 §5](MOBTERM_LK36.md). $F$ is LK20's final graph for $L=10$ (2,403 sites, 3,077 edges). $T$ is `mobterm_lk32.T` (66 sites, $F-T$ h-perfect by [LK32](MOBTERM_LK32.md)). $P$ is the 39-vertex, 64-edge atom of $F-(T\setminus\{-24513\})$ through $-24513$. [Script](mobterm_lk42.py) · [Log](mobterm_lk42.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Outcome (a).**

- $P$ is h-perfect. [paper proof + exact computation + one cited theorem, §§1–2]
- $F-(T\setminus\{-24513\})$ is h-perfect. [same, §2]
- $F-(T\setminus\{-24513,20909\})$ is h-perfect, so $\tau_{\rm nhp}(F)\le 64$. [same, §3]

## 1. The edge lemma

For a graph $G$ let TSTAB$(G)$ be the set of $x\ge0$ with $x_a+x_b\le1$ for every edge and $x(C)\le(|C|-1)/2$ for every odd cycle $C$. $G$ is t-perfect if TSTAB$(G)=$ STAB$(G)$.

**Cited theorem** (Gerards–Shepherd, *The graphs with all subgraphs t-perfect*, SIAM J. Discrete Math. 11 (1998) 524–545; quoted as in [MOBTERM_TAU](MOBTERM_TAU.md)). A graph with no odd-$K_4$ subdivision (a subdivision of $K_4$ whose four triangles all become odd cycles) is t-perfect.

**Edge lemma [paper proof, using the cited theorem].** Let $G$ be a graph, $f=pq$, $e_1$, $e_2$ edges of $G$ with six distinct ends, such that

- (L1) $B=G-e_1-e_2$ (edges deleted) is connected and bipartite; in its 2-colouring both ends of $e_1$ have one colour, both ends of $e_2$ have one colour, and $p$, $q$ have different colours;
- (L2) $p$ is adjacent to both ends of $e_1$, and $q$ to both ends of $e_2$;
- (L3) $G-f$ (edge deleted) is connected and has an embedding in the sphere with exactly two odd faces.

Then $G$ is t-perfect.

*Proof.* By (L1) an odd cycle of $G$ uses exactly one of $e_1,e_2$.

*Step 1: $G-f$ is t-perfect.* Suppose $G-f$ contains an odd-$K_4$ subdivision. It cuts the sphere into four regions, each bounded by one of its four odd cycles. The lengths of the faces of $G-f$ inside a region sum to the length of the region's boundary mod 2, because every edge strictly inside is counted twice. So each region contains an odd face, giving at least four odd faces, against (L3). The cited theorem applies.

*Step 2: TSTAB$(G)=\{x\in$ TSTAB$(G-f):x_p+x_q\le1\}$.* Only rows of odd cycles $C$ through $f$ have to be derived. By the symmetry $(p,e_1)\leftrightarrow(q,e_2)$ let $C$ use $e_1$, and not $e_2$. Go round $C$ from $p$ through $q$, and let $s$ be the first end of $e_1$ reached and $s'$ the other, so $C=(p,q=m_1,m_2,\dots,m_r,s,s',\dots)$.

- By (L2) $ps$ is an edge. It is an edge of $B$, so $s$ and $q$ both have the colour opposite to $p$. The part of $C$ from $q$ to $s$ lies in $B$, so it has even length, i.e. $r$ is even.
- $C_1=(p,s,s',\dots)$, closed as in $C$, is an odd cycle with $|C|-r$ vertices. (It is a triangle if $s'$ is the last vertex of $C$.) It avoids $q$, so it does not use $f$.
- The edges $m_1m_2,\,m_3m_4,\dots,m_{r-1}m_r$ lie on $C$ and are not $f$, because $p$ is not among the $m_i$.

Adding the row of $C_1$ and these $r/2$ edge rows gives $x(C)\le(|C|-r-1)/2+r/2=(|C|-1)/2$. All rows used are rows of $G-f$.

*Step 3: the cut $x_p+x_q\le1$ creates no fractional vertex.* By Step 1, $Q=$ TSTAB$(G-f)$ is STAB$(G-f)$, whose vertices are the vectors $\chi_S$ of stable sets $S$ of $G-f$. By Step 2, TSTAB$(G)=Q\cap\{h\le1\}$ with $h(x)=x_p+x_q$. A vertex of this polytope is a vertex of $Q$, or the point where an edge $[\chi_S,\chi_{S'}]$ of $Q$ with $h(\chi_S)<1<h(\chi_{S'})$ meets $h=1$. In the second case $p,q\notin S$ and $p,q\in S'$. We show that $\chi_S,\chi_{S'}$ are then not adjacent on $Q$.

Let $H$ be the subgraph of $G-f$ induced on $S\triangle S'$. It is bipartite with sides $S\setminus S'$ and $S'\setminus S$, and $p,q\in S'\setminus S$. By (L2) and $p\in S'$, neither end of $e_1$ is in $S'$ (these edges are not $f$). An edge of $H$ has an end in $S'$, so $e_1\notin H$. In the same way $q\in S'$ gives $e_2\notin H$. So $H\subseteq B$. A path from $p$ to $q$ in $H$ would have even length, as both ends are on the same side of $H$, and odd length, as $p,q$ have different colours in $B$. So $p$ and $q$ lie in different components of $H$. Let $D$ be the component of $p$. Then $S\triangle D$ and $S'\triangle D$ are stable, $\chi_{S\triangle D}+\chi_{S'\triangle D}=\chi_S+\chi_{S'}$, and $\{S\triangle D,S'\triangle D\}\ne\{S,S'\}$ because $S\triangle D$ contains $p$ but not $q$. So the midpoint of $[\chi_S,\chi_{S'}]$ is also the midpoint of another segment of $Q$, and $[\chi_S,\chi_{S'}]$ is not an edge of $Q$.

So all vertices of TSTAB$(G)$ are 0/1. A 0/1 point satisfying the edge rows is a stable set of $G$, so TSTAB$(G)=$ STAB$(G)$. ∎

## 2. P is h-perfect

Number the sites of $P$ by 0..38 in increasing order. Take $f=20$–$29$ (−24704 ~ −22985), $e_1=19$–$21$, $e_2=28$–$30$.

**[exact computation]** The script checks (L1)–(L3) for $P$:

- $P-e_1-e_2$ is connected and bipartite with the colours required, and 19–20, 20–21, 28–29, 29–30 are edges.
- Every other edge joins $i$ to $i+1$ or $i+9$, so $P-f$ is drawn on a helical cylinder of circumference 9, with 19–21 passing below 20 and 28–30 above 29. The script takes this as a rotation system and traces all faces: $39-63+26=2$, so the embedding is spherical. Exactly two faces are odd, both triangles.
- $P$ contains no $K_4$ clique.

**Theorem.** $P$ is h-perfect. *Proof.* $P$ is t-perfect by the edge lemma. Its cliques have at most three vertices, so clique rows are edge and triangle rows. An odd-cycle row follows from the rows of edges, triangles and odd holes (split along a chord as in Step 2). So HSTAB$(P)=$ TSTAB$(P)=$ STAB$(P)$. ∎

**Corollary.** $F-(T\setminus\{-24513\})$ is h-perfect. Blocks avoiding $-24513$ are blocks of $F-T$ (LK32). The block through $-24513$ is glued along cliques from $P$ and one other atom, a clique [exact computation]. Gluing along cliques preserves h-perfection.

This fits the earlier evidence: $P$ contains a bad odd $K_4$ as a non-induced subgraph, so the cited theorem does not apply to $P$ itself. By Step 1 every odd $K_4$ in $P$ uses the edge $f$.

## 3. Returning 20909 as well: τ_nhp(F) ≤ 64

The argument below is the one cc-amber-ibis gives for 20909 alone in [MOBTERM_LK41 §2](MOBTERM_LK41.md). It is repeated in full, for a larger graph.

Let $G=F-(T\setminus\{-24513,20909\})$, $u=22628$, $v=23774$, $K=\{20336,20527,20718,20909,21482,21673,22055\}$, $A=K\cup\{u,v\}$ and $O=V(G)\setminus K$. Let $G'=F-(T\setminus\{-24513\})$, which is h-perfect by §2. $G'=G-20909$, and $O\subseteq V(G')$.

**Finite facts [exact computation].**

- (F1) $u\not\sim v$, and $u,v$ are the only vertices of $G$ outside $K$ with a neighbour in $K$.
- (F2) For $z\in\{20909,22055\}$, $u$–$z$–20336–$v$ is a path. In $O$, the only neighbour of $z$ is $u$ and the only neighbour of 20336 is $v$.
- (F3) $G[A]$ plus a new path $u$–$b$–$c$–$v$ is h-perfect and has no odd hole.
- (F4) $G[A]$ plus a new vertex $a$ adjacent to $u$ and $v$ is h-perfect. Its odd holes are exactly $\{a,u,z,20336,v\}$ for $z=20909,22055$.

**Theorem [paper proof from §2 and F1–F4].** $G$ is h-perfect.

*Proof.* Let $x\in$ HSTAB$(G)$. $G[O]$ is an induced subgraph of $G'$, and $G[A]$ of the graph in (F3), so both are h-perfect, and $x|_O$, $x|_A$ are marginal vectors of random stable sets. Let $I_O$, $I_A$ be the sets of possible values of $t=\Pr(u,v\text{ both chosen})$. They are non-empty compact intervals. Since $x_u,x_v$ and $t$ determine the joint law on $\{u,v\}$, a common value lets us couple the two random sets so that they agree on $\{u,v\}$. By (F1) their union is then a random stable set of $G$ with marginals $x$. So it is enough that $I_O\cap I_A\ne\emptyset$.

*$\min I_A\le\max I_O$.* Let $m=\max(0,x_u+x_v-1)$, a lower bound for every $t$. Choose $x_b\in[0,1-x_u]$ and $x_c\in[0,1-x_v]$ with $x_b+x_c=1-m$, which is possible as $1-m\le(1-x_u)+(1-x_v)$. The extended point satisfies all clique rows of the graph in (F3), and there are no odd-hole rows, so it comes from a random stable set. There "$b$ or $c$ chosen" has probability $1-m$ and excludes "$u,v$ both chosen", so $t\le m$. Hence $m\in I_A$.

*$\min I_O\le\max I_A$.* Let $t^*=\min(x_u,\,x_v,\,1-x_{20336}-x_{20909},\,1-x_{20336}-x_{22055})$.

- *$\max I_A\ge t^*$.* Put $x_a=1-x_u-x_v+t^*$. It is non-negative: clear if $t^*\in\{x_u,x_v\}$, and otherwise by the edge rows of $uz$ and $20336\,v$. The edge rows at $a$ say $t^*\le x_u$ and $t^*\le x_v$, and the two odd-hole rows of (F4) say $t^*\le1-x_{20336}-x_z$. So the extended point comes from a random stable set. There "$a$ chosen" excludes "$u$ or $v$ chosen", so $x_u+x_v-t\le1-x_a$, i.e. $t\ge t^*$.
- *$\min I_O\le t^*$.* This is clear if $t^*\in\{x_u,x_v\}$. Otherwise $t^*=1-x_{20336}-x_z$. By (F2) $G[O\cup\{z,20336\}]$ is $G[O]$ plus the path $u$–$z$–20336–$v$. For $z=22055$ it is an induced subgraph of $G'$, so it is h-perfect; for $z=20909$ it is isomorphic to that graph. So the restriction of $x$ comes from a random stable set. There "$z$ or 20336 chosen" has probability $1-t^*$ and excludes "$u,v$ both chosen", so $t\le t^*$. ∎

**Corollary.** $\tau_{\rm nhp}(F)\le64$, by $T_{64}=T\setminus\{-24513,20909\}$.

## 4. What is left

- **Put-backs from $T$.** LK36 proves that 11932, 13642, 14024 and 14606 cannot be returned. [MOBTERM_LK41 §1](MOBTERM_LK41.md) gives exact obstructions for the other 60 sites of $T_{64}$. So $T_{64}$ is the unique smallest subset of $T$ whose deletion leaves an h-perfect graph.
- **[open]** Exchanges (return some sites, delete others) that reach 63. Nothing here is a lower bound for $\tau_{\rm nhp}(F)$.
- **[open]** Whether the edge lemma certifies pieces of the $L=11$ host or of the 138-edge covers. It was not tried there.

## 5. What the script tests

- The hypotheses of the lemma for $P$, the atoms of $F-(T\setminus\{-24513\})$, and (F1)–(F4): complete and exact. h-perfection of the small graphs is LK30's enumeration of all HSTAB vertices (`hperfect_exact`, unchanged).
- **Samples only** (fixed seed), as a check on the proof in §1: Step 2's decomposition on 2,000 odd cycles of $P$ through $f$; Step 3's exchange on 2,000 pairs $S,S'$; HSTAB = STAB on 12 induced 13-vertex subgraphs of $P$ containing both triangles.
- Controls: a 10-vertex bad $K_4$ with exactly two one-coloured edges is not h-perfect, and no choice of $f,e_1,e_2$ and rotation system passes the hypothesis check. The prism on the two triangles passes and is h-perfect.

No Lean changes. Imported modules are unchanged. No LP, MILP or SAT solver is used in the check.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported F rebuild):

```sh
python3 -IB mobterm_lk42.py | cmp - mobterm_lk42.log
```

The run took 1:08 wall on a loaded 4-core machine, 1.29 GB peak RSS (`/usr/bin/time -v`); most of it is the rebuild of $F$. Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
