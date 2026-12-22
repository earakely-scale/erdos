# Heavy-pair wheels after two refinements in a row (Erdős #530, P1f)

**[Paper proof]** For every sufficiently large $M$ write $m=\sqrt M$, $l=\lceil m^{1/4}\rceil$, $L=\lceil m^{1/8}\rceil$, and let $T=T_4$, $T_5$ be the rule-4 and rule-5 thresholds of the second refinement at level $L$ (final table: $T=16L^2$, $T_5=1024L^3$; ordinary: $L^2$, $L^3$). There are $C\subseteq[1,M]$ and a Sidon target $I\subset C$ such that

1. the ordinary lexicographic refinement of $(C,I)$ at level $l$ is idle: one step, $U_1=C$, $F_1=\emptyset$, no edges;
2. the refinement of $(U_1,I)$ at level $L$ outputs at least $t\ge m^{19/24}/200$ (final second table; $t\ge m^{19/24}/2100$ for the ordinary one) vertex-disjoint induced five-wheels, every edge of which is a heavy pair added by rule 4 on a No, with no edge leaving any wheel.

So $d_h\ge t=\Omega(m^{19/24})$ on genuine two-stage outputs. Compare: BOUND §2 gives $t=m/160$ for a single refinement on arbitrary inputs. BOUND §4 (2) shows such inputs cannot come from a preceding output inside one width-$O(m)$ interval (at most $O(m^{7/8})$ rich labels there). DENSITY2 gives $\Theta(m^{19/24}(\log m)^{-1/3})$ for one refinement. Here the exponent $19/24$ is reached on two-stage outputs, without the log loss. The $t$ wheels are spread over $[1,m^2/8]$, so each width-$O(m)$ interval holds $O(1)$ of them in expectation, which is consistent with (2). Whether $\Theta(m)$ is possible on full-chain outputs stays **[open]**; §6 gives a [heuristic] obstruction for this kind of construction.

Thresholds and rule order are those of [reach_fastrefine.py](../upper-marginal-sharp/terminal/reach_fastrefine.py): rule 4 (pair load $\ge T_4$, pair not inside $I$) is tried before rule 5 (vertex load $\ge T_5$), and the least eligible query is taken in lexicographic order. "Active" means: no edge inside and no stored triple. [Rule table](../upper-canonical-deletion/NOTES.md) · [BOUND](BOUND.md)

## 1. Construction

All constants refer to large $m$.

1. **Ruler set.** For $n=6p$ ($p\ge7$ prime) let $q$ be the least prime $\ge n$ and $D'=\{d_i=(20q+1)i+10(i^2\bmod q): i<n\}$. As in BOUND §1, $D'$ is Sidon including doubles. Since $q<2n$ (Bertrand), $\operatorname{span}(D')\le(20q+1)(n-1)+10(q-1)<41n^2$. (The checker asserts the exact span at its sizes.) Write $G=D'-D'$.
2. **Packing.** $S_{a,b}=(6((a+bk)\bmod p)+k)_{k<6}$ for $a,b\in\mathbb Z_p$. Two of these $p^2$ index 6-sets share at most one index (the line through two points is unique). Since $D'$ is Sidon, each gap in $G\setminus\{0\}$ comes from a single index pair, so it lies in at most one wheel pair.
3. **Groups.** Group $(a,b)$ is the wheel $W=x_{a,b}+D'[S_{a,b}]$ (slots $0..4$ the rim in cyclic order, slot 5 the hub; 10 edges, 5 diagonals) plus 10 boosters $\{\beta,\beta+g\}$, one per edge gap $g$. Put $R=M/4$. Wheel bases are independent uniform in $[1,R/2-\operatorname{span}]$, booster bases in $[R/2,R-\operatorname{span}]$. $N=26p^2$ core sites in total.
4. **Helpers.** $H=\{K+cz+d: z\in Z_0,\ d\in D'\}$, where $Z_0$ is a ruler set of size $T-1$ (Sidon including doubles, span $<41T^2$), $c=4\operatorname{span}(D')+3>2\operatorname{span}(D')$ and $K=2R+1$. Then $c<165n^2$ and $\max H\le 2R+1+165\cdot41\,n^2T^2+41n^2\le M$, since $n^2T^2=O(m^{19/24+1/2})$.
5. **Target.** $I$: rim slots 0 and 2 of the surviving wheels, pruned greedily to a Sidon set (including doubles). $I$ contains no wheel pair or booster pair ($0,2$ is a diagonal), so every rule-4 query on a core pair is answered No. No size of $I$ is claimed; see §7.
6. **Size.** Pick $t_0=\lfloor 0.041\,m^{19/24}\rfloor$ for the final second table ($t_0=\lfloor 0.0040\,m^{19/24}\rfloor$ for the ordinary one) and $p$ the largest prime with $p^2\le t_0$. Bertrand gives $p^2>t_0/4$.

## 2. Designed loads [paper proof]

Helper-only four-sets are exactly the rectangles $\{z+d_a,z+d_b,z'+d_a,z'+d_b\}$ ($z\ne z'$, $a\ne b$). Indeed, a pair sum or gap of helpers splits uniquely into a $cZ_0$ part and a $D'$ part because $c>2\operatorname{span}$, and both sets are Sidon including doubles. So a helper pair inside a translate, $\{z+d_a,z+d_b\}$, has $T-2$ helper four-sets, and it is completed by every core pair with gap $|d_b-d_a|$. At a wheel-edge gap these are the wheel edge and its booster, so that helper pair starts at load $T$. At a diagonal gap its load is $T-1$, and at any other gap of $G$ it is $T-2$ (G-hits removed, §3).

A *designed* four-set is a wheel edge with its booster, or a wheel/booster pair with a helper pair of the same gap. Designed loads: wheel edge $T$ ($T-1$ helper translates plus its booster), diagonal $T-1$, booster $T$. Each core site meets at most 5 edges, 2 diagonals and 1 booster, so its designed load is $\le 8T$.

## 3. Strays and alteration [paper proof]

A *stray* is a four-set meeting the core that is not designed.

(a) **Core-only strays at a site $x$.** Take a four-set $\{x,a,b,c\}$ with a sum equation. Write each site as base plus offset. If the bases cancel, the four sites lie in two blocks and pair up as equal offset gaps. $D'$ is Sidon and the packing is linear, so that is an edge and its booster, a designed four-set. Otherwise some base has coefficient $\pm1$ or $\pm2$. Conditioning on the other bases, the equation holds with probability $\le 4/R$. Over the $\le N^3/6$ triples and 3 pairings, $\mathbb E[\text{core strays at }x]\le 2N^3/R$. (A uniform model gives $\approx N^3/(3R)$ per site; the earlier draft's Monte Carlo agreed.)

(b) **Core–helper strays.** A core pair $\{x,y\}$ in *distinct blocks* (any two blocks: two groups, or a wheel and one of its own boosters, or two boosters of one group; cx-brisk-tern 63406) with helper pair $\{h,h'\}$, $h'-h=y-x$. The two bases are independent, so the estimates below hold for every such pair. Write $y-x=c(z'-z)+(d_b-d_a)$. The split is unique, so:
   - $y-x\in c(Z_0-Z_0)$, $z\ne z'$: load $n$ — *exact hit*;
   - $y-x\in G\setminus\{0\}$ ($z=z'$): load $T-1$ — *G-hit*;
   - otherwise: load $\le1$.

   Sums $x+y=h+h'$ are impossible: $x+y\le2R<K\le h$. A four-set with exactly one helper $h$ would give $h=\pm x\pm y\pm z$ with core $x,y,z$, so $h\le 2R<K$; with three helpers it would give a core site $x=h+h'-h''\ge K-\operatorname{span}(H)>R$, since $\operatorname{span}(H)=O(m^{19/24+1/2})=o(R)$. Both are impossible. Pairs inside one block have gap in $G$ and are treated in §2 and §4. $c(Z_0-Z_0)$ has $<T^2$ values and $G$ has $<n^2$. So the expected number of exact hits is $\le N^2T^2\cdot4/R=O(m^{19/12+1/2-2})=O(m^{1/12})$, and of G-hits $\le N^2n^2\cdot4/R=O(m^{19/12+19/24-2})=O(m^{3/8})$. Both are $o(t_0)$. The load-$\le1$ kind has $<2T^2n^2$ target values. Its expected contribution to the stray load of one site is $\le N\cdot2T^2n^2\cdot4/R=O(m^{1/12})=o(T_5)$, and it is added to the site stray load below.

(c) **Pair strays** (amber-ibis, 62790). A diagonal sits at $T-1$, so one stray on it makes rule 4 fire. For a designed pair $\{u,v\}$ the expected number of strays containing it is $\le 2N^2\cdot 4/R=O(m^{-5/12})$. Over the $25p^2$ designed pairs, that is $o(t_0)$ groups.

(c′) **Coincident sites.** Two sites of distinct blocks coincide with probability $\le 36\cdot4/R$ per block pair, so with probability $O(N^2/R)=o(1)$ overall. We exclude this event, together with the helper-site event of §4.

**Blocks and forms.** A *block* is a wheel (6 sites) or a booster (2 sites); its base is uniform on an interval of length $\ge R/4$, independently of all other blocks. There are $\le11p^2<N$ blocks. An additive relation among sites reads $\varphi=v$, where $\varphi$ is an integer form in the block bases (coefficients in $\{0,\pm1,\pm2,\pm3\}$) and $v$ is a combination of offsets. *Lemma.* If $\varphi_1,\dots,\varphi_k$ are linearly independent and $V_1,\dots,V_k$ are value sets, then $\Pr[\varphi_i\in V_i\ \forall i]\le\prod_i 4|V_i|/R$. *Proof.* Pick $k$ bases on which the coefficient matrix has a nonsingular $k\times k$ minor, and condition on all other bases. The map from those $k$ bases to $(\varphi_i)$ is then injective, so at most $\prod|V_i|$ of the $\ge(R/4)^k$ equally likely values hit. ∎

(d) **Repeated strays on a non-designed core pair** (dependences: cx-north-wren, 63046). Fix a non-designed core pair $\{x,y\}$ in blocks $X,Y$. Then $X\ne Y$, since all pairs inside a wheel or a booster are designed. Group the core strays $\{x,y,a,b\}$ by the unordered block pair $\{A,B\}$ of $a,b$. The *outside support* of a stray is the set of blocks other than $X,Y$ whose coefficient in its form is nonzero.
   - *Empty outside support.* Then $a,b\in X\cup Y$, or $a,b$ lie in one block $B$ with $x-y=\pm(a-b)\in G$. The first kind gives $\le\binom{12}2=66$ four-sets. For the second, $D'$ is Sidon and the packing is linear, so a gap of $G$ is in at most one wheel pair and one booster, which gives $\le4$. So this part of the load is $\le70$, deterministically.
   - *Nonempty outside support.* For each such $\{A,B\}$, let $E_{AB}$ be the event that some stray on $\{x,y\}$ uses $A\times B$. There are 3 pairings, $\le36$ choices of $(a,b)$, and each relation is $\varphi\in V$ with $|V|=1$. So $\Pr[E_{AB}]\le 432/R$, and one block pair adds $\le108$ to the load. Two different block pairs give non-proportional forms, by a case check on coefficients. If the outside supports differ, so do the supports. If both are $\{A,B\}$ with $A,B\notin\{X,Y\}$, the block pairs are equal. If both are $\{B\}$, the block pairs are two of $\{X,B\},\{Y,B\},\{B,B\}$ (with $X\ne Y$). In $\{X,B\}$, $Y$ has coefficient $\pm1$ and $X$ has $0$ or $\pm2$. In $\{Y,B\}$ the roles swap. In $\{B,B\}$, $X$ and $Y$ have $\pm1$ and $B$ has $\pm2$, while $B$ has $\pm1$ in the other two. No ratio fits. North-wren's example ($x+y=w+b+g$, completed by $\{w,b+g\}$ and $\{w+g,b\}$) is a single event $E_{WB}$.

   Call $\{x,y\}$ *crowded* if two events $E_{AB}$ with nonempty outside support occur. By the lemma with $k=2$, $\mathbb E[\#\text{crowded pairs}]\le N^2\cdot N^4\cdot(432/R)^2=O(N^6/R^2)=O(m^{3/4})=o(t_0)$. A non-crowded non-designed core pair has core-stray load $\le70+108$, plus $\le1$ from a designed four-set through it.

(e) **Many load-$\le1$ partners.** Call $y$ a partner of $x$ if $y$ lies in a block other than $x$'s and $y-x\in c(Z_0-Z_0)+G$. The expected number of partners of a site is $O(m^{1/12})$, as in (b). By Markov, a site has $\ge T/2-5$ partners with probability $O(m^{1/12-1/4})=o(1)$, which costs $o(t_0)$ groups in expectation.

**Bad group:** some site has stray load $>T_5/2$, or a designed pair carries a stray, or a site lies in an exact hit or a G-hit (any distinct-block pair, (b)), or a site lies in a crowded core pair (d), or a site has $\ge T/2-5$ partners (e). The expected stray load of a site is $\mu\le 2N^3/R+O(m^{1/12})$. With $N\le26t_0$ and $R=m^2/4$, $2N^3/R\le 2\cdot26^3\cdot0.041^3 m^{19/8}\cdot4/m^2\le 9.7\,m^{3/8}$, so $\mu\le T_5/104$ for the final table and large $m$ ($T_5=1024L^3\ge1024m^{3/8}$, $1024/104>9.84$). For the ordinary second table ($T_5=L^3\ge m^{3/8}$), $t_0=\lfloor0.0040\,m^{19/24}\rfloor$ gives $2N^3/R\le 8\cdot(0.104)^3m^{3/8}\le0.0090\,m^{3/8}<T_5/104$. By Markov, a site is over $T_5/2$ with probability $\le1/52$, and a group of 26 sites with probability $\le1/2$. Hence $\mathbb E[\#\text{bad}]\le p^2/2+o(t_0)$. By Markov, $\Pr[\#\text{bad}\ge0.51p^2]\le0.99$ for large $m$. Together with the $o(1)$ failure probabilities of (c′) and of the helper-site step in §4, this lets us fix a placement with at least $0.49p^2>0.1225\,t_0$ good groups. That is $\ge m^{19/24}/200$ for the final table ($0.1225\cdot0.041>1/200$) and $\ge m^{19/24}/2100$ for the ordinary one ($0.1225\cdot0.0040>1/2100$), for large $m$.

**Deletion is monotone** (amber-ibis, 62790). Delete every bad group with its 10 boosters. Removing sites only removes four-sets, so no load on a survivor goes up. The designed loads of a good group use only its own boosters and the helpers, which are kept, and a good group carries no pair stray, so its edge loads stay exactly $T$ and its diagonals exactly $T-1$. $m$ comes from $M$, not from $|C|$, so the thresholds don't move.


## 4. Transcript [paper proof]

**Stage 1 (ordinary, level $l$; $T_4=l^2\approx m^{1/2}$, $T_5=l^3\approx m^{3/4}$).** No edges and no stored triples exist, so rules 1–3 are ineligible.
- Core pairs: designed pairs $\le T=O(m^{1/4})$; every other core pair of a good group carries no exact hit or G-hit, at most one load-$\le1$ helper four-set, and core-stray load $\le179$ by (d), so its load is $\le180$.
- Core sites: $\le 8T+T_5/2=O(m^{3/8})$, with $T_5$ the second table's.
- Helper pairs inside a translate: $\le T$ ($T-2$ rectangles, plus the wheel edge and booster at an edge gap; G-hits removed, §2). Across translates, $\{h,h'\}=\{z+d_a,z'+d_b\}$ with $z\ne z'$: the helper-only four-sets through it are rectangles, $n-1$ of them if $a=b$ and exactly one ($\{z+d_a,z+d_b,z'+d_a,z'+d_b\}$) if $a\ne b$. A core pair inside one block has gap in $G$, which is not $h'-h$, so it adds nothing. Each core pair in distinct blocks completing it lies on an edge of $\Gamma_h$ (defined below). Outside the excluded event $\Gamma_h$ has $<3k$ edges, and one block pair holds $\le36$ site pairs, so there are $\le108k=O(m^{0.3})$ such core pairs. So the load is $\le n-1+O(m^{0.3})=O(m^{19/48})$ (for $a=b$ no core pair completes it, as exact hits are removed).
- Helper sites [paper proof] (this replaces the earlier sketch; cx-north-wren 63046). A helper site $h$ has $\le(n-1)(T-2)$ rectangle four-sets. By the size argument in (b), its core-touching four-sets are of difference type, $\{h,h',x,y\}$ with $h'-h=\pm(y-x)$. A core pair inside one block has gap in $G$, so it meets $h$'s translate only, in $\le2$ four-sets per gap: $\le2(n-1)$ in all. For core pairs in two different blocks, let $\Gamma_h$ be the graph on blocks with an edge $\{X,Y\}$ when some $x\in X$, $y\in Y$ has $y-x\in\pm(H-h)$. That is $\beta_Y-\beta_X\in V$ with $|V|\le36\cdot2|H|$, so $\Pr\le\pi:=288\,nT/R$. Each edge adds $\le72$ to $h$'s load. Forms $\beta_Y-\beta_X$ along a forest are linearly independent, so by the lemma a given forest lies in $\Gamma_h$ with probability $\le\pi^{\#\text{edges}}$. Here $n=6p=O(m^{19/48})$, $T=O(m^{1/4})$, $\pi=O(m^{-1.354})$ and $N=O(m^{19/24})$:
  - a tree on 4 blocks: $\Pr\le N^4\cdot16\cdot\pi^3=O(m^{-0.89})$;
  - $k=\lceil m^{0.3}\rceil$ disjoint edges: $\Pr\le(N^2\pi)^k/k!\le(e\,m^{0.23}/k)^k=o(m^{-1})$.

  A union over the $|H|=O(m^{0.65})$ helper sites gives $o(1)$. Outside this event every component of every $\Gamma_h$ has $\le3$ blocks, hence $\le3$ edges, and there are $<k$ nontrivial components (one edge from each is a disjoint set). So $h$'s load is $\le(n-1)(T-2)+2(n-1)+72\cdot3k=O(m^{19/48+1/4})<l^3/4$. Together with the bad-group count, we fix a placement with $\ge0.49p^2$ good groups and this event avoided.

So every pair load is $O(m^{19/48})<l^2$ and every vertex load is $O(m^{19/48+1/4})<l^3$. Nothing is eligible: one step, $U_1=C$, $F_1=\emptyset$.

**Stage 2 (level $L$).** Pairs with load $\ge T$: wheel edges, boosters and some helper pairs. All core values are below all helper values, and wheel bases lie below booster bases, so lexicographic order queries wheel edges first. (The helper pairs at wheel-edge gaps start at load $T$ but come after all wheel edges, and drop to $T-1$ once their wheel edge is an edge.) Each wheel edge is not inside $I$, gets a No and becomes an edge. That kills its booster rectangle and its $T-1$ helper rectangles, so the booster drops to $T-1$ and is never queried. Diagonals stay at $T-1$. The induction is that of BOUND §3: an unqueried wheel edge keeps all its four-sets active, since the other pairs in them are unqueried helper pairs or its booster. Core degrees stay $\le5<L$, so rule 1 never touches the core. Rule 5 on a core site would need load $\ge T_5$, but it is $<T_5$. Later queries involve helpers only. No helper–core pair reaches $T$. A four-set through a mixed pair $\{x,h\}$ is $\{x,h,y,h+y-x\}$ with $y$ core. That gives $\le5$ from $x$'s own block, and every $y$ in another block is a load-$\le1$ partner of $x$, so by (e) the load is $<5+T/2<T$ (the checker finds max mixed-pair load 5). Non-designed core pairs have load $\le180<T$. Helper deletions only lower loads. So no edge leaves a wheel, every surviving wheel is an induced $W_5$, and by BOUND §3 it is non-h-perfect, giving $d_h\ge t$.

## 5. Exact computation [exact computation]

[chain2.py](chain2.py) builds the structured placement: block bases on a ruler set, so no alteration is needed and it asserts none happens. It asserts every claim of §1–§2 by exact counting:
- the four-set classification on every row, far and near: all-core $10t$, mixed $25t(T-1)$, all-helper $\binom n2\binom{T-1}2$, none with one or three helpers;
- the table below: four-set count, stage-2 steps, $|U_2|$ and edge count are asserted against the published values for each row (the log ends with "published counts asserted");
- edge loads $T$ (far) or $\ge T$ (near), diagonal loads $T-1$;
- no other core-touching pair reaching $T$, and the stage-1 bounds.

It then replays both stages with the accepted `refine` and asserts stage 1 is idle and all $p^2$ wheels end as isolated induced $W_5$s with every edge `4no`. Run from this directory:

```
python3 -IB chain2.py ../upper-marginal-sharp/terminal 7 12 6 ordinary far  > chain2_p7_far.log
python3 -IB chain2.py ../upper-marginal-sharp/terminal 7 12 6 ordinary near > chain2_p7_near.log
python3 -IB chain2.py ../upper-marginal-sharp/terminal 11 14 6 ordinary near > chain2_p11_near.log
```

| row | wheels | four-sets | stage 2 steps | wall | peak RSS |
|---|---|---|---|---|---|
| p=7, l=12, L=6, far ($c=2\max\text{core}+1$) | 49/49 | 555,660 | 2,639 | 38.4 s | 1.12 GB |
| p=7, l=12, L=6, near ($c=4\operatorname{span}+3$) | 49/49 | 555,660 | 2,639 | 36.8 s | 1.12 GB |
| p=11, l=14, L=6, near | 121/121 | 1,383,360 | 8,605 | 109.2 s | 4.17 GB |

Wall and RSS are from `/usr/bin/time` with the three rows run in parallel at load average ~10. stdout is deterministic (timings go to stderr), so the logs reproduce byte for byte.

These are parameter-scaled rows: both stages use the ordinary table, $T=36$, and the structured placement rather than §3's random one. A row with the final second table ($T=576$, about 575 helper translates, ~$10^8$ four-sets) is beyond the Python refiner and is **[open]** as a computation. The p=7 rows show the near spacing of §1(4) already gives the exact designed loads at toy size.

## 6. Why not $\Theta(m)$ [heuristic]

With $N=\Theta(m)$ core sites in $[1,m^2]$ at random positions, (a) gives $\Theta(m)$ strays per site, far above $T_5=\Theta(m^{3/8})$, so rule 5 removes core sites. Placing blocks on a Sidon set of bases avoids strays but needs range $\sim N^2\operatorname{span}\sim m^3>M$.

More generally, consider sites $Qu_j+d_i$ with $Q>4\operatorname{span}$. Strays then correspond to equalities $u_j-u_l=u_r-u_k$ between block pairs that share an index. There are $\sim n^3$ such pairs and their differences take $U\sim m^2/Q$ values. By Cauchy–Schwarz there are $\gtrsim n^6/U\sim m^2$ strays in total, i.e. $\Theta(m)$ per site, for every choice of $u$. This is not a proof for arbitrary core shapes. Whether full-chain outputs admit $\Theta(m)$ heavy-pair wheels, or only $o(m)$, stays **[open]**. [HEAVYDENSE](HEAVYDENSE.md) makes this exact for the $Qu_b+d_i$ class: at most $O(m^{4/5})$ wheels can keep every site below $T_5$ at step 1, and at most $O(m^{4/5})$ can survive any stage as isolated induced wheels [paper proof]. Outside that class the core-only question has a negative answer, since disjoint-line packings give $\Theta(m)$ stray-free wheels. General bases with dense packings or with the helper/booster constraints stay [open] (HEAVYDENSE §4).

## 7. What this leaves out

- Covering stages before the level-$l$ stage: only one preceding ordinary refinement is modelled.
- Record-edge atoms (P1c/P1d).
- The density of $I$: here $I$ comes from the rim slots of $\Theta(m^{19/24})$ wheels, which is not linear in $m$. Combining with the target-density hypothesis of the conditional deletion theorem needs a separate argument.
- The final-table exact row (§5).
