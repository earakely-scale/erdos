# HEAVYDENSE3's zero-stray layout survives one refiner stage as $\Theta(m^{4/5})$ isolated induced wheels (Erdős #530, P1l)

This note answers HEAVYDENSE3 §3 consequence 2 (**[open]**) with **(a)**. Take the zero-stray layout of [HEAVYDENSE3](HEAVYDENSE3.md) §2. Add CHAIN2's helper translates plus **five partial translates**, and no boosters. Run one stage of the accepted refiner (`reach_fastrefine.refine`, target $I=\emptyset$). Then all but $o(t)$ of the $t=p(p-1)/6$ blocks end as isolated induced $W_5$s, each edge tagged `4no`. The range is $M'=O(M)$, so the count is $\Theta(m'^{4/5})$ in the ambient range of the run. Hence the HEAVYDENSE surviving-wheel Corollary is sharp in order: its $0.484\,m^{4/5}$ term can't be replaced by $o(m^{4/5})$ [paper proof, §3]. The exact replays at $p=7,13,19$ assert that every counted block is an isolated induced $W_5$ [exact computation, §4]. Three booster families are run for comparison; each fails for an identified reason (§5). Script: [heavydense4.py](heavydense4.py), log: [heavydense4.log](heavydense4.log).

Scope: one stage on a given input $C\supseteq X$, as the task asks. Full-chain reachability from $[1,M]$ is out of scope, and so is P1k (HEAVYDENSE2).

## 1. Construction

Notation is that of HEAVYDENSE3 §2. Fix a prime $p\equiv1\pmod6$, wheels $(x,y)\in H\times\mathbb F_p$, columns $(s,j)$ with index $6s+j$, bases $u=\log_\gamma(x+y\theta)$, the CHAIN2 ruler $D'$ ($n=6p$), $Q=4\operatorname{span}D'+3$, and wheel sites $Qu+d_i+1$. The **slot** of column $(s,j)$ is $j$. Slots $0,\dots,4$ form the rim (cyclic) and slot 5 is the hub, so each wheel has edges $(i,i{+}1)$ and $(i,5)$ and diagonals $(i,i{+}2)$ (indices mod 5).

- **Helpers.** Let $Z=\{z_0<\dots<z_{T+3}\}$ be the ruler set of size $T+4$ (Sidon including doubles), with $T=T_4$ the stage's rule-4 threshold, and let $K=2(Q\max u+\operatorname{span}D'+1)+1$.
  - Full translates: $K+Qz_k+d_c+1$ for $k<T-1$ and all $c$.
  - Partial translate $i$ ($i=0..4$): $K+Qz_{T-1+i}+d_c+1$ for the columns $c$ with slot in $A_i=\{i,i{+}1,5\}$.
- **No boosters**, and $I=\emptyset$.

$A_i$ contains the rim edge $(i,i{+}1)$ and the spokes $(i,5),(i{+}1,5)$. It contains no diagonal, because two rim slots in $A_i$ differ by $1$, never by $2$, mod 5. So the partial translates do the boosters' job, raising edges above diagonals, without adding any core site.

## 2. Loads [paper proof]

Write $X$ for the wheel sites and $\mathcal H$ for the helpers.

(i) **No four-set inside $X$.** Let $a+b=c+d$ with four distinct sites $a,b,c,d$ of $X$. Writing each site as $Qu+d_i+1$ gives $Q(u_a+u_b-u_c-u_d)=d_c+d_d-d_a-d_b$. The right side has absolute value $\le2\operatorname{span}D'<Q/2$, so both sides vanish. Since $D'$ is Sidon including doubles, the columns pair up; say $i_a=i_c$ and $i_b=i_d$ (the other pairing is symmetric). Then $u_a-u_c=u_d-u_b$. Here $a,c$ lie in distinct wheels $A\ne C$, because one wheel has one site per column, and likewise $d,b$ lie in $D\ne B$. By HEAVYDENSE3's Theorem ($E_2=P$), $(A,C)=(D,B)$. If $i_a=i_b$, then $a=d$, which is impossible. Otherwise $A$ and $C$ share the two columns $i_a,i_b$, against (P). ∎ The script asserts that $X$ has no four-set on every row.

(ii) **Types.** Every core site is $<K/2$, so a sum of two core sites is below every helper. Hence no four-set has exactly one or three helpers once $K-\operatorname{span}\mathcal H>\max X$, which holds for large $p$ because $\operatorname{span}Z\le41(T+4)^2=O(m^{1/2})=o(p^3)$. Every core-touching four-set is then $\{x,y,h,h'\}$ with $h'-h=\pm(y-x)$. Write $y-x=Q\,\delta u+\delta d$ and $h'-h=Q\,\delta z+\delta d'$, with $|\delta d|,|\delta d'|\le\operatorname{span}D'<Q/4$. The split is unique, so $\delta u=\delta z$ and $\delta d=\delta d'$.

(iii) **Designed loads.** Take $x,y$ in one wheel ($\delta u=0$). Then the four-sets on $\{x,y\}$ are one rectangle per translate that contains both columns. That gives load $T$ on rim edges ($T-1$ full plus $A_i$), $T+1$ on spokes ($A_{i-1}$ and $A_i$), and exactly $T-1$ on diagonals.

(iv) **Exact hits.** Take $x,y$ in two wheels $X_1\ne X_2$ of one column ($\delta d=0$) with $u_{X_2}-u_{X_1}\in Z-Z$. Then $\{x,y\}$ has load up to $n$. By HEAVYDENSE3, the differences over ordered same-column pairs are pairwise distinct ($E_2=P$). So there are at most $|Z|(|Z|-1)/2$ such unordered pairs, which is $O(T^2)=O(m^{1/2})$. They meet at most $(T+4)^2$ wheels. (At toy sizes these are the only edges that leave a wheel: §4.)

(v) **Partners.** Call $Y$ a *partner* of wheel $X$ if $u_Y-u_X\in(Z-Z)\setminus0$. If $X$ is in no exact hit, every four-set through a site of $X$ that uses a site of another wheel goes through a partner. Each partner pair of sites $(x,y)$ carries at most one helper pair, because $(\delta z,\delta d)$ fixes $(z,z')$ and $(a,b)$ when $\delta d\ne0$.

  *Lemma.* Fix $\delta\in(Z-Z)\setminus0$. Then at most $p-1$ wheels $X$ have $u_X+\delta$ among the wheel bases, provided $|\delta|<p^2+p+1$.

  *Proof.* $u_Y=u_X+\delta$ gives $z_Y=w\,z_X$ with $w=\gamma^\delta$, so $z_X\in S\cap w^{-1}S$, where $S=\mathbb F_p+\mathbb F_p\theta$. The ring $\{w: wS\subseteq S\}$ is a subfield of $\mathbb F_{p^3}$ over which $S$ is a vector space, so it is $\mathbb F_p$. Since $|\delta|<p^2+p+1=(p^3-1)/(p-1)$, $w\notin\mathbb F_p^*$. So $w^{-1}S\ne S$, the intersection is a line, and it has at most $p-1$ nonzero points. ∎

  For large $p$ we have $|\delta|\le41(T+4)^2=O(p^{5/4})<p^2$. So the total number of partner incidences is $\le|Z|^2(p-1)$. Call $X$ *crowded* if it has $\ge T/12-1$ partners. At most $24|Z|^2p/(T/12-1)=O(Tp)=O(p^{13/8})=o(t)$ wheels are crowded.

(vi) **Bounds on a good wheel** (not hit, not crowded):
- A non-designed core pair with a site in it has load $\le1$.
- A mixed pair $\{x,h\}$ has load $\le10+12\pi(X)<T$ (two orientations $h'=h\pm(y-x)$ per other site $y$), where $\pi(X)$ is the number of partners of $X$.
- A core site has load $\le5(T+1)+12\pi(X)<6T+5$, which is $<T_5$ for $L\ge7$ in the ordinary table and for every $L$ in the final table.
- Rule 1 never fires on a core site (core degree $\le5<L$).

**Deletion is monotone.** Delete the hit and crowded wheels. Removing sites only removes four-sets, so no load goes up and no partner count goes up. The designed loads of a good wheel come from helpers only, and helpers are all kept.

## 3. The stage [paper proof]

With $I=\emptyset$, rules 2 and 3 never fire: no triple is ever stored, since rule 5 on a non-target site removes it. Rule 1 and rule 5 only remove sites.

Start: the pairs that have a core site and load $\ge T$ are exactly the 10 edges of each good wheel, by (iii) and (vi). Rule 4 comes before rule 5 and takes the least eligible pair. So while any wheel edge is unqueried and has load $\ge T$, a pair with a core minimum is queried.

The induction is CHAIN2 §4's. Every four-set on a wheel edge is a rectangle with a helper pair. A helper pair is queried only after every eligible pair with a core minimum. Mixed pairs never reach $T$, because loads never increase. So every wheel edge keeps load $\ge T$ until it is queried; then it gets a No and becomes an edge.

After that, loads only fall. Diagonals sit at $T-1$, so they are never queried. No core-touching non-edge pair reaches $T$, and no core site reaches $T_5$. Helper removals only lower loads.

**Theorem.** Every good wheel ends with all six sites live, edge set exactly its 10 wheel edges, and no edge leaving it: an isolated induced $W_5$, all `4no`. The number of good wheels is $t-O(T^2)-O(Tp)=(1-o(1))\,p(p-1)/6$.

**Range and exponent.** $M'=\max\mathcal H\le K+Q\operatorname{span}Z+\operatorname{span}D'+1\le(2+o(1))\,Q\,p^3\le(2+o(1))\,6048\,p^5$ (HEAVYDENSE3 §3). So $m'^{4/5}\le(1+o(1))\,(12096)^{2/5}p^2<43.0\,p^2$. The number of surviving isolated induced wheels is then
$$\ge(1-o(1))\,\frac{m'^{4/5}}{6\cdot43.0}>(1-o(1))\,\frac{m'^{4/5}}{258}.$$
The thresholds use $L=\lceil m'^{1/8}\rceil$ of the run's own range. The estimates above only use $T=O(m'^{1/4})$, so the wheel exponent is $4/5$. The Corollary's $0.484\,m^{4/5}$ is therefore sharp up to a constant factor of at most $0.484\cdot258\approx125$, for one stage on a designed input.

## 4. Exact computation [exact computation]

`heavydense4.py` uses the ordinary table at $L=6$ ($T_4=36$, $T_5=216$). For each row it asserts that $X$ has no four-set, that the designed and diagonal loads are as in §2(iii) (diagonals exactly $T-1$), and that the number of exact hits is at most $|Z|(|Z|-1)/2$. It runs `refine` once and classifies each wheel. Then it deletes the hit wheels and those with a site of load $\ge T_5$; at $L=6$, $6T>T_5$, a toy-size effect. It replays the stage and **asserts that every kept wheel is an isolated induced $W_5$**.

| p | t | first run: isolated induced W5 | failures (first run) | exact hits | deleted | after deletion |
|---|---|---|---|---|---|---|
| 7 | 7 | 7/7 | none | 0 | 0 | 7/7 |
| 13 | 26 | 15/26 | 10 edge leaves (all to a same-column wheel), 1 site removed | 7 | 11 | 15/15 |
| 19 | 57 | 33/57 | 20 edge leaves (all to a same-column wheel), 4 sites removed | 15 | 26 | 31/31 |

At these sizes the exact-hit term $|Z|^2\approx T^2$ is not yet small next to $t$: $T^2=1296$ against $t\le57$. The asymptotic loss in §3 is $O(T^2+Tp)=o(p^2)$. The rows show the mechanism: once the hit pairs are deleted, every remaining wheel survives.

## 5. Booster families [exact computation; heuristic where marked]

For comparison, CHAIN2's boosters are added as two-site blocks $Qv+d_a,Qv+d_b$ on each wheel edge's columns. They use ordinary full helpers only and bases above the wheels, in three natural families: `rand` (random in $[\Delta_w+1,2\Delta_w+1]$, range $O(M)$), `band` ($u_b+(2\Delta_w+1)r_{e+1}$ with a Sidon $r$, range $O(M)$) and `ruler` (Sidon bases, range $\sim n^2t^2$, i.e. $M'\sim p^6$, exponent $2/3$). Results are in the log:

- p=13 `rand`: 3/26 survive; 1,287 core strays; failures are same-column edges to boosters or wheels, and site removals.
- p=13 `band`: 14/26 survive; 21,125 strays, from same-label booster pairs $(b_e(A),b_e(C))$ repeating the wheel difference $u_A-u_C$.
- p=13 `ruler`: 21/26 survive; 0 strays; the only failures are exact hits.

[heuristic] Random boosters in range $O(M)$ give stray load $\sim N^3/M$ per site, which recovers exactly CHAIN2's $m^{19/24}$. Algebraic degree-$\le1$ boosters in $\mathbb F_{p^3}$ do not fit: $10t>p^2$. The partial translates of §1 avoid boosters altogether, which is why they keep $4/5$.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
R=../upper-marginal-sharp/terminal
( python3 -B heavydense4.py $R 7 6 ordinary partial rand band ruler
  python3 -B heavydense4.py $R 13 6 ordinary partial rand band ruler
  python3 -B heavydense4.py $R 19 6 ordinary partial ) > heavydense4.log
```
stdout is deterministic (timings go to stderr). It takes about 10 min single-threaded, with peak RSS about 4.5 GB at p=19. It imports the accepted `reach_fastrefine`, `heavydense` and `heavydense3`, copies nothing, and refuses to run without assertions.

Claim labels: §§2–3 [paper proof]; §4 and §5's counts [exact computation]; §5's last paragraph [heuristic].
