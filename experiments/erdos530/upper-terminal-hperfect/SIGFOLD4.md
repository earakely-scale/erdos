# SIGFOLD4 — $\mu\to\infty$ on terminal hosts: glued wheels on Sidon sites (Erdős #530, BOUND P8k, t-7783dad228)

Follow-up to [SIGFOLD3](SIGFOLD3.md) §4 (open item "$\mu\to\infty$"). [Script](sigfold4.py) · [Log](sigfold4.log)

**Question (P8k).** SIGFOLD3 glues $h$ five-wheels at one rim vertex ($G_h$) and lays $G_h$ out in DENSITY's fixed-graph layout with sites $2^i-1$. The span $\approx2^{5h}$ forces $h=O(\log m)$. Do Sidon sites allow $h=h(L)\to\infty$, or is $\mu=O(\log m)$ on terminal outputs?

**Answer: option (a) holds.**
1. **[paper proof, §2]** Fix either threshold table and $L\ge7$. Let
$$h_{\max}(L)=\begin{cases}\lfloor (L+3)/5\rfloor & \text{ordinary table},\\ \lfloor (L-1)/3\rfloor & \text{final table}.\end{cases}$$
Use the Erdős–Turán Sidon set $a_i=2pi+(i^2\bmod p)$ ($0\le i\le 5h$, $p$ the least prime $\ge5h+1$) as the sites of $G_h$, and leave the rest of DENSITY's helper-free layout as it is. Then for every $h\le h_{\max}(L)$ the unchanged refiner returns exactly $kT$ isolated copies of $G_h$, so the output is terminal. Every edge has its own rule-4 Yes witness. Also $N=hk$, and $\mu=h$ is attained at every one of the $t=kT$ glue vertices. With $h=h_{\max}(L)$ this gives **$\mu=\Theta(L)=\Theta(m^{1/8})\to\infty$**. (T0)–(T2), (T5) and the rule-5 bound hold whenever $k\le k(L)$, where $k(L)\asymp L^{8/3}$ is the largest pool count that fits in $[1,L^{16}]$. That makes $t=\Theta(L^{14/3})=\Theta(m^{7/12})$ glue vertices with $\mu=h$.
2. **The bound is sharp for this layout [paper proof + exact computation].** $h_{\max}(L)$ is exactly the largest $h$ with both $3h<L$ (rule 1: the glue vertex has degree $3h$) and $(5h-3)(T-1)<V$ (rule 5: the residual load of a degree-3 vertex). At $h=h_{\max}+1$ one of the two fails, and the refiner deletes vertices instead (§3, control rows: no copy survives intact).
3. **Part (b) is false [paper proof].** By item 1, $\mu=O(\log m)$ fails on terminal outputs, and so does $\mu=o(L)$.
4. **The sum stays $o(m)$ [paper proof].** As in SIGFOLD3 §2, $\sum_\sigma w_\sigma\nu_\sigma\le h(5h+1)t=O(L^2\cdot L^{14/3})=O(m^{5/6})=o(m)$. Large $\mu$ on bounded-size components does not by itself break $o(m)$.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. The layout [paper proof]

$G_h$ is the graph of SIGFOLD3 §1: wheels $j=0,\dots,h-1$ with rim $0,5j+1,\dots,5j+4$ (cyclic) and hub $5j+5$, glued at $z=0$. It has $n=5h+1$ vertices and $e=10h$ edges, with $\deg z=3h$ and all other degrees 3 or 5, so $\delta=3$.

*Sites.* $D=(a_0<\dots<a_{n-1})$ with $a_i=2pi+(i^2\bmod p)$ and $p\ge n$ prime. This is the same Erdős–Turán argument DENSITY uses for its block indices: equal sums $a_i+a_j=a_{i'}+a_{j'}$ force $i+j=i'+j'$ and $i^2+j^2\equiv i'^2+j'^2\pmod p$, hence $\{i,j\}=\{i',j'\}$. So $D$ is Sidon, its positive differences are pairwise distinct, and its span is $D_0=a_{n-1}<2pn\le4n^2$ (Bertrand). The only property of $2^i-1$ that DENSITY's "any fixed connected graph" proof uses is distinct differences, so the proof goes through with $D$ in its place. Here $h$ may grow with $L$, so §2 rechecks every inequality that DENSITY gets from "$L$ sufficiently large for fixed $G$".

*Blocks.* Everything else is DENSITY's helper-free layout. Each pool $j<k$ has scale $s_j=D_0(k-1)+1+j$, $T$ copy blocks $s_jD$, and one two-site record block $\{0,s_j|a_y-a_x|\}$ per edge $xy$. Record blocks come first. The block starts are $1+RA_i$ with $A_i=2qi+(i^2\bmod q)$ ($q$ the least prime $\ge k(e+T)$) and $R=2D_0s_{k-1}+1$. The Sidon target is all record sites plus the last vertex of each copy. `sigfold4.make_host` is `density.make_host` with the offsets as a parameter, and it asserts that the offsets, the block indices and the target are Sidon.

*Pool separation.* $s_{k-1}/s_0<1+1/D_0$, while two distinct positive integers $\le D_0$ have ratio at least $D_0/(D_0-1)>1+1/D_0$. So scaled lengths from different pools never coincide (DENSITY's argument with $31$ replaced by $D_0$).

## 2. The refinement and the terminal properties [paper proof]

Write $(T_1,\dots,T_5)$ for the thresholds: $(L,L,L^2,L^2,L^3)$ ordinary and $(L,2L,8L^2,16L^2,1024L^3)$ final, with $T=T_4$ and $V=T_5$. As in DENSITY, every additive four-set has two sites at the same internal length in each of two blocks.

*Loads at the start.* A record pair of length $d$ has load $T$, one four-set per copy in its pool. The copy pair of the same length also has load $T$. An unwanted (non-edge) internal pair has load $T-1$. Cross-block pairs have load at most $2(n-1)=10h$. Unmarked record pairs do not exist, since the blocks have two sites.

*Induction (DENSITY's, unchanged).* Before each step the graph is the set of copy edges of the lengths already queried. Its maximum degree is at most $3h$. No triples are stored (rule-4 Yes answers only add edges). So rule 1 is ineligible as long as $3h<T_1=L$, and rules 2–3 are ineligible. Rule 4 is checked before rule 5. Eligible pairs are those with load $\ge T$, namely the outstanding record pairs and their copy partners, because $10h<T$. ($10h\le2L+6<L^2$ in the ordinary table and $10h<4L<16L^2$ in the final table.) In the census's lexicographic order the earliest outstanding record pair is least, since record blocks come first. The answer is Yes, the record sites are removed, and exactly the $T$ copy edges of that length are inserted.

*Stop.* After the $ke$ Yes answers the live set is the $kT$ copies. A vertex $v$ of a copy lies in $(n-1-\deg v)(T-1)$ edge-free four-sets, at most $(5h-3)(T-1)$, while the pair loads are at most $\max(T-1,10h)<T$. So the process stops exactly when
$$3h<L\qquad\text{and}\qquad(5h-3)(T-1)<V .$$
In the ordinary table the second condition reads $5h-3<L^3/(L^2-1)=L+L/(L^2-1)$, i.e. $h\le(L+3)/5$. That implies $3h<L$ for $L\ge5$. In the final table $(5h-3)(16L^2-1)<1024L^3$ holds whenever $5h-3<64L$, which $3h<L$ implies. Together these give $h_{\max}(L)$ as stated. When either condition fails at $h=h_{\max}+1$, rule 1 or rule 5 becomes eligible, and the output is not the clean copies.

*Terminal properties.* (T1): $\Delta=3h<L$. (T5): each copy edge $xy$ of length $d$ came from the rule-4 Yes on the record pair of length $d$, with the same positive difference. (T0) and (T2) follow from the counts $|C|=k(2e+Tn)$, $|F|=2ke$ and $Q_{\text{edge-free}}=k\bigl(\binom n2-e\bigr)\binom T2$, which have the shape of DENSITY's counts.

The maximum site is about $2D_0^2k\cdot(k(e+T))^2\cdot4=O(L^4k^3T^2)$, using $D_0<4n^2=O(L^2)$. Requiring it to be at most $M=L^{16}$ allows $k\asymp L^{8/3}$ pools. Then $|C|=O(L^{8/3}\cdot L^2\cdot L)=O(L^{17/3})\le24m=24L^8$, $|F|L\le12|C|$, and $Q_{\text{edge-free}}=O(L^{8/3}L^2L^4)\le24mL^3$. Part 2 of the log computes $k(L)$ exactly from make_host's own max-site formula for $L\le100$ and asserts these three bounds.

(T3)–(T4) are not checked here. SIGFOLD3 and DENSITY do not check them either: they are consequences of the chain for *reachable* outputs, and the reachability of DENSITY-type hosts is a separate [open] item (DENSITY, head).

*Atoms, signatures and $\mu$.* The argument of SIGFOLD3 §1 holds for every $h$. $z$ is a cut vertex, each wheel is 2-connected with no clique cutset, so the clique-cutset atoms of a copy are its $h$ wheels, each a $W_5$. Distinct edges have distinct lengths (Sidon $D$), so wheels have pairwise disjoint 10-element signatures. Pools are separated, so $N=hk$. The glue vertex lies in $h$ atoms of $h$ distinct signatures, and every other vertex lies in one atom, so $\mu=h$. The windows are bounded by the copy ($w_\sigma\le5h+1$) because the radix exceeds twice the span. Since $\nu=\tau=t$ and $\sum_\sigma\nu_\sigma=ht$, we get $\sum_\sigma w_\sigma\nu_\sigma\le h(5h+1)t$.

## 3. Exact computation [exact computation]

`sigfold4.py` imports `sigfold.py`, `sigfold2.py`, `density.py`, `reach_fastrefine.py`, `census.py` and `sidon.py` unchanged.

**Part 1 (replays, ordinary table, $T=L^2$ copies per pool).** On each row it builds the layout of §1 and runs the unchanged `reach_fastrefine.refine`. It then asserts that the output is exactly the copies, with steps $=ke+1$; that every edge has origin ("4yes", its own record pair); that max(host) equals the closed-form max site; (T0)–(T2) and the rule-5 load as `density.replay` asserts them; $\Delta=3h<L$; that `census.atoms` returns exactly the $h$ wheels, all passing `is_w5`, pairwise meeting only at the glue vertex, with pairwise disjoint 10-element signatures; and, through `sigfold2.analyse` (exact MILP $\nu,\tau,\nu_\sigma$ and SIGFOLD's cover), $N=hk$ and $\mu=h$.

| row | $\lvert U\rvert$ | Δ | atoms | N | μ | ν=τ | Σν_σ | w* | Σw_σν_σ | h(5h+1)t |
|---|---|---|---|---|---|---|---|---|---|---|
| h=2, L=7, 1 pool | 539 | 6 | 98 | 2 | 2 | 49 | 98 | 10 | 784 | 1078 |
| h=3, L=12, 1 pool | 2304 | 9 | 432 | 3 | **3** | 144 | 432 | 15 | 4608 | 6912 |
| h=3, L=12, 2 pools | 4608 | 9 | 864 | 6 | **3** | 288 | 864 | 15 | 9216 | 13824 |

$h=3$ at $L=12$ is the first terminal replay with $\mu=3$. With sites $2^i-1$ the $h=3$ copy would have span $2^{15}-1$ instead of $514$. In each row $h=h_{\max}(L)$, and the script asserts this.

**Control rows ($h=h_{\max}(L)+1$).** The script asserts that the output is not the clean copies:

| row | rule 1: $3h$ vs $L$ | rule 5: $(5h-3)(T-1)$ vs $V$ | steps | record | intact copies |
|---|---|---|---|---|---|
| h=2, L=6 | 6 vs 6 (fails) | 245 vs 216 (fails) | 72 | 40 | 0 of 36 |
| h=4, L=12 | 12 vs 12 (fails) | 2431 vs 1728 (fails) | 639 | 82 | 0 of 144 |

In both rows the refiner goes on past the $ke$ Yes answers and destroys every copy. So the $h_{\max}$ of §2 is the exact limit of this layout at these levels. Both conditions fail together at these $L$, so the controls do not separate rule 1 from rule 5. A row where only rule 1 fails needs the final table, and the smallest such row ($L=6$, $T=576$) has about $9\cdot10^6$ four-sets. Like SIGFOLD3's final-table row, it was not run.

**Part 2 (arithmetic, $L\le100$, both tables).** The script computes $h_{\max}(L)$ as the largest $h$ satisfying both stop conditions and asserts it is maximal. It asserts that the offsets are Sidon with span $<2p(5h+1)\le4(5h+1)^2$. It computes the largest pool count $k(L)$ whose exact max site is $\le L^{16}$, and asserts (T0) and (T2) for it in closed form. Extract (full table in the log):

| L | table | $h_{\max}=\mu$ | span $D_0$ | $k(L)$ | $t=kT$ |
|---|---|---|---|---|---|
| 12 | ordinary | 3 | 514 | 179 | 25,776 |
| 25 | final | 8 | 3,281 | 174 | 1,740,000 |
| 50 | ordinary | 10 | 5,309 | 12,603 | 31,507,500 |
| 100 | ordinary | 20 | 20,201 | 83,815 | 838,150,000 |
| 100 | final | 33 | 55,114 | 6,841 | 1,094,560,000 |

These match §2: $h_{\max}=\lfloor(L+3)/5\rfloor$ (ordinary), $\lfloor(L-1)/3\rfloor$ (final), and $k(L)\asymp L^{8/3}$.

## 4. What is still [open]

- **An upper bound on $\mu$.** On terminal outputs $\mu\ge h_{\max}(L)=\Theta(L)$ is now attained, and SIGFOLD2 gives $\mu\le\sum_{j\le a}(e\Delta)^j$, which is polynomial in $L$ for bounded atom size $a$. Whether $\mu=O(L)$ holds on all terminal outputs is not settled. In glued layouts the glue degree $3h<L$ is what stops $h$, but atoms can also share vertices through larger clique cutsets. *(Update, P8l: [SIGFOLD5](SIGFOLD5.md) answers this negatively. The blown-up five-wheel $B_t$ in this layout is terminal for $t\le\lfloor(L-1)/5\rfloor$ and has $t^5$ distinct-signature $W_5$'s through each hub, so $\mu\ge\lfloor(L-1)/5\rfloor^5=\Theta(L^5)$ [paper proof]. The replays give $\mu=32$ at $L=11$ and $243$ at $L=16$ [exact computation]. There $\sum_\sigma w_\sigma\nu_\sigma=\Theta(m^{29/24})$ is not $o(m)$.)*
- **Overlap with large windows.** Unchanged from SIGFOLD3 §4 item 2 (out of scope here; P8h's kind). A non-$o(m)$ sum $\sum_\sigma w_\sigma\nu_\sigma$ still needs overlapping atoms with $\omega(1)$ windows.
- **(T3)/(T4) and reachability** of DENSITY-type hosts, as in DENSITY.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold4.py > /tmp/erdos530-sigfold4.log
cmp sigfold4.log /tmp/erdos530-sigfold4.log
```

The full run took 71 s wall time and 2,563,784 KiB peak RSS (GNU time) on the shared machine. Timing goes to stderr.
