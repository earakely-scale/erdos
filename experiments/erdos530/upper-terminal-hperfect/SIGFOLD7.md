# SIGFOLD7 — blown-up odd antiholes on terminal outputs: odd atom sizes reach $L^{a-1}$ (Erdős #530, BOUND P8n, t-016653b28e)

Follow-up to [SIGFOLD6](SIGFOLD6.md) §4 item 1 ([open]: for odd atom size $a$ the wheels give only $\Omega(L^{a-2})$ against $O(L^{a-1})$). [Script](sigfold7.py) · [Log](sigfold7.log)

**Answer: option (a). For every fixed odd $a\ge7$, $\max\mu=\Theta_a(L^{a-1})$ on terminal outputs of this kind. Odd $a\le5$ carries no atom at all.** With SIGFOLD6 this settles the exponent for every fixed atom size.

1. **[paper proof, §1]** For $k\ge3$ the odd antihole $\overline{C_{2k+1}}$ ($a=2k+1$ vertices) is minimally non-h-perfect. Keep vertex $0$ single and blow every other vertex $i=1,\dots,2k$ up into a stable set $P_i$ of $t$ twins. Call the result $A_{t,k}$. Lay it out as SIGFOLD5/6 do. The unchanged refiner then returns exactly the $kT$ copies, for either table, if and only if $t\le t_{\max}(L,k)=\lfloor(L-1)/(2k-2)\rfloor$ (within the layout). Rule 1 binds and rule 5 is idle. Vertex $0$ lies in $t^{2k}$ induced $\overline{C_{2k+1}}$ with pairwise distinct signatures. Hence
$$\mu\ge\mu_0=\Bigl\lfloor\frac{L-1}{a-3}\Bigr\rfloor^{a-1}=\Omega_a(L^{a-1}).$$
2. **[paper proof, §1]** Every graph on $\le5$ vertices is h-perfect: it is perfect, or it is $C_5$, which is t-perfect. So no atom has $a\le5$. Part 0 checks this over all 1,024 labelled graphs on 5 vertices.
3. **[paper proof, SIGFOLD6 §2]** The upper bound $\mu\le2e(e\Delta)^{a-1}=O_a(L^{a-1})$ holds for every $a$. With item 1: **$\max\mu=\Theta_a(L^{a-1})$ for each fixed odd $a\ge7$.** The constants differ by about $(e(a-3))^{a-1}$.
4. **[exact computation, §2]** Replays at $(k,t,L)=(3,2,9)$, $(3,3,13)$ and $(4,2,13)$, 1 pool, ordinary table, give exactly the 81, 169 and 169 copies. Every edge comes from its own rule-4 Yes. Vertex $0$ carries $\mu_0=64$, $729$ and $256$ distinct antihole signatures. In the control $(3,2,8)$ only rule 1 fails, and 0 of 64 copies survive intact.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. $\overline{C_{2k+1}}$, layout and refinement [paper proof]

**$\overline{C_{2k+1}}$ is minimally non-h-perfect for $k\ge3$.**
- *Not h-perfect.* Cliques of $\overline{C_{2k+1}}$ are stable sets of $C_{2k+1}$, so $\omega=k$. Stable sets are cliques of $C_{2k+1}$, so $\alpha=2$. The point $x\equiv\frac1k$ satisfies every clique inequality ($|K|/k\le1$). It satisfies every odd-cycle inequality: $|C|/k\le(|C|-1)/2$ iff $|C|(k-2)\ge k$, which holds for $|C|\ge3$, $k\ge3$. But $x(V)=(2k+1)/k>2=\alpha$, so $x\notin{\rm STAB}$. (For $k=2$, $\overline{C_5}=C_5$ is h-perfect.)
- *Every proper induced subgraph is h-perfect.* By heredity (SIGFOLD6 §1) it suffices to check $\overline{C_{2k+1}}-v=\overline{P_{2k}}$. A path is bipartite, hence perfect. By the weak perfect graph theorem its complement is perfect, hence h-perfect. ∎

Part 0 checks this exactly for $k=3,4,5$. It enumerates all cliques (`sigfold6.cliques`), checks $x\equiv\frac1k$ in rationals, computes $\alpha=2$ by brute force, and checks perfection of every $\overline{C_{2k+1}}-v$ ($\omega=\chi$ on every induced subgraph).

**Lean status.** `ErdosSwarm/Erdos530ConnectedCount.lean` (P9ee) Lean-checks that $\overline{C_{2k+1}}$ is not h-perfect for $k\ge3$, and that a blow-up with one vertex $v_0$ chosen over $0$ and at least $t$ vertices over every other index has at least $t^{2k}$ sets of $2k+1$ vertices through $v_0$ that induce non-h-perfect graphs; minimality of the antiholes (the second item above), the terminal outputs and their signatures are not Lean-checked.

**Layout.** $A_{t,k}$ has $n=2kt+1$ vertices. $P_i$ is complete to $P_j$ iff $i,j$ are adjacent in $\overline{C_{2k+1}}$ (non-consecutive mod $2k+1$), and anticomplete otherwise. Vertex $0$ and the parts $P_1,P_{2k}$ (non-adjacent to $0$) have degree $(2k-2)t$. The other parts are adjacent to $0$ and have degree $(2k-3)t+1$. So $\Delta=(2k-2)t$ and the rule-5 residual is $n-1-\delta=3t-1$ (both asserted). It is laid out by `sigfold4.make_host(k, T, D, edges(A_{t,k}))` with the Erdős–Turán Sidon set $D$ of size $n$. As in SIGFOLD5 §1 / SIGFOLD6 §1, the induction uses only connectivity, Sidon $D$ and the two stop conditions. The process stops at the copies exactly when
$$(2k-2)t<L\quad(\text{rule 1})\qquad\text{and}\qquad(3t-1)(T-1)<V\quad(\text{rule 5}).$$
Rule 1 implies rule 5: $3t-1<4t\le(2k-2)t<L$, and then SIGFOLD6 §1's inequality applies in both tables. Hence $t_{\max}=\lfloor(L-1)/(2k-2)\rfloor$. Part 2 asserts this in closed form for $k=3..6$, $L\in\{9,13,50,100,1000\}$, both tables. Where $n\le60$ it also builds the graph and checks that $t_{\max}$ passes and $t_{\max}+1$ fails.

*Terminal properties.* These are as in SIGFOLD5 §1 ($n\le L$, $e<L^2$): (T1) $\Delta<L$; (T5) every edge comes from its own rule-4 Yes; (T0)/(T2) hold in closed form at the largest pool count $k(L)\ge1$ (Part 2). (T3)/(T4) and reachability are out of scope.

**Signatures.** For $c\in P_1\times\dots\times P_{2k}$, $\{0\}\cup c$ induces $\overline{C_{2k+1}}$, because twins in a part are non-adjacent and parts are complete or anticomplete. Distinct $c$ give distinct vertex sets, hence distinct edge sets of size $(2k+1)(k-1)$. All edge lengths are distinct, and each witness is the translation by its own length (as in SIGFOLD6 §1). So the $t^{2k}$ signatures through vertex $0$ are pairwise distinct, and $\sum_\sigma\nu_\sigma\ge k\,t^{2k}T$.

## 2. Exact computation [exact computation]

`sigfold7.py` imports `sigfold4.py` / `sigfold6.py` unchanged (and through them `sigfold.py`, `reach_fastrefine.py`, …). The checks `is_antihole`, `perfect` and `alpha_w` are new.

| row | live | Δ | copies | antiholes at 0 per copy | μ_0 | μ_0/L^{a-1} | N | Σν_σ (subfamily) | steps |
|---|---|---|---|---|---|---|---|---|---|
| k=3 (a=7) t=2 L=9, 1 pool | 1053 | 8 | 81 | 64 | **64** | 1.2·10⁻⁴ | 64 | 5,184 | 49 |
| k=3 (a=7) t=3 L=13, 1 pool | 3211 | 12 | 169 | 729 | **729** | 1.5·10⁻⁴ | 729 | 123,201 | 103 |
| k=4 (a=9) t=2 L=13, 1 pool | 2873 | 12 | 169 | 256 | **256** | 3.1·10⁻⁷ | 256 | 43,264 | 97 |

On each row the script asserts the same things as `sigfold6.row`: output = exactly the copies, steps $=e+1$ (one pool), each edge's origin is ("4yes", its own record pair), components = copies, max(host) $=$ `sigfold4.max_site`, (T0)–(T2), the rule-5 load and $\Delta<L$. It also asserts that every transversal through $0$ is an induced $\overline{C_{2k+1}}$, and that the $t^{2k}$ signatures are pairwise distinct, of size $(2k+1)(k-1)$, and equal across the pool.

**Control** $(k,t,L)=(3,2,8)$: $\Delta=8\not<L$ while rule 5 holds ($315<512$). The refiner runs 241 steps instead of 49. 640 of 832 copy sites stay live, but 0 of 64 copies survive intact.

**Part 2** (both tables) lists $t_{\max}$, $\mu_0=t_{\max}^{2k}$, $\mu_0/L^{a-1}$ and $k(L)$. For $k=3$ the ratio is $\to4^{-6}\approx2.44\cdot10^{-4}$ (log: $2.38\cdot10^{-4}$ at $L=1000$), i.e. $\mu_0\sim(L/(a-3))^{a-1}$. Samples:

| L | a | t_max | μ_0 | pools k(L) ordinary / final |
|---|---|---|---|---|
| 50 | 7 | 12 | 2,985,984 | 6009 / 1261 |
| 100 | 9 | 16 | 4,294,967,296 | 45275 / 9327 |
| 1000 | 13 | 99 | 8.86·10²³ | 23584710 / 4845014 |

Cost: ~154 s wall time on the shared machine. The $(3,3,13)$ and $(4,2,13)$ replays take ~30 s each, and Part 2 at $L=1000$ takes ~90 s (the pool-count bisection). Two runs give identical logs.

## 3. What is still [open]

- Nothing on the fixed-$a$ exponent: with SIGFOLD6, $\max\mu=\Theta_a(L^{a-1})$ for every fixed $a\ge6$, and $a\le5$ is empty. Sharp constants are not attempted. Neither is whether antiholes beat wheels at even $a$; $A_{t,k}$ is odd-only.
- SIGFOLD6 §4 items 2–3 (merged cover bound; (T3)/(T4), reachability) are unchanged. For a merged cover, note that vertex $0$ alone covers the $t^{2k}$ antiholes counted here; other atoms inside $A_{t,k}$ (avoiding $0$) were not enumerated.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold7.py > /tmp/erdos530-sigfold7.log
cmp sigfold7.log /tmp/erdos530-sigfold7.log
```
