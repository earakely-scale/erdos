# SIGFOLD5 — $\mu/L\to\infty$ on terminal outputs: the blown-up five-wheel (Erdős #530, BOUND P8l, t-2c30b7fd7a)

Follow-up to [SIGFOLD4](SIGFOLD4.md) §4 item 1 ([open]: is $\mu=O(L)$ on all terminal outputs?). [Script](sigfold5.py) · [Log](sigfold5.log)

**Answer: option (b), and more.** $\mu=O(L)$ is false on terminal outputs.

1. **[paper proof, §1–2]** Let $B_t$ be the five-wheel blown up at the rim. It has hub $0$ and rim parts $P_0,\dots,P_4$ of $t$ vertices each. The hub is adjacent to all $5t$ rim vertices, $P_i$ is complete to $P_{i+1\bmod5}$, and there are no other edges. So $n=5t+1$, $e=5t+5t^2$, $\deg(\text{hub})=5t$ and every rim degree is $2t+1$. Lay $B_t$ out exactly as SIGFOLD4 lays out $G_h$ (Erdős–Turán Sidon sites, DENSITY's helper-free blocks, $T$ copies per pool, $k$ pools). For either threshold table and
$$t\le t_{\max}(L)=\lfloor (L-1)/5\rfloor ,$$
the unchanged refiner returns exactly the $kT$ copies, with every edge witnessed by its own rule-4 Yes. The output is terminal in the sense of SIGFOLD4 §2: (T0)–(T2), (T5), $\Delta=5t<L$, rule 5 idle.
2. **[paper proof]** One rim vertex from each part gives an induced $W_5$ through the hub. That makes $t^5$ minimally non-h-perfect induced subgraphs (atoms) per hub. Their vertex sets are distinct, so their edge sets are distinct, and with Sidon sites every edge has its own length. Their ten-element signatures are therefore pairwise distinct. Hence
$$\mu\ \ge\ \mu_{\rm hub}=t_{\max}(L)^5=\lfloor (L-1)/5\rfloor^5=\Theta(L^5)=\Theta(m^{5/8}),$$
attained at each of the $kT$ hubs. Compare SIGFOLD2's upper bound $\mu\le\sum_{j\le a}(e\Delta)^j$ for atom size $a$. With $a=6$ that is $O(L^6)$, so for bounded atoms only one factor of $L$ is left open (§4).
3. **[exact computation, §3]** Replays at $(t,L)=(2,11)$ with 1 and 2 pools and at $(3,16)$ with 1 pool give $\mu_{\rm hub}=32$ ($\mu/L=2.91$) and $\mu_{\rm hub}=243$ ($\mu/L=15.2$). These are the first terminal replays with $\mu>h_{\max}(L)$. The control at $(2,10)$, where only rule 1 fails, destroys every copy.
4. **Consequence for the signature route [paper proof + exact arithmetic, §2].** On this family $\sum_\sigma w_\sigma\nu_\sigma\ \ge\ \sum_\sigma\nu_\sigma\ \ge\ k\,t^5\,T$. With the largest pool count $k(L)\asymp L^{8/3}$ this is $\Theta(L^{29/3})=\Theta(m^{29/24})$, **not $o(m)$**, while $\tau_{\rm nhp}\le|U|=O(m^{17/24})$. The exact $k(L)$ puts the crossover $k t^5T>m=L^8$ between $L=100$ and $L=200$ (final table) and between $L=200$ and $L=500$ (ordinary table). So SIGFOLD2's chain $\tau\le\sum_\sigma w_\sigma\nu_\sigma$ cannot by itself prove $\tau_{\rm nhp}=o(m)$ on terminal outputs, even when $w^*$ is bounded. Any $o(m)$ argument must merge signature classes, for example through a common vertex such as the hub here.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. Layout and refinement [paper proof]

The layout is `sigfold4.make_host(k, T, D, edges(B_t))`, with $D$ the Erdős–Turán Sidon set of size $n=5t+1$ and span $D_0<4n^2$. SIGFOLD4 §1–§2 never used the shape of $G_h$. They used that the copy graph is connected, that $D$ is Sidon (distinct differences), and the two stop conditions below. So its induction applies verbatim: record pairs come first, have load $T$ and are answered Yes one at a time. Unwanted internal pairs have load $T-1$, cross-block pairs at most $2(n-1)=10t<T$, and no triples are stored. Rule 1 stays ineligible while $\Delta\le5t<L$. After the $ke$ Yes answers the live set is the $kT$ copies, and the process stops exactly when
$$5t<L\ \ (\text{rule 1, hub degree})\qquad\text{and}\qquad (n-1-(2t+1))(T-1)=(3t-1)(T-1)<V\ \ (\text{rule 5, rim vertex}).$$
The rule-5 condition is $3t-1<L^3/(L^2-1)$ in the ordinary table and $(3t-1)(16L^2-1)<1024L^3$ in the final table. Both follow from $5t<L$. So rule 1 binds and $t_{\max}=\lfloor(L-1)/5\rfloor$ in both tables. The script asserts this for every $L$ in Part 2.

*Terminal properties.* (T1): $\Delta=5t<L$. (T5): every edge comes from the rule-4 Yes on its own record pair. (T0)/(T2): $|C|=k(2e+Tn)$, $|F|=2ke$ and $Q_{\text{edge-free}}=k(\binom n2-e)\binom T2$. Here $e<L^2$ and $n\le L$, so these are $O(L^{8/3}L^3)\le24m$ and $O(L^{8/3}L^2L^4)\le24mL^3$. Part 2 asserts them in closed form at the exact $k(L)$. (T3)/(T4) and reachability are not checked, as in SIGFOLD3/4 and DENSITY (out of scope).

## 2. Atoms, signatures, $\mu$ and the sum [paper proof]

For $c=(c_0,\dots,c_4)\in P_0\times\dots\times P_4$, the set $\{0\}\cup c$ induces a $W_5$: the rim $c_0c_1c_2c_3c_4$ is an induced $C_5$, since non-consecutive parts are anticomplete, and the hub sees all of it. $W_5$ is minimally non-h-perfect (SIGFOLD §3), so each such set is an atom in SIGFOLD's sense. Two different choices $c\ne c'$ give different edge sets. All $ke$ edge lengths are distinct (Sidon $D$, separated pool scales), and each edge's witness is the translation by its own length. So the $t^5$ signatures through one hub are pairwise distinct, and $\mu\ge\mu_{\rm hub}=t^5$. A class $\sigma$ (a choice $c$ in a pool $j$) has exactly one member in each of the $T$ copies of pool $j$, and these are disjoint, so $\nu_\sigma\ge T$ (equal on the $W_5$ subfamily). The full family $\mathcal F$ of atoms contains the subfamily, so its classes only grow. Hence
$$\sum_\sigma w_\sigma\nu_\sigma\ \ge\ \sum_\sigma\nu_\sigma\ \ge\ k\,t^5\,T .$$
With $T=T_4\asymp L^2$, $t\asymp L/5$ and $k=k(L)\asymp L^{8/3}$ (max site $O(D_0^2k\cdot(k(e+T))^2)=O(L^8k^3)\le L^{16}$), this is $\asymp L^{29/3}/5^5$. Meanwhile $\tau_{\rm nhp}\le|U|=k(L)\,T\,n=O(L^{17/3})=o(m)$.

The (b) clause of the task asks for atoms that share a clique of size $\ge2$. Here two hub $W_5$'s that agree on $c_i,c_{i+1}$ share the triangle $\{0,c_i,c_{i+1}\}$, and two that agree on $c_i$ share the edge $\{0,c_i\}$. The overlap is through the hub's neighbourhood, a blown-up $C_5$ of maximum degree $2t<L$. It is not through a clique cutset: $B_t$ has none, so `census.atoms` returns all of $B_t$, and the $W_5$'s are its minimally non-h-perfect induced subgraphs.

## 3. Exact computation [exact computation]

`sigfold5.py` imports `sigfold4.py` (and through it `sigfold.py`, `sigfold2.py`, `density.py`, `reach_fastrefine.py`, `census.py`, `sidon.py`) unchanged. On each row it runs the unchanged `reach_fastrefine.refine` on `sigfold4.make_host` and asserts:
- the output is exactly the copies, with steps $=ke+1$ and every edge of origin ("4yes", its own record pair);
- max(host) equals `sigfold4.max_site`, plus (T0)–(T2), the rule-5 load and $\Delta=5t<L$, all as `sigfold4.row` asserts them;
- each copy's edges are exactly $B_t$'s;
- all $t^5$ hub sets pass `sigfold.is_w5` and have pairwise distinct 10-element signatures;
- signatures are equal across the copies of one pool and disjoint between pools.

| row | live | Δ | copies | μ_hub | μ_hub/L | N (W5 classes) | ν=τ (W5 subfamily) | Σν_σ |
|---|---|---|---|---|---|---|---|---|
| t=2, L=11, 1 pool | 1331 | 10 | 121 | **32** | 2.91 | 32 | 121 | 3,872 |
| t=2, L=11, 2 pools | 2662 | 10 | 242 | **32** | 2.91 | 64 | 242 | 7,744 |
| t=3, L=16, 1 pool | 4096 | 15 | 256 | **243** | 15.19 | 243 | 256 | 62,208 |

(The $W_5$ subfamily's ν and τ are the copy count: all its members in one copy share the hub.) The best glued-wheel value at these levels is $h_{\max}=\lfloor(L+3)/5\rfloor=2$ and $3$ (SIGFOLD4), so the blow-up beats it by a factor $t^4$.

**Control** $(t,L)=(2,10)$: $5t=10\not<L$ while rule 5 holds ($495<1000$), so this row separates rule 1 from rule 5, which SIGFOLD4's controls could not do. The refiner runs 131 steps instead of 61, and 0 of 100 copies survive intact.

**Part 2 (arithmetic, both tables, $L\le1000$).** For every $L$ in the table the script asserts $t_{\max}=\lfloor(L-1)/5\rfloor$, that $t_{\max}+1$ fails, and (T0)/(T2) in closed form at $k(L)$. It computes $k(L)$ by exact binary search on `sigfold4.max_site` $\le L^{16}$ and reports $k\,t^5T/L^8$:

| L | table | μ_hub | μ_hub/L | k(L) | k t⁵T / m |
|---|---|---|---|---|---|
| 16 | ordinary | 243 | 15.2 | 559 | 0.0081 |
| 100 | final | 2,476,099 | 24,761 | 14,106 | 0.559 |
| 200 | final | 90,224,199 | 451,121 | 87,125 | **1.97** |
| 500 | ordinary | 9,509,900,499 | 1.9·10⁷ | 5,585,413 | **3.4** |
| 1000 | final | 3.1·10¹¹ | 3.1·10⁸ | 6,231,918 | **31.1** |

The Sidon check of the offsets is skipped for $n>400$ (the formula is the same as `sigfold4.sidon_offsets`). Total cost: 223 s wall and 3.19 GB peak RSS (GNU time) on the shared machine. The $(3,16)$ replay alone took 129 s.

## 4. What is still [open]

- **The exponent.** With atom size $a=6$ we have $\Theta(L^5)\le\max\mu\le O(L^6)$ (SIGFOLD2). Larger hubbed odd wheels $W_{2r+1}$ would give $\mu\gtrsim(L/(2r+1))^{2r+1}$ with $a=2r+2$, if they are minimally non-h-perfect and lay out the same way. This note does not check that. *(Update, P8m: [SIGFOLD6](SIGFOLD6.md) proves both for $r\ge2$, replays $r=3,4$, and sharpens SIGFOLD2's count to $O_a(L^{a-1})$, so $\max\mu=\Theta_a(L^{a-1})$ for even $a\ge6$, and $\mu=\exp(\Omega(L))$ when $r$ grows.)*
- **A merged cover bound.** §2 shows the signature-split sum is $\omega(m)$ on terminal outputs, while $\tau_{\rm nhp}=o(m)$ holds there trivially. A bound that charges overlapping classes to shared vertices, e.g. $\tau\le\sum_\sigma w_\sigma\nu_\sigma$ restricted to a vertex-disjoint system of classes, is needed and not given here.
- **(T3)/(T4) and reachability** of DENSITY-type hosts, unchanged (DENSITY head). Large windows: P8h.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold5.py > /tmp/erdos530-sigfold5.log
cmp sigfold5.log /tmp/erdos530-sigfold5.log
```
