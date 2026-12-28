# SIGFOLD6 — blown-up odd wheels $W_{2r+1}$ on terminal outputs: the $\mu$ exponent (Erdős #530, BOUND P8m, t-161403c892)

Follow-up to [SIGFOLD5](SIGFOLD5.md) §4 item 1 ([open]: do larger hubbed odd wheels give $\mu\gtrsim(L/(2r+1))^{2r+1}$?). [Script](sigfold6.py) · [Log](sigfold6.log)

**Answer: yes, and the exponent is settled for every fixed even atom size.**

1. **[paper proof, §1]** For every $r\ge2$, $W_{2r+1}$ (hub + induced $C_{2r+1}$) is minimally non-h-perfect. Lay out the rim blow-up $B_{t,r}$ ($2r+1$ rim parts of $t$ vertices, hub complete to the rim, consecutive parts complete) as SIGFOLD5 lays out $B_t=B_{t,2}$. Then the unchanged refiner returns exactly the $kT$ copies, for either table, if and only if (within the layout) $t\le t_{\max}(L,r)=\lfloor(L-1)/(2r+1)\rfloor$: rule 1 binds and rule 5 is idle. Each hub carries $t^{2r+1}$ induced $W_{2r+1}$ with pairwise distinct $(4r+2)$-element signatures, so $\mu\ge\mu_{\rm hub}=\lfloor(L-1)/(2r+1)\rfloor^{2r+1}$ with atom size $a=2r+2$.
2. **[exact computation, §3]** Replays at $(r,t,L)=(3,2,15)$ and $(4,2,19)$, 1 pool, ordinary table, give exactly the 225 resp. 361 copies, every edge from its own rule-4 Yes, $\mu_{\rm hub}=128$ resp. $512$ distinct signatures. The control $(3,2,14)$, where only rule 1 fails, destroys all 196 copies.
3. **The exponent [paper proof, §2].** SIGFOLD2's count sharpens by one factor of $\Delta$: $\mu\le\sum_{j\le a}\tfrac1j\binom{\Delta j}{j-1}\le\sum_{j\le a}e\,(e\Delta)^{j-1}=O_a(L^{a-1})$. With item 1, **for each fixed even $a\ge6$, $\max\mu=\Theta_a(L^{a-1})$ on terminal outputs** of this kind: no factor of $L$ is left. For odd $a$ the wheels give only $\Omega(L^{a-2})$ ([open]).
4. **$r$ growing with $L$ [paper proof + exact arithmetic, §2, Part 2].** Taking $t=3$, $2r+1\approx(L-1)/3$ gives $\mu\ge3^{2r+1}=\exp((\tfrac{\ln 3}{3}-o(1))L)=\exp(\Omega(m^{1/8}))$: **superpolynomial**, with (T0)–(T2), (T5), $\Delta<L$ and rule 5 idle still asserted (in closed form, at the largest pool count $k(L,r)\ge1$). The atom size is then $a=\Theta(L)$, so this does not contradict item 3, and the signature-route sum $\sum_\sigma\nu_\sigma\ge k\,\mu_{\rm hub}T$ becomes $m^{\omega(1)}$ (Part 2, e.g. $3\cdot10^{148}\,m$ at $L=1000$).

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. $W_{2r+1}$, layout and refinement [paper proof]

**$W_{2r+1}$ is minimally non-h-perfect for $r\ge2$.** Recall that $G$ is h-perfect when ${\rm STAB}(G)$ is cut out by $x\ge0$, the clique inequalities and the odd-cycle inequalities $x(C)\le(|C|-1)/2$.
- *Not h-perfect.* For $r\ge2$ the rim $C_{2r+1}$ has no triangle, so the maximal cliques are the $2r+1$ triangles $\{h,c_i,c_{i+1}\}$. Every cycle of the wheel is the rim or $h$ plus an arc of $\ell\ge2$ consecutive rim vertices. The point $x\equiv\frac13$ satisfies every clique inequality ($3\cdot\frac13=1$) and every odd-cycle inequality ($|C|/3\le(|C|-1)/2$ iff $|C|\ge3$). With weights $1$ on the rim and $r$ on the hub, $x$ has weight $\frac{2r+1}3+\frac r3=r+\frac13$. A stable set is either $\{h\}$ (weight $r$) or a stable set of $C_{2r+1}$ (weight $\le r$). So $x\notin{\rm STAB}$. (For $r=1$, $W_3=K_4$ is perfect: the clique inequality of $K_4$ cuts $x$ off.)
- *Every proper induced subgraph is h-perfect.* h-perfection is hereditary: on the face $x_v=0$, a clique inequality through $v$ becomes the clique inequality of $K-v$, and an odd-cycle inequality through $v$ becomes $x(P)\le(|C|-1)/2$ for a path $P$ on $|C|-1$ (even) vertices, which is a sum of edge inequalities. So it suffices to check $W-v$. $W-h=C_{2r+1}$ and $W-c_i$ (the fan: hub + path $P_{2r}$) are outerplanar, hence series-parallel, hence t-perfect (Boulala–Uhry 1979), hence h-perfect (each clique inequality is implied on the t-polytope, ${\rm HSTAB}\subseteq{\rm TSTAB}={\rm STAB}$). ∎

Lean: [Erdos530HPerfect.lean](../../../ErdosSwarm/Erdos530HPerfect.lean) defines h-perfection and proves that it is hereditary, along with the certificate criterion used in the first item (P9cp); the wheel itself is not in Lean.

Part 0 of the script checks the first item exactly for $r=2,\dots,5$: it enumerates all cliques and all cycles, checks $x\equiv\frac13$ in rationals, and computes the weighted stability number $r$ by brute force. The $r=2$ case is SIGFOLD §3 / SIGFOLD5 §2.

**Layout.** $B_{t,r}$ has $n=(2r+1)t+1$ vertices, $e=(2r+1)(t+t^2)$ edges, hub degree $(2r+1)t$ and rim degree $2t+1$. It is laid out by `sigfold4.make_host(k, T, D, edges(B_{t,r}))` with the Erdős–Turán Sidon set $D$ of size $n$. SIGFOLD4 §1–2 / SIGFOLD5 §1 used only that the copy graph is connected, that $D$ is Sidon, and the two stop conditions. So the induction applies verbatim, and the process stops at the $kT$ copies exactly when
$$(2r+1)t<L\quad(\text{rule 1, hub})\qquad\text{and}\qquad\bigl((2r-1)t-1\bigr)(T-1)<V\quad(\text{rule 5, rim}).$$
Rule 1 implies rule 5 in both tables: $(2r-1)t-1<L$, so $((2r-1)t-1)(L^2-1)<L^3$ (ordinary) and $((2r-1)t-1)(16L^2-1)<16L^3<1024L^3$ (final). Hence $t_{\max}(L,r)=\lfloor(L-1)/(2r+1)\rfloor$ in both tables. Part 2 asserts this, and that $t_{\max}+1$ fails, for every $r$ with $t_{\max}\ge1$ at every listed $L$.

*Terminal properties.* These are as in SIGFOLD5 §1, since $n\le L$ and $e<L^2$: (T1) $\Delta=(2r+1)t<L$; (T5) every edge comes from its own rule-4 Yes; (T0)/(T2) hold in closed form at $k(L,r)$ (Part 2). (T3)/(T4) and reachability are out of scope, as in SIGFOLD3–5.

**Signatures.** For $c\in P_0\times\dots\times P_{2r}$, $\{h\}\cup c$ induces $W_{2r+1}$: non-consecutive parts are anticomplete, so the rim is an induced $C_{2r+1}$. Distinct $c$ give distinct vertex sets, hence distinct edge sets. All edge lengths are distinct (Sidon $D$, separated pool scales), and each edge's witness is the translation by its own length. So the $t^{2r+1}$ signatures through one hub are pairwise distinct, and $\mu\ge t^{2r+1}$. Each class has one member in each of the $T$ copies of its pool, so $\sum_\sigma\nu_\sigma\ge k\,t^{2r+1}T$.

## 2. The exponent [paper proof]

SIGFOLD2 bounds $\mu_x$ by the number of connected vertex sets of size $j\le a$ through $x$. Each such set is determined by a $j$-node subtree at the root of the rooted tree with $\Delta$ ordered children per node, and there are $FC(\Delta,j)=\frac1{(\Delta-1)j+1}\binom{\Delta j}{j}$ such subtrees. SIGFOLD2 bounds this by $(e\Delta)^j$. One factor is wasted: the root is fixed. Indeed $FC(\Delta,j)=\frac1j\binom{\Delta j}{j-1}$, and
$$\tfrac1j\binom{\Delta j}{j-1}\le\frac{(\Delta j)^{j-1}}{j\,(j-1)!}\le\frac{(\Delta j)^{j-1}e^{j-1}}{j\,(j-1)^{j-1}}=\frac{(e\Delta)^{j-1}}{j}\Bigl(1+\frac1{j-1}\Bigr)^{j-1}\le e\,(e\Delta)^{j-1},$$
using $(j-1)!\ge((j-1)/e)^{j-1}$ (and $FC=1$ at $j=1$). So
$$\mu\le\sum_{j=1}^{a}e\,(e\Delta)^{j-1}\le 2e\,(e\Delta)^{a-1}=O_a(L^{a-1})\qquad(\Delta<L).$$
Part 3 checks the identity in exact integers, and the bound in floats, for $2\le\Delta\le60$ and $j\le40$.

**Lean status.** `ErdosSwarm/Erdos530ConnectedCount.lean` (P9ee) Lean-checks that at most $\frac1j\binom{\Delta j}{j-1}$ connected $j$-vertex sets contain a given vertex of a finite graph of maximum degree $\le\Delta$; the estimate by $e\,(e\Delta)^{j-1}$, the resulting bound on $\mu$ and the terminal outputs are not Lean-checked.

**Lean status (P9ef).** `ErdosSwarm/Erdos530DegreeDeletion.lean` Lean-checks that at most $\sum_{i<a}(3\Delta)^i$ connected sets of at most $a$ vertices contain a given vertex when the maximum degree is $\le\Delta$, and the deletion bound of `Erdos530LocalMultiplicity.lean` with this sum in place of $\mu$; the terminal outputs and the lower bounds on $\mu$ from them are not Lean-checked.

**Fixed $a$.** For even $a=2r+2\ge6$, §1 gives $\mu\ge\lfloor(L-1)/(a-1)\rfloor^{a-1}$, so $\max\mu=\Theta_a(L^{a-1})$. The constants differ by about $(e(a-1))^{a-1}$. SIGFOLD5's "one factor of $L$ open" for $a=6$ is closed: $\max\mu=\Theta(L^5)$ there. For odd $a$, the wheel with $a-1$ vertices gives $\Omega(L^{a-2})$ against $O(L^{a-1})$ ([open]).

**$r$ growing.** $\max_r\lfloor(L-1)/(2r+1)\rfloor^{2r+1}$ is attained at $t=3$ for $L\ge50$ (Part 2, which scans every $r$), giving $\ln\mu/L\to\frac{\ln3}3\approx0.366$ (log: 0.363–0.366 for $L=100$–$1000$). This value is $\exp(\Theta(L))$, superpolynomial in $L$ and in $m=L^8$. All terminal properties asserted in Part 2 hold, because they use only $n\le L$, $e<L^2$ and $\Delta<L$. The consequence for the signature route is that SIGFOLD5 §2's conclusion strengthens from $\sum_\sigma\nu_\sigma=\Theta(m^{29/24})$ to $m^{\omega(1)}$: unless atom size is bounded, the local term $1+a(\mu-1)$ is useless on terminal outputs. Meanwhile $\tau_{\rm nhp}\le|U|=O(m^{17/24})$ trivially.

## 3. Exact computation [exact computation]

`sigfold6.py` imports `sigfold4.py` / `sigfold5.py` unchanged (and through them `sigfold.py`, `reach_fastrefine.py`, `census.py`, `density.py`, `sidon.py`). The W-check `is_odd_wheel` is new; SIGFOLD5's `is_w5` covers only $r=2$. Each wheel's edges are listed directly, without `sigfold.A_edges`, because the latter scans every edge and is too slow at $t^{2r+1}T$ wheels.

| row | live | Δ | copies | hub $W_{2r+1}$ per copy | μ_hub | μ_hub/L | N | Σν_σ (W subfamily) | steps |
|---|---|---|---|---|---|---|---|---|---|
| r=3 t=2 L=15, 1 pool | 3375 | 14 | 225 | 128 | **128** | 8.53 | 128 | 28,800 | 43 |
| r=4 t=2 L=19, 1 pool | 6859 | 18 | 361 | 512 | **512** | 26.95 | 512 | 184,832 | 55 |

On each row the script asserts: output = exactly the copies, steps $=ke+1$, each edge's origin is ("4yes", its own record pair), components = copies, each copy's edges are $B_{t,r}$'s, max(host) $=$ `sigfold4.max_site`, (T0)–(T2), the rule-5 load and $\Delta=(2r+1)t<L$; each hub set is an induced $W_{2r+1}$; the $t^{2r+1}$ signatures are pairwise distinct, of size $4r+2$, and equal across the pool.

**Control** $(r,t,L)=(3,2,14)$: $7t=14\not<L$ while rule 5 holds ($1755<2744$). The refiner runs 239 steps instead of 43, and 0 of 196 copies survive intact.

**Part 2** (both tables, $L\in\{15,21,50,100,200,500,1000\}$) is in the log: $\mu_{\rm hub}$ for $r=2,3,4$, the best $r$ (with $t$), $k(L,r)$ and $k\,\mu_{\rm hub}T/L^8$. Sample rows:

| L | best r | t | a | μ_hub | ln μ / L | k t^{2r+1}T / m (ordinary) |
|---|---|---|---|---|---|---|
| 50 | 7 | 3 | 16 | 14,348,907 | 0.330 | 13.2 |
| 100 | 16 | 3 | 34 | 5.56·10¹⁵ | 0.363 | 4.6·10⁸ |
| 1000 | 166 | 3 | 334 | 7.61·10¹⁵⁸ | 0.366 | 3·10¹⁴⁸ |

Cost: 224 s wall time and 9.9 GB peak RSS (GNU time) on the shared machine. The $(4,2,19)$ replay alone takes ~160 s and dominates the RSS. Without it the script takes ~90 s and 2.5 GB. Two runs give identical logs.

## 4. What is still [open]

- **Odd atom sizes**: $\Theta(L^{a-2})$ vs $O(L^{a-1})$.
  → Settled in [SIGFOLD7](SIGFOLD7.md): blown-up odd antiholes give $\Theta_a(L^{a-1})$ for every odd $a\ge7$; $a\le5$ has no atom.
- **A merged cover bound** (SIGFOLD5 §4 item 2). After item 4 above, any $o(m)$ route through signatures must merge classes, e.g. by charging to the hub. Here one hub per copy covers every hub-wheel. Whether $B_{t,r}$ has other atoms avoiding the hub (blown-up odd cycles with twins) is not decided here.
  - *Settled for this family in [SIGFOLD8](SIGFOLD8.md) (P8p):* $B_{t,r}-$hub is h-perfect (replication lemma), so every atom contains the hub and $\tau_{\rm nhp}=kT$ on these outputs; the general merged-cover question stays [open].
- **(T3)/(T4) and reachability** of DENSITY-type hosts, unchanged.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold6.py > /tmp/erdos530-sigfold6.log
cmp sigfold6.log /tmp/erdos530-sigfold6.log
```
