# SIGFOLD8 — hub-free atoms of the blown-up odd wheels $B_{t,r}$ (Erdős #530, BOUND P8p)

This follows up [SIGFOLD6](SIGFOLD6.md) §4 item 2 and [SIGFOLD5](SIGFOLD5.md) §4 item 2: does $B_{t,r}$ have atoms that avoid the hub? See the [script](sigfold8.py) and its [log](sigfold8.log).

**Answer: no.** $R_{t,r}=B_{t,r}-\text{hub}$ is h-perfect for all $t\ge1$ and $r\ge2$. Every non-h-perfect induced subgraph of $B_{t,r}$ therefore contains the hub. On the SIGFOLD5/6 terminal outputs, $\tau_{\rm nhp}=kT$ exactly: one vertex per copy.

1. **[paper proof, §1] Replication lemma.** Let $H$ be h-perfect. Blow each vertex $i$ up into an independent set $P_i$ of size $t_i\ge1$, with $P_i$ complete to $P_j$ when $ij\in E(H)$ and anticomplete to it otherwise. The resulting graph $H[t_1,\dots,t_n]$ is h-perfect.
2. **[paper proof, §1] Corollary.** $R_{t,r}=C_{2r+1}[t,\dots,t]$ is h-perfect, and so is every induced subgraph of it. So every atom (minimally non-h-perfect induced subgraph) of $B_{t,r}$ contains the hub. On the SIGFOLD5/6 outputs (components = the $kT$ copies, asserted in SIGFOLD6 Part 1), the $kT$ hubs form a minimum cover, so $\tau_{\rm nhp}=kT$. Each copy contains a $W_{2r+1}$ and the copies are disjoint, which gives $\ge$. The signature sum on the same outputs is $\sum_\sigma\nu_\sigma\ge k\,t^{2r+1}T$ (SIGFOLD6 item 4). So merging all $t^{2r+1}$ classes through each hub loses nothing on this family.
3. **[exact computation, §2]** `twomap.h_facet_report` finds only $x\ge0$, edge and odd-hole facets on $R_{t,r}$ for $(t,r)=(1,2),(2,2),(1,3),(1,4)$. The control, the same report on $B_{1,2}=W_5$ and $B_{1,3}=W_7$, finds a non-trivial facet. That facet is checked in rationals: $\max_S w(S)=1$, while $x\equiv\frac13$ satisfies every clique and odd-hole row and has $w\cdot x=\frac76$ resp. $\frac{10}9>1$. Part C checks the lemma's key steps exactly for $(t,r)=(2,2),(3,2),(2,3)$: every odd hole of $R_{t,r}$ is a transversal, and there are $t^{2r+1}$ of them. On 40 random rational points of the h-polytope, each with 5 random weights, $w\cdot x\le\sum_iW_iy_i\le\alpha_w$.
4. **[open]** The general merged-cover question of SIGFOLD5 §4 item 2 is still open beyond this family: a bound $\tau_{\rm nhp}=o(m)$ on all terminal outputs that charges overlapping classes to shared vertices. Item 2 settles it only for the $B_{t,r}$ outputs, and more generally (§1, remark) for outputs that are independent-set blow-ups of a graph with small $\tau_{\rm nhp}$.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. The replication lemma [paper proof]

**Lean status.** `ErdosSwarm/Erdos530Replication.lean` Lean-checks the Lemma for finite blow-ups, empty parts allowed (`HPerfect.comap`), that every non-h-perfect induced subgraph of a blown-up wheel contains a hub vertex (`exists_hub_of_not_hPerfect`), the deletion of the parts over $X$ in the Remark (`HPerfect.comap_deletion`), and that $W_{2r+1}$, $r\ge2$, is not h-perfect (`not_hPerfect_wheel`); the terminal outputs and $\tau_{\rm nhp}=kT$ are not Lean-checked.

We use the convention of SIGFOLD6 §1. ${\rm HSTAB}(G)$ is cut out by $x\ge0$, the clique inequalities and the odd-cycle inequalities $x(C)\le(|C|-1)/2$, and $G$ is h-perfect when ${\rm HSTAB}(G)={\rm STAB}(G)$. The proof below uses only clique rows and odd-*hole* rows of $G$, so it also holds under the odd-hole convention of `twomap`.

**Lemma.** If $H$ is h-perfect, then $G=H[t_1,\dots,t_n]$ is h-perfect.

*Proof.* ${\rm STAB}(G)\subseteq{\rm HSTAB}(G)$ always holds. Let $x\in{\rm HSTAB}(G)$. For each $i$ pick $u_i\in P_i$ with $x_{u_i}=\max_{v\in P_i}x_v$, and set $y_i=x_{u_i}$.

The map $i\mapsto u_i$ is an isomorphism from $H$ onto $G[\{u_1,\dots,u_n\}]$, because $P_i,P_j$ are complete or anticomplete according to $ij\in E(H)$. So every clique $K$ of $H$ maps to a clique of $G$, and every odd cycle (or odd hole) $C$ of $H$ maps to an odd cycle (odd hole) of $G$. The corresponding rows of $x$ give $y(K)\le1$ and $y(C)\le(|C|-1)/2$. With $y\ge0$ this gives $y\in{\rm HSTAB}(H)={\rm STAB}(H)$.

Now let $w\in\mathbb R^{V(G)}$ and $W_i=\sum_{v\in P_i}\max(w_v,0)$. Then
$$w\cdot x\ \le\ \sum_i\sum_{v\in P_i}\max(w_v,0)\,x_v\ \le\ \sum_iW_iy_i\ \le\ \max_{I\ \text{stable in}\ H}\ \sum_{i\in I}W_i\ =\ \alpha_w(G).$$
The third step holds because $y\in{\rm STAB}(H)$. For the last equality: if $I$ is stable in $H$, then $\bigcup_{i\in I}\{v\in P_i:w_v>0\}$ is stable in $G$, since the parts are independent and pairwise anticomplete on $I$, and it has weight $\sum_{i\in I}W_i$. Conversely, every stable set $S$ of $G$ meets the parts of a stable set $I$ of $H$, and $w(S)\le\sum_{i\in I}W_i$.

So $x$ satisfies every valid inequality of the polytope ${\rm STAB}(G)$, and hence $x\in{\rm STAB}(G)$. ∎

**Corollary.** $C_{2r+1}$ ($r\ge2$) is series-parallel and hence t-perfect (Boulala–Uhry). It is triangle-free, so h-perfect (SIGFOLD6 §1). By the Lemma, $R_{t,r}=C_{2r+1}[t,\dots,t]$ is h-perfect, and by heredity (SIGFOLD6 §1) so is every induced subgraph. Let $A$ be a non-h-perfect induced subgraph of $B_{t,r}$. If $A$ avoided the hub, it would be an induced subgraph of $R_{t,r}$, which is impossible. So $A$ contains the hub.

In the terminal outputs of SIGFOLD5/6, the components are exactly the $kT$ copies of $B_{t,r}$. An atom is connected: it is 2-connected and has no clique cutset (Chvátal; see `twomap`). So each atom lies in one copy and contains that copy's hub. The set of hubs meets every atom, which gives $\tau_{\rm nhp}\le kT$. Each copy contains a $W_{2r+1}$ and the copies are disjoint, which gives $\tau_{\rm nhp}\ge kT$. ∎

**Remark (general blow-ups).** Let $G=H[t_1,\dots,t_n]$ and let $X\subseteq V(H)$ meet every non-h-perfect induced subgraph of $H$. Then $G-\bigcup_{i\in X}P_i=(H-X)[t_i]_{i\notin X}$ is h-perfect by the Lemma, so $\tau_{\rm nhp}(G)\le\min_X\sum_{i\in X}t_i$. For $B_{t,r}$, $H=W_{2r+1}$, $X=\{\text{hub}\}$ and $t_{\rm hub}=1$. Twin classes can therefore always be merged at the level of $H$. Outputs whose atoms are not organised by false twins are not covered (item 4).

## 2. Exact checks [exact computation]

`sigfold8.py` imports `sigfold6.blown_wheel` and `twomap.h_facet_report`, `stable_sets` and `is_induced_odd_hole` unchanged.

- **Part A.** Runs `h_facet_report` on $R_{t,r}$ for $(t,r)=(1,2),(2,2),(1,3),(1,4)$ ($n=5,10,7,9$). qhull proposes the facets; `twomap` rationalises each one and checks it exactly (validity, rank $n$ of the tight stable sets). All facets are $x\ge0$, edge or odd-hole rows.
- **Part B (control).** Runs the same report on $B_{1,2}=W_5$ and $B_{1,3}=W_7$. It returns a facet $w$ with hub coefficient $1$ and rim coefficients $\frac1r$. In rationals the script checks $w\ge0$ and $\max_Sw(S)=1$ by brute force. It also enumerates all cliques and odd holes and checks that $x\equiv\frac13$ satisfies their rows, while $w\cdot x>1$.
- **Part C.** For $(t,r)=(2,2),(3,2),(2,3)$, all induced odd cycles found by DFS are transversals ($32$, $243$, $128=t^{2r+1}$). It then checks the Lemma's chain exactly on 40 random rational points of ${\rm HSTAB}(R_{t,r})$ (random $x\ge0$ scaled onto the edge and hole rows), each with 5 random weights in $\{0..9\}$: the part-maxima satisfy $y_i+y_{i+1}\le1$ and $\sum y_i\le r$, and $w\cdot x\le\sum W_iy_i\le\alpha_w$.

**Runtime and memory.** The total is 14.1 s at 141 MB peak RSS (stderr). Part A $(2,2)$ takes 1.7 s; the rest of A and B take under 1 s each.

**Limits.** qhull does not finish within 240 s on $R_{2,3}$ ($n=14$), $R_{1,5}$ ($n=11$) or $R_{3,2}$ ($n=15$), so those cases are left to the paper proof. Part C has no such limit.

## 3. What is still [open]

- The general merged cover bound (SIGFOLD5 §4 item 2) on terminal outputs whose atoms are not organised by false twins.
- Odd atom sizes (SIGFOLD6 §4 item 1; that is P8n / SIGFOLD7, out of scope here).
- (T3)/(T4) and reachability, unchanged.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold8.py > /tmp/erdos530-sigfold8.log
cmp sigfold8.log /tmp/erdos530-sigfold8.log
```
