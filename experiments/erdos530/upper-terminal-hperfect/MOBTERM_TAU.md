# MOBTERM_TAU — exact τ_nhp of the full k=3 Möbius host (Erdős #530, BOUND P9i, t-66e68d8b38)

Follow-up to [MOBTERM.md](MOBTERM.md) §4 ("Only an inequality for the full host"). [Script](mobterm_tau.py) · [Log](mobterm_tau.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Question.** MOBTERM §4 shows $\tau_{\rm nhp}(G[X])\ge2$ for $G[X]=$ `ep2.embed_mobius(3,3,9,5,5,30,5)`, using nine certified non-h-perfect witnesses with empty intersection, while $\tau_{\rm family}=1$. What is the exact value?

**Answer: $\tau_{\rm nhp}(G[X])=2$ and $\nu_{\rm nhp}(G[X])=1$, so $\tau_{\rm nhp}/\nu_{\rm nhp}=2=k-1$ at $k=3$.**
- Lower bound: [exact computation], from MOBTERM §4 and re-certified here.
- Upper bound: [paper proof] (§2), resting on hypotheses that are [exact computation] (§3).
- The same argument gives $\tau_{\rm nhp}\le k-1$ for every triangle-free induced odd subdivision of $M(k,L)$ ($k,L$ odd) [paper proof] (§4). The matching lower bound $(k-1)/2$ is known only for the square two-pair hosts of EP4/EP3C, not for every such host (§4).

## 1. Setting

$H=M(3,3)$ is the Möbius grid of `ep2.mobius`: rows and columns $0..2$, grid edges, and the three closure edges $(r,2)\text{–}(2-r,0)$. $G[X]$ is EP2's induced subdivision of $H$: every edge $e$ of $H$ becomes a routed path $P_e$ of **odd** length. `ep2.check_embedding` and `mobterm_tau.py` assert that $E(G[X])$ is exactly the union of the path edges. So every interior vertex of a path has degree 2 in $G[X]$, and every cycle of $G[X]$ is the subdivision of a cycle of $H$ (it traverses each path it enters completely). $G[X]$ has 161 vertices and 167 edges. Its path lengths lie in $\{5,9,23,29,31\}$, and it is triangle-free (asserted).

## 2. Upper bound $\tau_{\rm nhp}\le2$ [paper proof]

Let $a,b,c$ be the three closure paths. Let $S=\{s_a,s_b\}$ with $s_a$ an interior vertex of $P_a$ and $s_b$ an interior vertex of $P_b$. Put $G'=G[X]-S$.

**Lemma 1 (parity).** A cycle $C$ of $G[X]$ has $|C|\equiv$ (number of closure paths on $C$) $\pmod 2$.
*Proof.* Colour the vertices $(r,c)$ of $H$ by $r+c \bmod 2$. Grid edges join different colours. The closure edge $(r,L-1)\text{–}(k-1-r,0)$ joins colours $r+L-1\equiv r$ and $k-1-r\equiv r$, which are equal because $k$ and $L$ are odd. So a cycle of $H$ uses an even number of grid edges. Every path $P_e$ is odd, so $|C|\equiv$ (number of $H$-edges of $C$) $\equiv$ (number of closure edges of $C$). EP2's `signed_colouring` asserts the same parity statement on every host. ∎

**Lemma 2.** Every odd cycle of $G'$ contains every interior vertex of $P_c$. Hence $G'-v$ is bipartite for every interior vertex $v$ of $P_c$.
*Proof.* An odd cycle uses an odd number of closure paths (Lemma 1), so at least one. $P_a$ and $P_b$ have lost an interior vertex, so neither lies on any cycle of $G'$. So the cycle uses $P_c$, and since a cycle traverses each path it enters completely, it contains all of $P_c$. ∎

**Lemma 3.** $G'$ contains no odd-$K_4$ subdivision, i.e. no subgraph $K$ that subdivides $K_4$ with all four face cycles (images of the triangles of $K_4$) odd.
*Proof.* Suppose $K$ is one. By Lemma 2, each of its four odd face cycles contains $v$. But each edge of $K_4$ lies in exactly 2 of the 4 triangles and each vertex of $K_4$ lies in exactly 3. So a branch vertex of $K$ lies on 3 face cycles, an interior vertex of a $K$-path lies on 2, and a vertex outside $K$ lies on none. Contradiction. ∎

**Theorem [cited]** (Gerards–Shepherd, *The graphs with all subgraphs t-perfect*, SIAM J. Discrete Math. 11 (1998) 524–545). A graph with no odd-$K_4$ subdivision is t-perfect. That is, ${\rm STAB}(G)=\{x\ge0,\ x_v\le1 \text{ on isolated vertices},\ x_u+x_v\le1 \text{ on edges},\ x(C)\le(|C|-1)/2 \text{ on odd circuits}\}$.

Hypothesis check for $G'$:
- "Subdivision" means any subgraph, not necessarily induced, and Lemma 3 excludes every such subgraph.
- $G'$ is a simple finite graph.

So $G'$ is t-perfect.

**Lemma 4.** A triangle-free t-perfect graph is h-perfect.
*Proof.*
- In a triangle-free graph the cliques are the vertices and edges. So $H(G)=\{x\ge0,\ x_v\le1 \text{ on isolated vertices},\ \text{edge rows},\ x(C)\le(|C|-1)/2 \text{ on odd holes}\}$, and here every odd hole has length $\ge5$.
- Every odd-circuit row is implied by the edge rows and the odd-hole rows. Induct on $|C|$. If $C$ has a chord $uv$, the chord splits $C$ into an odd cycle $C_1$ and an even cycle $C_2$ through $uv$, with $|C|=|C_1|+|C_2|-2$. The $|C_2|-2$ vertices of $C_2-\{u,v\}$ form a path with an even number of vertices, covered by $(|C_2|-2)/2$ disjoint edges. Adding $x(C_1)\le(|C_1|-1)/2$ (induction) to these edge rows gives $x(C)\le(|C|-1)/2$.
- So $H(G)={\rm TSTAB}(G)={\rm STAB}(G)$. ∎

$G'$ is triangle-free because $G[X]$ is (asserted). So **$G'$ is h-perfect** and $\tau_{\rm nhp}(G[X])\le|S|=2$.

## 3. What the script asserts [exact computation, `mobterm_tau.py`]

1. Every routed path has odd length. Path interiors have degree 2. $E(G[X])$ equals the union of the path edges. $G[X]$ is triangle-free and is **not** bipartite.
2. **Lower bound.** All nine MOBTERM §4 witnesses (masks from `mobterm_k3masks.py`) are re-certified with `ep3.check_atom_full`: odd holes are checked, and $w\cdot x=\alpha_w+1$ with $\alpha_w$ exact. Their intersection is empty, and no vertex lies in all nine. The exact minimum hitting set of the nine (MILP `ep.solve_pack_cover`, re-verified) has size 2. So $\tau_{\rm nhp}\ge2$.
3. **Upper-bound hypotheses, on all 2116 choices of $S$.** These are all three pairs $\{a,b\}$ and every interior vertex of each:
   - $S$ hits all nine witnesses (a consistency check);
   - $G[X]-S$ is still not bipartite;
   - $G[X]-S-v$ is bipartite, by an explicit 2-colouring checked on every edge, for **every** interior vertex $v$ of the third closure path. This is Lemma 2 on the instance.

   Example: $S=\{6709,6727\}$ (sites), the first interior vertices of closure paths $(0,8)$ and $(2,6)$.

$\nu_{\rm nhp}(G[X])\le1$ is EP2 §2 [paper proof, cited], and $\nu_{\rm nhp}\ge1$ because $G[X]$ contains certified non-h-perfect subgraphs. MOBTERM §4 notes that pad components are $K_2$ and the dummy is isolated. So the k=3 terminal graph of MOBTERM's final- and ordinary-table rows also has $\tau_{\rm nhp}=2$ and $\nu_{\rm nhp}=1$.

## 4. All $k$: upper bound [paper proof], lower bounds only where certified

**Upper bound [paper proof].** Let $G[X]$ be an induced odd subdivision of $M(k,L)$ ($k,L$ odd) as built by `ep2.embed_mobius`, and assume it is triangle-free. Delete one interior vertex from each of $k-1$ of the $k$ closure paths. Lemmas 1–4 hold verbatim, with $v$ an interior vertex of the remaining closure path. So
$$\tau_{\rm nhp}(G[X])\;\le\;k-1,\qquad \nu_{\rm nhp}(G[X])\le 1\ \text{(EP2 §2)}.$$
More generally the argument gives $\tau_{\rm nhp}(G)\le\max(0,{\rm oct}(G)-1)$ for any triangle-free graph $G$, where ${\rm oct}$ is the minimum odd-cycle vertex transversal (for ${\rm oct}=0$, $G$ is bipartite, hence h-perfect).

**Lean (P9df):** [`Erdos530HPerfectAlmostBipartite`](../../../ErdosSwarm/Erdos530HPerfectAlmostBipartite.lean) checks this general bound for every finite graph with ${\rm oct}\ge1$, triangles allowed (`hPerfect_of_transversal`). That the routed hosts have an odd cycle transversal of $k$ vertices, and so the bound $k-1$ for them, stays on paper.

**No general lower bound.** $(k-1)/2$ is **not** a lower bound for every such host. Counterexample (cx-north-wren, review 64803): `embed_mobius(9,3,9,5,5,30,5)` is a triangle-free 823-site host meeting the hypotheses above with $k=9$, yet deleting the three middle-row sites 11112, 11121, 11130 leaves a bipartite graph, so $\tau_{\rm nhp}\le3<4$. On rectangular hosts the odd cycles need not be forced through the closure paths one row-pair at a time, and the upper bound $k-1$ can be far from tight.

**Lower bounds that are known.**
- $k=3$: $\tau_{\rm nhp}=2$ exactly (§§2–3).
- $k\le7$ rows of MOBTERM §2 and MOBTERM_LK §5's $k=9$ terminal row: $\tau_{\rm nhp}\ge\tau_{\rm family}$ = 1, 2, 3, 4 respectively [exact computation; MOBTERM_LK §5 gives $\tau_{\rm nhp}\ge4$, $\nu_{\rm nhp}=1$ at $k=9$].
- Square two-pair hosts of EP4 ($M(k,k)$, $\Delta=4$, $B=13k$), every odd $k\ge3$: $\tau_{\rm nhp}\ge(k-1)/2$, $\nu_{\rm nhp}=1$ [paper proof, cited: EP4 §4 and EP3C §4]. On these hosts (triangle-free, since every path has length $\ge5$) the upper bound above applies, so $(k-1)/2\le\tau_{\rm nhp}\le k-1$ and $\tau_{\rm nhp}/\nu_{\rm nhp}=\Theta(k)$.

Consequences:
- **MOBTERM's "$c\ge3$" [unchanged].** That bound comes from the $k=7$ row ($\tau_{\rm family}=3$). The k=3 row now gives exactly $\tau_{\rm nhp}/\nu_{\rm nhp}=2$, which does not improve it. On the full $k=7$ host only $3\le\tau_{\rm nhp}\le6$ is known; the exact value is **[open]**. Update ([MOBTERM_TAU2.md](MOBTERM_TAU2.md), P9k): $\tau_{\rm nhp}=4$ exactly at $k=5$ and $5\le\tau_{\rm nhp}\le6$ at $k=7$, so $c\ge5$ [exact computation].
- **Möbius hosts cannot certify more than $c\ge k-1$ at level $k$** [paper proof]: on any triangle-free host above, $\tau_{\rm nhp}/\nu_{\rm nhp}\le k-1$. At $k=3$ the family undercounts the full host by exactly a factor 2.
- **Asymptotics [paper proof].** For each odd $k\ge3$, [EP4TERM §§1–3](EP4TERM.md) realizes the [EP4](EP4.md) square host as a component of a final-refinement terminal graph with $\nu_{\rm nhp}=1$. In fact $\tau_{\rm nhp}=k-1$ on this whole graph. Every route in the induced subdivision is odd and has length at least five, so [MOBTERM_TAU9 §3](MOBTERM_TAU9.md) gives $k-1$ on the core. All other components are isolated edges and one isolated vertex, so the minimal obstructions and their hitting number are unchanged. Thus no constant bounds $\tau_{\rm nhp}/\nu_{\rm nhp}$ uniformly over the final refiner's input containers. Reachability from the full interval remains **[open]**.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau.py > mobterm_tau.log      # 2:08 wall, peak RSS 66 MB
```
Two runs reproduced the log byte for byte (`cmp`). Deterministic, timings on stderr only, and refuses to run without assertions. Imports `ep.py`, `ep2.py` and `ep3.py` (and through them COVER/census), with nothing copied; the nine masks are the data of `mobterm_k3masks.py`.
