# FRACCOVER — fractional nhp cover of the Möbius hosts (Erdős #530, BOUND P9j, t-683a357ca1)

Follow-up to [COVER.md](COVER.md) §5 item 3, route (b), and [MOBTERM.md](MOBTERM.md) §4. [Script](fraccover.py) · [Log](fraccover.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Definitions.** $G[X]$ is EP2's induced odd subdivision of the Möbius grid $H=M(k,k)$, built by `ep2.embed_mobius(k,k,9,5,5,30,5)`: every edge of $H$ becomes a routed path of odd length, and $E(G[X])$ is exactly the union of those paths (`ep2.check_embedding`).
- $\tau^*_{\rm nhp}(G):=\min\sum_v y_v$ over $y\ge0$ with $y(V(A))\ge1$ for every non-h-perfect induced subgraph $A$.
- $\tau_{\rm nhp}$ is the integral version.
- $\nu_{\rm nhp}$ is the maximum number of vertex-disjoint non-h-perfect induced subgraphs.

## 1. Answer

| $k$ | $\nu_{\rm nhp}$ | $\tau^*_{\rm nhp}(G[X])$ | $\tau_{\rm nhp}(G[X])$ |
|---|---|---|---|
| 3 | 1 | **$=9/8$** [exact computation, §3] | $=2$ (P9i, [MOBTERM_TAU](MOBTERM_TAU.md)) |
| 5 | 1 | **$=7/4$** ([FRACCOVER2](FRACCOVER2.md)) | $\ge2$ (EP2) |
| 7 | 1 | **$=267/112$** ([FRACCOVER2](FRACCOVER2.md)) | $\ge3$ (EP2/MOBTERM) |
| 9 | 1 | **$=4889/1620$** ([FRACCOVER3](FRACCOVER3.md)) | $\ge4$ (MOBTERM_LK §5) |
| every odd $k\ge3$, EP4 hosts | 1 | $\frac{k(k-1)}{2(2k-1)}\le\tau^*\le k/2$ [paper proof, §§2, 4] | $\ge(k-1)/2$ (EP3 §3 + EP4 §4 + EP3C) |

- Rows $k=3,5,7,9$ are EP2's searched hosts `ep2.embed_mobius(k,k,9,5,5,30,5)` (the hosts MOBTERM uses). The equalities combine exact fractional packings of certified witnesses with covers of every non-h-perfect induced subgraph (§3 for $k=3$, [FRACCOVER2](FRACCOVER2.md) for $k=5,7$, [FRACCOVER3](FRACCOVER3.md) for $k=9$).
- The last row concerns EP4’s explicit hosts with sums $\{0,5\}$ and lengths $\{1,13k\}$. For every odd $k\ge3$, the core is a component of a final-refinement terminal graph. Its other components are pad edges and one isolated vertex. [EP4TERM §§1–3](EP4TERM.md)
- $\nu_{\rm nhp}\le1$ is EP2 §2 [paper proof, cited]; it needs only an induced odd subdivision of $M(k,k)$, so it covers both host families (EP4 §4). It is $\ge1$ because certified witnesses exist.

**What this says about route (b).** A fractional or half-integral cover beats the integral one at small $k$: $\tau^*=9/8$ against $\tau=2$ at $k=3$. It also comes with a half-integral cover of size $k/2$ for every odd $k$.
- It does **not** give $\tau^*=O(\nu)$. On EP4's hosts $\nu_{\rm nhp}=1$ while $\tau^*_{\rm nhp}\ge k(k-1)/(2(2k-1))\sim k/4$ [paper proof, §4]. So $\tau^*_{\rm nhp}=\Theta(k)$ with $\nu_{\rm nhp}=1$, and route (b) fails on these two-pair hosts for unbounded $k$.
- The same linear fractional lower bound holds on the whole EP4 terminal graph. All minimal obstructions lie in the core. [EP4TERM §3](EP4TERM.md)
- MOBTERM's $k=7$ terminal row forces $c^*\ge267/112$ in a fractional analogue $\tau^*\le c^*\nu$ ([FRACCOVER2 §2](FRACCOVER2.md)). MOBTERM_LK's $k=9$ terminal row raises this to $c^*\ge4889/1620>3$ ([FRACCOVER3 §3](FRACCOVER3.md)).

## 2. Upper bound $\tau^*_{\rm nhp}\le k/2$, half-integral, every odd $k$ [paper proof]

Let $c_1,\dots,c_k$ be the closure paths, i.e. the images of the closure edges $(r,k-1)\text{–}(k-1-r,0)$. Pick one interior vertex $z_i$ of each $c_i$. This needs each closure path to have length $\ge3$. On the $k=3,5,7$ hosts each has $\ge4$ interior vertices (asserted). Put $y_{z_i}=1/2$ and $y=0$ elsewhere, so $\sum y=k/2$.

Let $A$ be a non-h-perfect induced subgraph of $G[X]$. We show $y(V(A))\ge1$ in four steps.

1. **$A$ is not t-perfect.** $G[X]$ is triangle-free (asserted for $k=3,5,7$ by `fraccover.py`; for general $k$ this is a hypothesis, see the last paragraph of this section). For triangle-free graphs, t-perfect ⇒ h-perfect ([paper proof] in MOBTERM_TAU Lemma 4, repeated here in short: the cliques are vertices and edges, and every odd-circuit inequality follows from odd-hole and edge inequalities by induction on chords). Take the contrapositive.
2. **$A$ contains an odd-$K_4$ subdivision $K$ as a subgraph.** This is the contrapositive of Gerards–Shepherd [cited: *The graphs with all subgraphs t-perfect*, SIAM J. Discrete Math. 11 (1998) 524–545]: a graph with no odd-$K_4$ subdivision is t-perfect. Hypotheses: $A$ is a finite simple graph. "Odd-$K_4$ subdivision" means a subgraph (not necessarily induced) that subdivides $K_4$ with all four triangle images (faces) odd.
3. **$K$ contains at least two whole closure paths.**
   - Interior vertices of routed paths have degree 2 in $G[X]$. $K$'s branch vertices have degree 3 in $K\subseteq G[X]$, so they are vertices of $H$.
   - Hence every $K$-path is a concatenation of whole routed paths. In particular a closure path meets $K$ either not at all or entirely inside one $K$-path.
   - By Lemma 1 of MOBTERM_TAU [paper proof; EP2's `signed_colouring` asserts it on every host], a cycle of $G[X]$ has length $\equiv$ (number of closure paths on it) mod 2. So each of the 4 odd faces of $K$ carries an odd number, hence $\ge1$, of closure paths.
   - Each $K$-path lies on exactly 2 faces. Counting pairs (face, closure path on it) gives $4\le\sum_{\text{faces}}\#\{\text{closure paths}\}=2\cdot\#\{\text{closure paths in }K\}$.
4. **Conclusion.** $V(A)\supseteq V(K)\ni z_i,z_j$ for two distinct closure paths, so $y(V(A))\ge1/2+1/2=1$. ∎

The only properties used are: odd routed paths, closure paths of length $\ge3$, $E(G[X])$ equal to the union of the paths, triangle-free, and $k,L$ odd (for Lemma 1). So the bound holds for every such induced odd subdivision of $M(k,L)$, with $L$ odd: $\tau^*_{\rm nhp}\le\tau^{1/2}_{\rm nhp}\le k/2$. Compare $\tau_{\rm nhp}\le k-1$ (P9i's integral bound).

On the instances `fraccover.py` asserts step 3's conclusion on every witness: each witness contains 2 or 3 whole closure paths, and no closure path is cut. It also asserts that this $y$ covers every witness.

At $k=3$ the bound $3/2$ is **not** tight: the exact value is $9/8$ (§3).

## 3. Exact computation (`fraccover.py`)

For $k=3,5,7$ (the EP2 Part 2 / MOBTERM hosts, $n=161,487,989$) the script:

- **Witnesses.** It takes EP2's `family(k,k)`, lifted to $G[X]$ as in `ep2.main`, and at $k=3$ also MOBTERM's nine masks (`mobterm_k3masks.py`). Every witness in the support of a packing is certified non-h-perfect by `ep3.check_atom_full`: the odd holes are exactly the four faces, and there is an exact $w\cdot x=\alpha_w+1$ certificate. The script asserts $\texttt{cert[3]}=\texttt{cert[4]}+1$.
- **LPs.** It solves the packing LP $\max\sum\lambda_A$ s.t. $\sum_{A\ni v}\lambda_A\le1$, and the covering LP, with HiGHS. It rounds both to rationals (denominator $\le10^6$), scales them to exact feasibility, and asserts feasibility in `Fraction` arithmetic. At every $k$ the two exact values coincide, so the witness family's $\tau_f$ is exact by LP duality.
- **Exhaustive $k=3$.** It enumerates all $2^{15}$ edge subsets of $H=M(3,3)$ and keeps the $K_4$-subdivisions (`ep3.k4_structure`) whose four faces are odd. By step 3 of §2, every odd-$K_4$ subdivision of $G[X]$ is the lift of such a subgraph, so this lists **all** of them: 63. All 63 are certified non-h-perfect.
  - The exact packing over the 63 is $9/8$: weight $1/8$ on 9 witnesses.
  - The exact cover of all 63 is $9/8$: weight $1/8$ on each of the 9 branch vertices.
  - By §2 steps 1–2, every non-h-perfect $A$ contains one of the 63, so that cover is a valid nhp cover. Hence **$\tau^*_{\rm nhp}(G[X])=9/8$ at $k=3$**.

| $k$ | witnesses | exact packing = exact cover over them | support of the packing |
|---|---|---|---|
| 3 | 15 (7 family + 8 masks); exhaustive 63 | $9/8$ (both) | 9 witnesses, $1/8$ each |
| 5 | 170 (family) | $8/5$ | 5 witnesses |
| 7 | 1183 (family) | $109/49$ | 11 witnesses |

The witness families at $k=5,7$ are not exhaustive. So $8/5$ and $109/49$ are lower bounds for $\tau^*_{\rm nhp}$, and $k/2$ (§2) is the upper bound. The cover found by this LP is certified only on the family. The full-host equalities in §1 use the larger packings and the short-face cover check of [FRACCOVER2](FRACCOVER2.md).

- **Criterion-3 assertions.** At $k=3$ a missing certificate on any of the 63 fails the run, and both counts are asserted to be 63. The exact values $9/8$ ($k=3$, family and exhaustive), $8/5$, $109/49$ are asserted, with packing = cover. The HiGHS decimals in the log are labelled numerical; only the `Fraction` values are exact.

Runtime: 12.8 s wall for $k=3,5,7$ plus the EP4 incidence check (shared 4-core host; machine-dependent), peak RSS 147 MB (`/usr/bin/time -v`). Two runs reproduced `fraccover.log` byte for byte (`cmp`).

## 4. What this does and does not imply

**Linear lower bound on EP4's hosts, every odd $k\ge3$ [paper proof].** Put $m=(k-1)/2$.
- *Column members.* EP3 §3 defines them: a row-pair loop $A_a$ (rows $a$ and $a'=k-1-a$, $0\le a<m$, with their two closure paths) together with the column segments $(a,c)\dots(a',c)$ for two columns $c_1<c_2$. There are $m\binom k2$ of them. On EP4's host each lifts to an induced odd-$K_4$ subdivision of C4 type with long matching paths (EP4 §4), which is non-h-perfect by EP3C's Theorem (EP3C §4).
- *Incidence.* By EP4 §4, every site lies on at most one row-pair loop and in at most one column. Pick a member uniformly: loop uniform among $m$, pair uniform among $\binom k2$, independently. A site on loop $A_a$ is used with probability $\le1/m$ through the loop. A site in column $c$ is used with probability $\le\Pr[c\in\{c_1,c_2\}]=2/k$ through the columns. Every site of a member is on its loop or in one of its columns, so each site's inclusion probability is $\le1/m+2/k$.
- *Packing.* Weight $\lambda_A=\big(m\binom k2\,(1/m+2/k)\big)^{-1}$ on every column member is a feasible fractional packing (site loads $\le1$), of total $\frac{1}{1/m+2/k}=\frac{mk}{k+2m}=\frac{k(k-1)}{2(2k-1)}$.
- So $\frac{k(k-1)}{2(2k-1)}\le\tau^*_{\rm nhp}\le\frac k2$ on EP4's hosts, with $\nu_{\rm nhp}=1$. The upper bound is §2: EP4's hosts are induced odd subdivisions of $M(k,k)$ with every routed path of odd length $\ge5$, hence triangle-free with closure paths of length $\ge3$, and $k=L$ is odd.
- [exact computation] `fraccover.py` builds EP4's hosts for $k=3,5,\dots,15$ (`ep4.build`), forms all $m\binom k2$ column members and asserts that the maximum site incidence is $\le\binom k2+m(k-1)$, which is the bound above times $m\binom k2$. The exact uniform packing $m\binom k2/\max(\text{incidence})$ is printed: e.g. $21/11$ at $k=7$ and $35/9$ at $k=15$. This part certifies no member; non-h-perfection is EP3C's paper proof.

**Consequences.**
- **COVER §5 route (b) on these hosts [answered].** The fractional cover avoids the integral gap at $k=3$ ($9/8$ vs $2$) and has a half-integral cover of size $k/2$ for every $k$. That matches the integral lower bound $(k-1)/2$ up to $+1/2$ and halves P9i's integral upper bound $k-1$. But it does **not** give a constant: on EP4's two-pair hosts $\tau^*_{\rm nhp}=\Theta(k)$ while $\nu_{\rm nhp}=1$.
- **EP2's searched hosts ($k=3,5,7$).** The values in §3 are exact for the witness families. EP2's Part 1 log gives the family's $\tau_f$ in $H$ itself as $1,\ 1.6,\ 2.2245,\ 2.8532,\ 3.4834,\ 4.1143$ for $k=3,\dots,13$. Those are HiGHS values, **numerical** only, not exactly verified here; only $k\le7$ is exact (§3).
- **Terminal graphs and MOBTERM's $c\ge3$ [unchanged].** MOBTERM's bound is an integral statement from $\tau_{\rm family}=3$ at $k=7$. In a fractional analogue $\tau^*\le c^*\nu$ on terminal graphs, the $k=7$ terminal row forces $c^*\ge267/112$ by the full-host equality. The cover extends by zero on the disjoint pads and dummy, and the packing stays in $G[X]$ ([FRACCOVER2 §2](FRACCOVER2.md)).
- **Terminal graphs [paper proof].** Across EP4’s padded family $\tau^*_{\rm nhp}/\nu_{\rm nhp}\ge k(k-1)/(2(2k-1))$. Consequently no constant $c^*$ works uniformly for the final refiner over all its input containers. Reachability from the full interval remains open. [EP4TERM §3](EP4TERM.md)
- Not claimed: anything about terminal graphs beyond these hosts, or about general $o(m)$ criteria.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B fraccover.py > fraccover.log      # ~13 s wall, peak RSS ~148 MB
```

Requires scipy (HiGHS), like `ep.py`. It imports `ep.py`, `ep2.py`, `ep3.py` and `ep4.py` unchanged; the nine masks are the data of `mobterm_k3masks.py`. It is deterministic, prints timings to stderr only, and refuses to run without assertions.
