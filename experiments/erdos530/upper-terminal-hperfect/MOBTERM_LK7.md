# MOBTERM_LK7 — ν_nhp of the L=11 final graph H = G[X] + S is at least 2 (Erdős #530, BOUND P9aq, t-9ec5493e0a)

Erdős #530, BOUND P9aq. This note answers [MOBTERM_LK6 §3](MOBTERM_LK6.md) [open] item 1, the downstream step on $H$. Notation is that of MOBTERM_LK6. $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $|X|=2473$. $G[X]$ is the four-relation graph (2,583 edges). $S$ is the 187 rule-4 No edges of [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt), and $H=G[X]\cup S$. [Script](mobterm_lk7.py) · [Log](mobterm_lk7.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b): the transfer fails for $H$.** $H$ has two vertex-disjoint induced subgraphs that are not h-perfect, so $\nu_{\rm nhp}(H)\ge2$ **[exact computation + paper proof]**. This breaks the step $\nu_{\rm nhp}=1$ that the $c\ge10$ argument of MOBTERM_LK2 §3 / MOBTERM_TAU6 §4 relies on. So the $L=11$ host does not reproduce $c\ge10$ by that argument. In fact it gives no lower bound on $c$ at all until $\nu_{\rm nhp}(H)$ is bounded above (§3). The $c\ge10$ from the $L=13$ host (MOBTERM_TAU6 §4) does not use $H$ and still stands.

## 1. The two disjoint witnesses [exact computation]

`mobterm_lk7.py` rebuilds $H$ from `embed_mobius` and the $S$ file, and checks the file's SHA-256 (`8c569961…dd0bd`). It asserts that $S\cap E(G[X])=\emptyset$. $H$ has 2,770 edges, 30 triangles and maximum degree 8. The 205 vertices that $S$ touches lie in the middle of the grid: the H-sites among them span rows 2–7 and columns 3–7. Most $S$ edges join a column path to the next one in the same column (difference $9D$), or join two vertices two steps apart on one column path (difference $2D$, which makes the triangles).

**A. A clean odd-face $K_4$ on the boundary.** Take MOBTERM_TAU6 Lemma F(ii) with rows 0 and 10 and columns 0 and 10 (`mobterm_tau6.family_boundary(11, 0, 10)`, imported). Its 40 H-sites lie on the border of the grid, and its routed vertex set $W_F$ has 544 vertices. The script asserts three things:

- No $S$ edge has both ends in $W_F$, so $H[W_F]=G[X][W_F]$.
- `ep3.k4_structure` on $H[W_F]$ succeeds, so $H[W_F]$ is exactly a $K_4$ subdivision.
- `ep3.certify` gives a point $x$ in the clique/odd-hole polytope with $w\cdot x=1084>\alpha_w=1083$. The faces are odd by Lemma F(ii) and `certify` asserts it.

So $H[W_F]$ is not h-perfect. $W_F$ is disjoint from all 205 vertices of $S$.

**B. A 14-vertex atom made by $S$.** The script takes small balls (radius 2 or 3, at most 40 vertices) of $H$ around $S$ vertices that do not meet $W_F$. For each ball it solves the LP $\max\sum x$ over the polytope given by $x\ge0$, every maximal clique and every induced odd hole of the ball (enumerated by `census.max_cliques` and `census.holes`). It compares the result with $\alpha$ from `census.alpha_w`. When the LP exceeds $\alpha$, the script deletes vertices for as long as a $w=1$ certificate survives, until no single deletion keeps one. It then turns the LP optimum into a rational point and rechecks it exactly with `census.check_point`, which tests every clique inequality and every induced odd-hole inequality and computes $\alpha$ by brute force.

The result is an induced subgraph $A$ with 14 vertices and 20 edges, 12 of them from $S$. It has
$$x\in\{1/3,2/3\}^{A},\qquad \sum_{v\in A}x_v=\tfrac{19}{3}>6=\alpha(H[A]).$$
So $H[A]$ is not h-perfect. Its vertices and $x$ are listed in the log. Its degrees are $2^8,3,4^4,5$, so it is not a $K_4$ subdivision; it is held together by the $S$ chords. $A\cap W_F=\emptyset$ (asserted).

**Conclusion [paper proof].** h-perfection passes to induced subgraphs. So any $T$ with $H-T$ h-perfect meets both $W_F$ and $A$, and $\nu_{\rm nhp}(H)\ge2$. The same holds in the full $L=11$ terminal graph $\Gamma_{11}$. By MOBTERM_LK6 §1, $\Gamma_{11}$ is $H$ plus 5,161 disjoint pad edges avoiding $X$ plus an isolated dummy, so $H$ is a union of components of $\Gamma_{11}$ and both witnesses are induced there too. Hence $\nu_{\rm nhp}(\Gamma_{11})\ge2$.

**Why EP2 §2 fails here [paper proof].** EP2 §2 says that any two odd cycles of the core meet, and every non-h-perfect induced subgraph of $G[X]$ contains an odd cycle. In $H$ the $S$ chords create odd cycles inside the middle of the grid, for example the 30 triangles. Those cycles avoid the closure paths, so they can be disjoint from the border cycles of $W_F$.

## 2. τ_nhp(H) [exact computation + paper proof]

- **Upper bound.** $\tau_{\rm nhp}(H)\le 10+|C|$ for any vertex cover $C$ of $S$. Let $T$ be MOBTERM_TAU2 §1's 10 closure-interior vertices, so that $G[X]-T$ is h-perfect. Then $H-T-C=G[X]-T-C$ is an induced subgraph of $G[X]-T$, hence h-perfect. The script finds a cover with $|C|=87$ (a MILP, then checked to be a cover). So $\tau_{\rm nhp}(H)\le97$.
- **Lower bound.** $\tau_{\rm nhp}(H)\ge\nu_{\rm nhp}(H)\ge2$. The lower bound $\tau_{\rm nhp}(G[X])\ge10$ of MOBTERM_TAU5 does not carry over as it stands. Its witnesses are induced subgraphs of $G[X]$. A witness that contains both ends of an $S$ edge is a different induced graph in $H$, and its certificate no longer applies.

## 3. What is lost, and what remains [open]

- **For $c$.** A lower bound $c\ge\tau_{\rm nhp}/\nu_{\rm nhp}$ from $\Gamma_{11}$ needs an upper bound on $\nu_{\rm nhp}(H)$, and none is known now. EP2's argument for $\nu=1$ is gone, as §1 shows. So, as of this note, the $L=11$ host gives no bound on $c$. The bound $c\ge10$ from the $L=13$ host (MOBTERM_LK2 + MOBTERM_TAU6 §4) is unaffected. **[paper proof]**
- **Smallest open checks.** (i) An upper bound on $\nu_{\rm nhp}(H)$. The greedy packing here, one ball per untouched $S$ vertex, finds only one atom beside $W_F$, but it is not a maximum packing. (ii) A lower bound on $\tau_{\rm nhp}(H)$ from witnesses that stay induced in $H$, for example the TAU5 cutting-plane search restricted to witnesses with no $S$ chord inside, together with S-based atoms like $A$. Only $\tau/\nu$ matters for $c$, and both values are open: $2\le\nu_{\rm nhp}(H)\le\tau_{\rm nhp}(H)\le97$. **[open]**
- The fractional version ($\tau^*_{\rm nhp}$, $c^*$) is not studied here. **[open]**
- Follow-up: [MOBTERM_LK13](MOBTERM_LK13.md) (P9ax) proves $292/81\le\tau^*_{\rm nhp}(H)\le22$.
- Follow-up: [MOBTERM_LK9](MOBTERM_LK9.md) (P9at) proves $\nu_{\rm nhp}(H)\le73$ and $\tau_{\rm nhp}(H)\ge6$.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk7.py > /tmp/mobterm_lk7.log
cmp /tmp/mobterm_lk7.log mobterm_lk7.log
```

The run takes about 1.6 min (96–100 s measured, three runs) at 95 MB peak RSS (`/usr/bin/time`). It is deterministic: two runs gave byte-identical logs. The time goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
