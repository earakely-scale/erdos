# MOBTERM_LK9 — bounds on ν_nhp and τ_nhp of the L=11 host H = G[X] + S (Erdős #530, BOUND P9at, t-96499a31f4)

Erdős #530, BOUND P9at. This note follows up [MOBTERM_LK7 §3](MOBTERM_LK7.md) [open] items (i) and (ii). Notation is that of MOBTERM_LK6/LK7: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $S$ is the 187 rule-4 No edges in [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt), and $H=G[X]\cup S$. [Script](mobterm_lk9.py) · [Log](mobterm_lk9.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (c), a reduction:**
$$2\le\nu_{\rm nhp}(H)\le 73,\qquad 6\le\tau_{\rm nhp}(H)\le 97 .$$
Before this note the bounds were $2\le\nu\le\tau\le97$ with no upper bound on $\nu$. The resulting bound on $c$ from this host is only $c\ge\tau/\nu\ge6/73$, which is useless. So the $L=11$ host still gives no useful bound on $c$. The $c\ge10$ from the $L=13$ host (MOBTERM_TAU6 §4) is unaffected.

## 1. Upper bound ν_nhp(H) ≤ 73 [paper proof + exact computation]

**Lemma [paper proof].** Call a non-h-perfect induced subgraph $H[W]$ *type 1* if it has an odd cycle that uses only $G[X]$ edges, and *type 2* otherwise. Let $T'\subseteq X$ be any set such that every block (2-connected component) of $H-T'$ that contains an $S$ edge is bipartite. Then $\nu_{\rm nhp}(H)\le 1+|T'|$, and also $\nu_{\rm nhp}(H)\le1+\mu(S)$, where $\mu(S)$ is the matching number of $S$.

*Proof.* Bipartite graphs are perfect, hence h-perfect, so every witness $H[W]$ contains an odd cycle. For type 2, every odd cycle of $H[W]$ uses an $S$ edge. By EP2 §2 any two odd cycles of $G[X]$ meet, so two type-1 witnesses meet, and a disjoint packing has at most one of them. Suppose a type-2 witness $W$ avoids $T'$. Take an odd cycle of $H[W]$. It uses an $S$ edge and lies in $H-T'$. A cycle lies in a single block, so that block contains an $S$ edge and is not bipartite, which contradicts the choice of $T'$. So every type-2 witness meets $T'$, and pairwise disjoint type-2 witnesses number at most $|T'|$. Each type-2 witness also contains an $S$ edge with both ends inside, so disjoint type-2 witnesses give a matching of $S$. ∎

**Computation [exact computation].** In $H$, exactly one block is non-bipartite and contains an $S$ edge. A greedy choice followed by pruning to an inclusion-minimal set gives $|T'|=72$. The script recomputes all blocks (iterative Hopcroft–Tarjan) and checks bipartiteness to assert the property. $\mu(S)=86$, from a MILP whose matching is checked. So $\nu_{\rm nhp}(H)\le73$. $T'$ is listed in the log.

## 2. Lower bound on ν: still 2 [exact computation]

- **Witnesses with no $S$ edge inside.** The script routes all 330 MOBTERM_TAU6 Lemma F witnesses in $G[X]$: the 55 of type F(ii), on boundary rows $r_1<r_2$, and the 275 of type F(i), on mirror rows $r,10-r$ and columns $c_1<c_2$. 205 of them contain both ends of an $S$ edge and are dropped. The other 125 give 124 distinct vertex sets. Each one is exactly a $K_4$ subdivision (`ep3.k4_structure`) and is certified by `ep3.certify` ($w\cdot x>\alpha_w$). $W_F$ of LK7 is among them. These are all type 1, so they pairwise intersect.
- **S-atoms.** For each of the 205 $S$ vertices, the script takes the ball of radius 2 or 3 in $H$ (at most 40 vertices), keeps it if it has a $w=1$ certificate, and shrinks it with `mobterm_lk7.shrink`. Each atom is certified by `census.check_point` with a rational $x$, which checks every clique and every induced odd hole and computes $\alpha$ by brute force. This gives 5 distinct atoms with 10, 14, 14, 16 and 17 vertices. Each contains an $S$ edge, and **the 5 atoms pairwise intersect**.
- A MILP over all 129 certified witnesses finds a maximum pairwise disjoint subfamily of size **2**: $W_F$ plus the 14-vertex atom of LK7. Disjointness is asserted. So this family does not improve LK7's $\nu\ge2$.

## 3. Lower bound τ_nhp(H) ≥ 6 [exact computation]

Any $T$ with $H-T$ h-perfect meets every certified witness, because h-perfection passes to induced subgraphs. A MILP (HiGHS, optimal, mip_gap 0) gives a minimum hitting set of size 6 for the 129 certified witnesses. The 124 clean Lemma F witnesses alone need 5, which matches the 5 found in P9aq for the S-clean TAU5 witnesses. The returned 6-set is checked to hit all of them. So $\tau_{\rm nhp}(H)\ge6$; this rests on the MILP solver's optimality, and the hitting property of the returned set is asserted. The upper bound $\tau\le97$ is LK7 §2.

## 4. What remains [open]

- **ν.** The gap between 2 and 73 comes from the one non-bipartite $S$-block. The 5 local atoms pairwise intersect, which suggests that $\nu_{\rm nhp}(H)$ is small, perhaps 2. A proof needs either a much smaller $T'$ or a structural argument, for example that every type-2 witness meets a fixed small set of $S$-regions. **[open]**
  - Follow-up: [MOBTERM_LK11](MOBTERM_LK11.md) (P9av) lowers both upper bounds to $\nu_{\rm nhp}(H)\le\tau_{\rm nhp}(H)\le22$ with an odd cycle transversal of $H$ (here $H$ is a single block).
- **τ.** A larger certified family would raise the lower bound: TAU5-style odd-$K_4$ search in $H$ restricted to witnesses with no $S$ chord, plus atoms from balls larger than 40 vertices. Ball enumeration and shrinking took about 1 min here. **[open]** [MOBTERM_LK12](MOBTERM_LK12.md) (P9aw) did this with 27 S-atoms (radius ≤ 4, ≤ 36 vertices). The minimum is still 6, and a solver-free branch check now confirms it.
- For $c$, the $L=11$ host helps only if $\tau/\nu$ is large. With $\nu\ge2$ and $\tau\le97$, $\tau/\nu\le48.5$ is possible in principle, and $\tau/\nu\ge3$ already needs $\tau\ge3\nu$. **[open]**

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`) are unchanged.

## Reproduce

```sh
python3 -IB mobterm_lk9.py | cmp - mobterm_lk9.log
```
The run takes about 1.9 min (113 s measured) at 111 MB peak RSS (`/usr/bin/time -v`). The time goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
