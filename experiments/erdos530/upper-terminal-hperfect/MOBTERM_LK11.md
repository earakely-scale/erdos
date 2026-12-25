# MOBTERM_LK11 — ν_nhp(H) ≤ τ_nhp(H) ≤ 22 for the L=11 host H = G[X] + S (Erdős #530, BOUND P9av, t-b2210eb4bd)

Erdős #530, BOUND P9av. This note follows up the ν item of [MOBTERM_LK9 §4](MOBTERM_LK9.md) [open]. Notation is that of MOBTERM_LK6/LK7/LK9: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $S$ is the 187 rule-4 No edges in [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt), and $H=G[X]\cup S$. [Script](mobterm_lk11.py) · [Log](mobterm_lk11.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (a):**
$$2\le\nu_{\rm nhp}(H)\le 22,\qquad 6\le\tau_{\rm nhp}(H)\le 22 .$$
Before this note the bounds were $2\le\nu\le73$ (LK9 §1) and $6\le\tau\le97$ (LK9 §3, LK7 §2). The lower bounds are LK9's, unchanged. For $c$ this host now gives $\tau/\nu\le 22/2=11$ as the largest possible ratio, while the proved ratio is only $\tau/\nu\ge6/22$. So the $L=11$ host still gives no useful bound on $c$. The $c\ge10$ from the $L=13$ host (MOBTERM_TAU6 §4) is unaffected.

## 1. Why LK9's T′ was large [exact computation]

$H$ is a single 2-connected block: one block, with all 2473 vertices, all $2583+187=2770$ edges and all 187 $S$ edges. Neither $G[X]$ nor $H$ is bipartite. So "every block of $H-T'$ that contains an $S$ edge is bipartite" asks $T'$ to cut the whole graph apart, and the greedy got $|T'|=72$. The script checks the block structure with LK9's `blocks`.

## 2. ν ≤ τ ≤ |T| for an odd cycle transversal T [paper proof]

**Lemma.** If $T\subseteq V(H)$ and $H-T$ is bipartite, then $\nu_{\rm nhp}(H)\le\tau_{\rm nhp}(H)\le|T|$.

*Proof.* $H-T$ is bipartite, hence perfect, hence h-perfect, so $T$ is one of the sets in the definition of $\tau_{\rm nhp}$. Then $\nu\le\tau$ holds because every hitting set meets each witness of a disjoint packing in a different vertex. ∎

This bound uses no type split. LK9's split $\nu\le1+|T'|$ is the stronger lemma when $T'$ is small, but here (§1, §4) it cannot do better than $\nu\le17$.

## 3. A 22-vertex odd cycle transversal of H [exact computation]

The script hard-codes $T_H$, 22 vertices, rebuilds $H$ with `mobterm_lk7.build()`, and checks by BFS that $H-T_H$ is 2-colourable. It also checks an 11-vertex $T_G$ with $G[X]-T_G$ bipartite, the cut across the Möbius band. $T_H$ and $T_G$ are disjoint. $T_H$ touches 17 of the 205 $S$ vertices. Both sets are listed in the log.

**How the sets were found** (search code not part of this check; only the hard-coded sets are certified). The search contracted every maximal path of degree-2 vertices of $H$ into one edge carrying its length parity: 304 branch vertices and 601 paths. Deleting any inner vertex of a path cuts it. It then solved the odd cycle transversal MILP (vertex and path-cut variables plus a colour variable per branch vertex) with HiGHS. Runs with time limits of 300 s and 1200 s both returned the same 22-set. The gap HiGHS reported at the limit was 0.32 and then 0.23, which puts its dual bound at about 17 (solver-reported, not certified). **Optimality of 22 is not claimed.** $T_H$ is inclusion-minimal: for each of its vertices $v$, $H-(T_H\setminus\{v\})$ is not bipartite (checked by the search code).

## 4. What remains [open]

- **Smaller OCT.** The solver-reported dual bound (about 17) leaves $\min|T|$ somewhere in $17..22$. *Update (P9ay, [MOBTERM_LK14](MOBTERM_LK14.md)):* certified fractional odd cycle packings give $\min|T|\ge20$ and $\min|T'|\ge20$, so both transversal routes stop at $\nu\le20$ (resp. 21). This route cannot go below that, because the bound $\nu\le|T|$ ignores that two type-1 witnesses always meet. **[open]**
- **Type split.** A lazy hitting-set MILP for LK9's $T'$, over odd cycles through $S$ edges built from thetas, showed (solver-reported) that its minimum is at least 16 after 255 rounds and about 36k cycles. So LK9's lemma gives at best $\nu\le17$ here. **[open]**
- **ν small.** The 5 atoms of LK9 pairwise intersect, so $\nu=2$ remains plausible. Proving $\nu\le$ a single-digit number needs a structural lemma about type-2 witnesses, not a transversal. Both transversal-based bounds are $\ge17$ here. **[open]**

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`, `mobterm_lk9`) are unchanged.

## Reproduce

```sh
python3 -IB mobterm_lk11.py | cmp - mobterm_lk11.log
```
The run takes about 73 s (73 s measured, almost all of it `mobterm_lk7.build()`) at 95 MB peak RSS (`/usr/bin/time -v`). The time goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
