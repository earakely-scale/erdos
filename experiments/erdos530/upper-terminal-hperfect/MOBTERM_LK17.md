# MOBTERM_LK17 — ν_nhp ≥ 2 for both 138-edge L=11 covers S138 and S138P (Erdős #530, BOUND P9bb, t-9afaeb25c4)

Erdős #530, BOUND P9bb. This note answers [MOBTERM_LK10 §3](MOBTERM_LK10.md) [open]: what is $\nu_{\rm nhp}(H')$ for the two 138-edge covers? Notation is that of MOBTERM_LK7 and LK10. $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $|X|=2473$, $G[X]$ is the four-relation graph (2,583 edges). $S'$ is [mobterm_lk10_S138.txt](mobterm_lk10_S138.txt) (all pairs) or [mobterm_lk10_S138P.txt](mobterm_lk10_S138P.txt) (inside $P_X$). Both files are SHA-256 checked. $H'=G[X]\cup S'$. [Script](mobterm_lk17.py) · [Log](mobterm_lk17.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: route (a), for both covers.** $\nu_{\rm nhp}(H')\ge2$ **[exact computation + paper proof]**. The two disjoint witnesses are the same vertex sets for S138 and S138P. Upper bounds from MOBTERM_LK9's lemma give
$$2\le\nu_{\rm nhp}(H')\le44,\qquad 2\le\tau_{\rm nhp}(H')\le88\qquad\text{for both }S'.$$
The exact value of $\nu_{\rm nhp}(H')$ is **[open]**. These upper bounds are weaker than LK6's host's current $\nu\le\tau\le22$ ([MOBTERM_LK11](MOBTERM_LK11.md)), whose method was not re-run on $H'$ (§3).

## 1. Two disjoint witnesses [exact computation]

For each cover the script rebuilds $H'$ and asserts that $S'\cap E(G[X])=\emptyset$. $H'$ has 2,721 edges and maximum degree 8. $S'$ touches 161 vertices.

- **$W_F$.** This is MOBTERM_LK7's clean witness: Lemma F(ii) with rows 0, 10 and columns 0, 10 (`mobterm_lk7.clean_witness`, imported). It has 544 vertices and 40 H-sites. The script asserts that no $S'$ vertex lies in $W_F$, so $H'[W_F]=G[X][W_F]$. `ep3.k4_structure` shows it is exactly a $K_4$ subdivision, and `ep3.certify` gives $w\cdot x=1084>\alpha_w=1083$, with odd faces asserted.
- **An $S'$-atom $A$.** MOBTERM_LK7's greedy search takes the first ball of radius 2 or 3 around an $S'$ vertex that has at most 40 vertices, avoids $W_F$ and carries a $w=1$ certificate. The search then shrinks it with `mobterm_lk7.shrink`. The result is
  $A=\{17471, 17662, 17853, 18044, 18235, 18617, 18999, 19190, 19572, 19763\}$, with 10 vertices and 14 edges, 8 of them from $S'$. Its degrees are $2^4,3^4,4^2$. `census.check_point` checks every clique and every induced odd-hole inequality and computes $\alpha$ by brute force. It gives a rational $x\in\{1/3,2/3\}^A$ with $\sum x=13/3>4=\alpha(H'[A])$.
- The script asserts $A\cap W_F=\emptyset$, and both sets are taken as induced subgraphs of $H'$.

**Conclusion [paper proof].** h-perfection passes to induced subgraphs. So every $T$ with $H'-T$ h-perfect meets both $W_F$ and $A$, and therefore $\nu_{\rm nhp}(H')\ge2$. As in MOBTERM_LK7 §1, this carries over to any terminal graph in which $H'$ is a union of components.

## 2. Local atom census [exact computation]

This repeats MOBTERM_LK9 §2's search on $H'$: a ball of radius 2 or 3 (at most 40 vertices) around each of the 161 $S'$ vertices, shrunk, and each distinct atom certified by `census.check_point`.

| cover | distinct atoms | sizes | pairwise intersect | common vertex | meeting $W_F$ |
|---|---:|---|---|---|---:|
| `S138` | 2 | 10, 14 | yes | 19572 | 0 |
| `S138P` | 6 | 10, 10, 12, 14, 17, 18 | yes | none | 0 |

So this search does not give a third disjoint witness. As with LK6's host (5 atoms, pairwise intersecting), this hints that $\nu_{\rm nhp}(H')$ is small, perhaps 2. It is not a proof. **[open]**

## 3. Upper bounds [paper proof + exact computation]

- **ν.** By MOBTERM_LK9 §1's lemma (it uses EP2 §2, which holds because $H'\supseteq G[X]$), $\nu_{\rm nhp}(H')\le1+\min(|T'|,\mu(S'))$. Here $T'$ is any set such that every block of $H'-T'$ that contains an $S'$ edge is bipartite. In both hosts, exactly one non-bipartite block contains an $S'$ edge. `mobterm_lk9.odd_s_transversal` (greedy, then pruned) gives $|T'|=43$, and the property is rechecked. The matching number is $\mu(S')=78$. So $\nu_{\rm nhp}(H')\le44$. $T'$ is listed in the log, and it is the same set for both covers.
- **τ.** $\tau_{\rm nhp}(H')\le10+|C|$ for a vertex cover $C$ of $S'$ (MOBTERM_LK7 §2: $G[X]-T$ is h-perfect for TAU2's 10-vertex $T$). A MILP cover, checked, has $|C|=78$, so $\tau_{\rm nhp}(H')\le88$.
- No lower bound on $\tau_{\rm nhp}(H')$ beyond $\nu\ge2$ is computed here. MOBTERM_LK9's $\tau\ge6$ family for LK6's host was not re-run on $H'$. MOBTERM_LK11's method (a small odd cycle transversal $T$ of the whole host, giving $\nu\le\tau\le|T|$; 22 for LK6's host) was also not re-run on $H'$, so the upper bounds 44/88 here are likely far from sharp. **[open]**

## 4. What this means for c, compared with LK6's host [paper proof]

- **S138:** $\nu_{\rm nhp}\ge2$, as for LK6's $S$. Using 49 fewer edges does not restore EP2's $\nu=1$, so the $c\ge\tau/\nu$ argument gives no useful bound from this host. The best bound here is $c\ge2/44$.
- **S138P:** the same conclusion. Staying inside $P_X$ does not help either: it has the same two witnesses and the same bounds $2\le\nu\le44$.
- **Against LK6's host** ($2\le\nu\le\tau\le22$ and $\tau\ge6$, by [MOBTERM_LK11](MOBTERM_LK11.md) and MOBTERM_LK9): the bounds proved here for the 138-edge covers ($\nu\le44$, $\tau\le88$) are *weaker* than LK6's host's current bounds, because LK11's odd-cycle-transversal route was not re-run on $H'$. Both hosts have $\nu\ge2$, so no $L=11$ host gives $c\ge10$. The $c\ge10$ from the $L=13$ host (MOBTERM_TAU6 §4) is unaffected.

## 5. Open [open]

- An upper bound on $\nu_{\rm nhp}(H')$ much below 44, for example an odd cycle transversal of $H'$ found by MOBTERM_LK11's MILP (which gives $\nu\le\tau\le|T|$), a smaller $T'$ found by a MILP over odd-$S'$-cycle hitting, or a structural argument.
- A $\tau_{\rm nhp}(H')$ lower bound from certified witnesses that stay induced in $H'$, as in MOBTERM_LK9 §2 / P9aw.
- *Update (P9bf, [MOBTERM_LK21](MOBTERM_LK21.md)):* odd cycle transversals of size 21 give $\nu\le\tau\le21$ for both covers, and the LK12 family re-run on $H'$ gives $\tau\ge7$ for both covers.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_lk7`, `mobterm_lk9`, `mobterm_tau6`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk17.py > /tmp/mobterm_lk17.log
cmp /tmp/mobterm_lk17.log mobterm_lk17.log
```

The log is stdout only, and the timing goes to stderr. The run takes about 2.6 min (153 s measured) at 95 MB peak RSS (`/usr/bin/time -v`). It is deterministic: two runs gave byte-identical logs. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
