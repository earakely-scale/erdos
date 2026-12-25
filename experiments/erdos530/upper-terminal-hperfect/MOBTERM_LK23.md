# MOBTERM_LK23: τ_nhp(F) ≥ 9 for the L = 10 final graph

Erdős #530, BOUND P9bh (t-1a3abd95cf). This note answers the second item of [MOBTERM_LK20 §4](MOBTERM_LK20.md) [open], which asks for a certificate of the solver-reported integral hitting number 9 of LK20's 42 atoms. $F$ is the $L=10$ final graph on $U\cap X$ (2,403 sites, 3,077 edges). [Script](mobterm_lk23.py) · [Log](mobterm_lk23.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a).** Every vertex set meeting all 42 atoms has at least 9 vertices, and one of size 9 exists. So
$$9\ \le\ \tau_{\rm nhp}(F)\ \le\ 90 .$$
**[exact computation + paper proof]** This improves LK20's $\tau\ge8$. Outcome (c) was not attempted; see §3.

## 1. Reduction [paper proof]

`mobterm_lk23.py` imports `ATOMS` from `mobterm_lk20` unchanged. For each atom $A$, LK20 certifies with `mobterm_lk7.certify_exact` that $F[A]$ is not h-perfect. h-perfection passes to induced subgraphs, so any $T$ with $F-T$ h-perfect meets every atom (LK20 §2). Hence $\tau_{\rm nhp}(F)\ge h$, where $h$ is the least size of a set meeting all 42 atoms. LK20's fractional packing has value $221/30<8$, so LP duality on these atoms gives only $\tau\ge8$. An integral argument is needed.

## 2. Branch-and-bound [exact computation + paper proof]

The routine `BB.run(alive, forb, k)` decides whether some $S$ with $S\cap{\rm forb}=\emptyset$ and $|S|\le k$ meets every atom in `alive`. It works on integer bit masks over the 126 vertices in the atoms' union and calls no LP or MILP solver. Each rule is sound:

- **Empty atom.** If some alive atom lies inside `forb`, no such $S$ exists.
- **Packing bound.** Take alive atoms that are pairwise disjoint after `forb` is removed, chosen greedily from the smallest up. If there are more than $k$ of them, no such $S$ exists: $S$ needs a separate vertex for each.
- **Branching.** Pick an alive atom $A$ with the fewest non-forbidden vertices $v_1<\dots<v_r$. Any valid $S$ contains a first one, $v_i$. So the cases "$v_i\in S$, with $v_1,\dots,v_{i-1}$ forbidden", for $i=1,\dots,r$, cover every possibility. In case $i$ we recurse with $k-1$, removing the atoms that $v_i$ meets.

By induction on $k$ and on the number of non-forbidden vertices, `run` returns `None` only if no such $S$ exists. The script asserts that `run(all 42, ∅, k)` is `None` for $k=1,\dots,8$; the case $k=8$ alone already implies the rest. That search visits 184,351 nodes, and 165,002 of them are closed by the packing bound. So $h\ge9$. `run(all 42, ∅, 9)` returns
$$S=\{12314, 13642, 13660, 14233, 14624, 15543, 16307, 17489, 20127\},$$
and the script checks that $S$ meets all 42 atoms. So $h=9$ exactly.

As a check outside the check path, SciPy's `milp` also gives 9 for this hitting-set ILP. This agrees with the HiGHS value in LK20 §2.

## 3. What remains [open]

*Answered in part by [MOBTERM_LK27](MOBTERM_LK27.md) (P9bm): new certified atoms avoiding $S$ raise the bound to $\tau_{\rm nhp}(F)\ge12$.*

- **$9\le\tau_{\rm nhp}(F)\le90$.** The 42 atoms cannot give more than 9, because $S$ meets them all. Getting $\tau\ge10$ needs new certified atoms that avoid every size-9 hitting set, $S$ in particular, for example atoms in $F-S$ that the LK16 W2 ball search missed. `certify_exact` would then certify them, and this script would rerun with them. **[open]** (outcome (c), not attempted)
- Out of scope, as the task says: the upper bound 90 and the OCT (LK20 §4 item 1), the value of $c$ (LK16 §4 item 2), the $L=11$ host (P9aw–P9bf), and P9bg (MOBTERM_LK22).

No Lean changes; `scripts/check.sh` is unaffected. `mobterm_lk20` and its imports are unchanged.

## Reproduce

From this folder:

```sh
python3 -IB mobterm_lk23.py | cmp - mobterm_lk23.log
```

Measured with `/usr/bin/time -v`: 2.3 s wall time, 62 MB peak RSS (61,632 KiB). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`. Importing `mobterm_lk20` needs NumPy and SciPy for its helper modules, but nothing from them runs in this check.
