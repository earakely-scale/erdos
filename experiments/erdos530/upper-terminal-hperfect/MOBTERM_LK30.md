# MOBTERM_LK30: τ_nhp(F) ≤ 67 for the L = 10 final graph

Erdős #530, BOUND P9bp (t-f59a6de6c9). This note answers [MOBTERM_LK24 §3](MOBTERM_LK24.md) line 34 [open], the 11 "small piece" sites. $F$ is LK20's final graph on $U\cap X$: 2,403 sites, 3,077 edges, $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. [Script](mobterm_lk30.py) · [Log](mobterm_lk30.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a), with (b) for the other six sites.**
$$9\ \le\ \tau_{\rm nhp}(F)\ \le\ 67\qquad(\text{LK24: }\le 72).$$
**[exact computation + paper proof]** The lower bound 9 is [MOBTERM_LK23](MOBTERM_LK23.md)'s and is not touched here.

## 1. A fifth piece class: h-perfect by exact check

For a piece $P$ with at most 16 vertices, the script enumerates the vertices of
$$\mathrm{HSTAB}(P)=\{x\ge 0:\ x(K)\le 1\ \text{for each maximal clique }K,\ \ x(C)\le\tfrac{|C|-1}{2}\ \text{for each odd }C\text{ with }P[C]\text{ Hamiltonian}\}$$
exactly. It uses the double-description method (Motzkin et al. 1953) on the homogenised cone, with integer rays and the combinatorial adjacency test. If every vertex is 0/1, the vertices are stable sets, so HSTAB(P) = STAB(P): $P$ is h-perfect. **[exact computation]** As a consistency check, the number of vertices is asserted to equal the number of stable sets of $P$. Controls: $C_5$ (11 vertices) and $K_4$ (5) pass. The odd wheel $W_5$ fails with its known vertex $(2/5,\dots,2/5;\ 1/5)$, and that vertex is then re-verified independently as below.

The certificate is LK24 §1's Lemma, with this class added to the list. The Lemma's proof uses only one fact about each piece: STAB(P) is cut out by $P$'s clique and odd-circuit rows, which are rows of $F-T$. That fact holds for this class by definition (HSTAB(P) = STAB(P)). **[paper proof]** Pieces and clique cutsets come from the unchanged `mobterm_lk24.split`, and the four old classes from `mobterm_lk24.certify`.

## 2. Result [exact computation]

$T$ is LK24's $T$ minus the five sites **20136, 14788, 20709, 20918, 21482**, so $|T|=67$ and $T\subset T_{\rm LK24}$ (asserted). Every block of $F-T$ is certified (log):
- 361 blocks and 22 edge cutsets;
- pieces: 364 cliques, 11 bipartite, 4 almost bipartite, and 4 "h-perfect by exact check";
- the exact-class pieces have (vertices, edges, HSTAB vertices = stable sets) = (6, 10, 12), (6, 12, 10), (12, 21, 155) and (15, 34, 354).

The five sites go back **jointly**. Three of their pieces (the 6-, 6- and 8-vertex ones in LK24's list) are even perfect, by Lovász's $\alpha\omega\ge n$ test in draft code (not in the check path). When the five are returned together, some pieces merge, which gives the 15-vertex piece.

**(b) The other six sites [exact computation].** For v ∈ {12505, 12687, 13078, 13642, 14024, 14606}, putting $v$ back into $F-T$ leaves one uncertified piece of 11–14 vertices; 12687 also leaves a piece of 1,842 vertices. Each small piece has an explicit fractional HSTAB vertex with values in {1/4, 1/3, 1/2, 2/3, 3/4}, printed in the log. That vertex is checked in `Fraction` arithmetic, independently of the enumeration: it is feasible for all rows, and its tight rows have rank $n$. Pieces are induced subgraphs of $F-(T-v)$, and h-perfection is hereditary, so $F-(T-v)$ is not h-perfect. None of the six can be dropped from this $T$, or from any $T'\subseteq T$ that still contains the piece's vertices.

## 3. What is left [open]

- LK24's other 55 sites create a large indecomposable piece (about 1,800 vertices). They need a large-piece certificate, for example no odd-$K_4$ subdivision (Gerards–Shepherd). That is unchanged by this note.
- Other $T$ (not inside LK24's $T$) are not searched. 67 is what this method gives from LK24's $T$, not an optimum.

No Lean changes. Imported modules (`mobterm_lk24`, `mobterm_lk16`, `mobterm_lk8`, `mobterm_lk9` and their helpers) are unchanged. No LP/MILP solver is used.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported F rebuild):

```sh
python3 -IB mobterm_lk30.py | cmp - mobterm_lk30.log
```

The run takes about 4.3 min (measured) at 1.3 GB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
