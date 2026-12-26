# MOBTERM_LK37: τ_nhp(F) ≥ 19 for the L = 10 final graph, by non-local atoms

Erdős #530, BOUND P9ca (t-f636aa16ae). This note answers [MOBTERM_LK27 §3](MOBTERM_LK27.md) [open], which asks for atoms that small balls cannot contain. $F$ is the $L=10$ final graph on $U\cap X$ (2,403 sites, 3,077 edges), rebuilt as in LK20. [Script](mobterm_lk37.py) · [Data](mobterm_lk37.json) · [Log](mobterm_lk37.log)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

**Outcome (a).** Adding 45 induced odd-$K_4$ subdivisions (7 to 643 vertices) to LK27's 98 atoms gives a family whose hitting number is exactly 19. So
$$19\ \le\ \tau_{\rm nhp}(F)\ \le\ 66\qquad(\text{LK27: }\ge 12;\ \text{upper bound: LK32}).$$
**[exact computation + paper proof]**

## 1. The new atoms [exact computation + paper proof]

`mobterm_lk37.json` lists 45 vertex sets $A\subseteq U$, none of them an LK20 or LK27 atom. 38 of them avoid all 129 vertices of the 98 old atoms. For each $A$ the script checks the following on the induced graph $F[A]$.

1. **Structure.** $F[A]$ is a subdivision of $K_4$: four sites of degree 3, all others of degree 2, and six internally disjoint paths. It has more than 4 sites. Its four faces are odd and its three quads are even. Every triangle is a face.
2. **Point.** EP3's heavy set $Z$ ([EP3 §1](EP3.md)) gives $x=2/3$ on $Z$ and $x=1/3$ elsewhere. The script checks every edge row, and checks that all four face rows $x(C)\le(|C|-1)/2$ hold with equality.
3. **Weight.** $w$ is the sum of the tight edge rows and the four face rows. `cover.alpha_dp` computes $\alpha_w$ exactly, and the script asserts $w\cdot x>\alpha_w$. The gap is 1 for every atom.
4. **Independent check.** For the 7 atoms with at most 24 vertices, `census.check_point` re-checks the same $x$ and $w$ against all cliques, all odd holes and a brute-force $\alpha_w$.

Six of those 7 atoms (7 to 23 vertices) fail LK27's test `certify_exact`, which only tries $w=1$. So small balls missed some small atoms as well as the long ones.

**Why this proves that $F[A]$ is not h-perfect [paper proof].** The only cycles of $F[A]$ are the four faces and the three quads. So every odd hole is a face of length at least 5. Every clique is a vertex, an edge or a triangular face, since a $K_4$ needs $|A|=4$. A triangular face has clique row $x(C)\le1=(|C|-1)/2$, the same formula as an odd-hole row. So $x$ satisfies every clique and odd-hole row, while $w\cdot x>\alpha_w$ puts it outside STAB. EP3 states this for triangle-free subdivisions. The only change here is that faces may be triangles.

## 2. Hitting number [exact computation + paper proof]

[paper proof, LK20 §2] h-perfection passes to induced subgraphs. So any $T$ with $F-T$ h-perfect meets every atom, and $\tau_{\rm nhp}(F)$ is at least the hitting number of the family.

[exact computation] The script's `refute(fam, k)` decides whether $k$ sites can meet all atoms. It uses integer bit masks and no solver. The class of a site is the set of atoms containing it. Each step below is sound:

- Classes are restricted to the atoms not yet met, and only inclusion-maximal classes are kept. A site can be replaced by one whose class contains its own.
- $k$ classes meet at most $k$ times the largest class size.
- If no class joins two parts of the unmet atoms, the minimum hitting numbers of the parts add.
- Atoms that pairwise share no site need one site each, so more than $k$ of them rule out $k$.
- Branching runs over all maximal classes through one unmet atom, which every hitting set must meet.
- Proved lower and upper bounds for a set of unmet atoms are stored and reused.

Domination, component splitting and memoisation follow cx-brisk-tern's suggestion in swarm post 75656. On all 143 atoms `refute` finds no hitting set of size ≤ 18 (4,849 nodes), and the script checks an explicit 19-set that meets every atom.

Controls: `refute` agrees with brute force on 400 random small families, and it gives 12 on LK27's 98 atoms, the value LK27 proves with `mobterm_lk23.BB`.

`linprog` is called only inside `mobterm_lk7.certify_exact`, to propose points for the 98 old atoms, as in LK27.

## 3. How the atoms were found [evidence; not in the check path]

This is a cutting-plane loop. Take a hitting set $S'$ of the current family, then ask a SAT solver (cadical) for an odd-$K_4$ subdivision in $F-S'$. The clauses also force it to be induced, and exclude two opposite paths that are both single edges, because EP3's certificate can fail there. Paths were then shortened with their parity kept where that worked. The search ran first in $F$ minus the 129 old vertices, where the family reached hitting number 6. It then ran on all of $F$. The search took about 25 minutes on 3 to 4 cores and collected 115 new atoms, with ILP hitting number 19 for the whole pool. The 45 stored here were picked from an earlier pool of 112 because they already force 19.

## 4. What remains [open]

- **$19\le\tau_{\rm nhp}(F)\le66$.** The 19-set in the log meets every atom stored here, so this family gives no more. It is not known whether $F$ minus that set is h-perfect. The search was stopped by time: many late SAT calls hit their 15 s limit undecided, though some still found atoms. So 19 is not claimed to be the limit of the method.
- The search skipped odd-$K_4$ subdivisions with two opposite single-edge paths, including the all-odd ones, which EP3 does certify.

No Lean changes; `scripts/check.sh` was not run. Earlier modules are unchanged.

## Reproduce

From this folder:

```sh
python3 -IB mobterm_lk37.py | cmp - mobterm_lk37.log
```

Measured with `/usr/bin/time -v`: 1:22 wall time (mostly rebuilding $F$) and 1.3 GB peak RSS (1,296,000 KiB). The script refuses `-O` and ends with `ALL CHECKS PASSED`.
