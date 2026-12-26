# MOBTERM_LK27: τ_nhp(F) ≥ 12 for the L = 10 final graph

Erdős #530, BOUND P9bm (t-3d1f8b4212). This note answers [MOBTERM_LK23 §3](MOBTERM_LK23.md) [open], which asks for new certified atoms that avoid LK23's size-9 hitting set $S$. $F$ is the $L=10$ final graph on $U\cap X$ (2,403 sites, 3,077 edges), rebuilt as in LK20. [Script](mobterm_lk27.py) · [Log](mobterm_lk27.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a).** Adding 56 new certified non-h-perfect atoms to LK20's 42 gives a family whose hitting number is exactly 12. So
$$12\ \le\ \tau_{\rm nhp}(F)\ \le\ 90 .$$
**[exact computation + paper proof]** This improves LK23's $\tau\ge9$.

## 1. New atoms [exact computation]

`NEW_ATOMS` in the script holds 56 vertex sets $A\subseteq U$, of sizes 6 to 19. None of them is an LK20 atom. For each one the script calls `mobterm_lk7.certify_exact(A, nb)` on $F$ and asserts that it returns a certificate with $w\cdot x>\alpha$. This is the same certificate LK20 uses: a rational $x$ that `census.check_point` checks exactly against every clique and every induced odd hole of $F[A]$, with brute-force $\alpha$ and $w=1$. So $x$ lies in the clique/odd-hole polytope but not in STAB, and $F[A]$ is not h-perfect. The (size, $w\cdot x$, $\alpha$) histogram is printed in the log. 22 of the 56 atoms avoid $S$ entirely.

`certify_exact` uses `linprog` only to propose $x$. The certificate is the exact rational check, as in LK20. No solver is used for the bound itself (§2).

**How the atoms were found** (search code, not part of the check path or this commit). This is a cutting-plane loop.
1. Compute a minimum hitting set $S'$ of the current family with SciPy `milp`.
2. In $F-S'$, take balls of radius 2–6 of at most 30 vertices around every vertex (`mobterm_lk7.ball`).
3. Keep each ball with a certificate, shrink it with `mobterm_lk7.shrink`, and add it to the family.

The ILP hitting number went from 9 (LK23's $S$) to 10 after round 1, to 11 after round 4 and to 12 after round 6. Rounds 8–12 grew the family from 98 to 140 atoms, but the hitting number stayed at 12. The whole search took about 15 minutes on 4 cores. The checked family is the 98-atom one from round 6.

## 2. Hitting number [exact computation + paper proof]

[paper proof, LK20 §2] h-perfection passes to induced subgraphs. So any $T$ with $F-T$ h-perfect meets every atom, and $\tau_{\rm nhp}(F)\ge h$, where $h$ is the least size of a set meeting all 98 atoms.

[exact computation] The script imports `mobterm_lk23.BB` unchanged. Its soundness argument (empty atom, greedy packing bound, complete first-vertex branching) is in [LK23 §2](MOBTERM_LK23.md) and is used as is. It uses integer bit masks over the 129-vertex union and calls no solver. The script asserts that `BB.run(all 98, ∅, 11)` is `None`: no hitting set of size ≤ 11 exists. That run visits 11,057,138 nodes, and 1,426,425 of them are closed by the packing bound. `BB.run(all 98, ∅, 12)` returns
$$S_{12}=\{12887, 14024, 14042, 14051, 14215, 14233, 14779, 15961, 16498, 16916, 18026, 18217\},$$
and the script checks that it meets all 98 atoms. So $h=12$ exactly, and $\tau_{\rm nhp}(F)\ge12$.

## 3. What remains [open]

- **$12\le\tau_{\rm nhp}(F)\le90$.** The 98 atoms cannot give more than 12. Five more search rounds of the same type (balls of at most 30 vertices, radius ≤ 6, around every vertex of $F-S'$) found 42 more atoms, but the ILP hitting number stayed at 12. Going further probably needs larger or non-local atoms, for example long odd-K4 subdivisions through the grid part of $F$, which the ≤ 30-vertex balls cannot contain. Balls of at most 45 vertices made `census.holes` too slow for a full sweep. **[open]**
- The gap to the upper bound (90 in LK23; now ≤ 67 via MOBTERM_LK24 (≤ 72) and MOBTERM_LK30 (≤ 67), both in the tree) is mostly on the upper-bound side. Out of scope here: the upper bound, the value of $c$ (LK16 §4 item 2), and the $L=11$ host.
- **Update:** [MOBTERM_LK37](MOBTERM_LK37.md) adds long odd-$K_4$ subdivisions found by SAT and proves $\tau_{\rm nhp}(F)\ge19$.

No Lean changes; `scripts/check.sh` is unaffected. `mobterm_lk20`, `mobterm_lk23` and their imports are unchanged.

## Reproduce

From this folder:

```sh
python3 -IB mobterm_lk27.py | cmp - mobterm_lk27.log
```

Measured with `/usr/bin/time -v`: 1:51 wall time (about 60 s rebuilding $F$ and about 65 s for the $k=11$ refutation), 1.3 GB peak RSS (1,296,492 KiB). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
