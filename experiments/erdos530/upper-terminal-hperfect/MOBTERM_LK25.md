# MOBTERM_LK25 — τ_nhp ≥ 7 for the L=11 host H = G[X] ∪ S (Erdős #530, BOUND P9bj, t-7f16a19e60)

Erdős #530, BOUND P9bj. This note answers the first item of [MOBTERM_LK12 §4](MOBTERM_LK12.md) [open]. **Outcome (a).** Notation is that of MOBTERM_LK6/LK7/LK12: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$), $G[X]$ has 2,583 edges, $S$ is the 187 rule-4 No edges of [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt) (SHA-256 checked by `mobterm_lk7.build`), and $H=G[X]\cup S$. [Script](mobterm_lk25.py) · [Log](mobterm_lk25.log)

## Result

| | before | now |
|---|---|---|
| $\tau_{\rm nhp}(H)$ | $6\le\tau\le22$ (LK12, LK11) | $7\le\tau\le22$ |

$\tau_{\rm nhp}(H)\ge7$ is **[exact computation + paper proof]**. The upper bound 22 is MOBTERM_LK11's and is not touched here. The exact value is **[open]**.

## 1. The family

Every member $U$ is a vertex set with $H[U]$ certified non-h-perfect. Any $T$ with $H-T$ h-perfect meets every member, because h-perfection passes to induced subgraphs **[paper proof]**. So $\tau_{\rm nhp}(H)$ is at least the minimum hitting number of the family.

- **A (LK12's family, 151 witnesses).** These are the 124 clean Lemma F witnesses (`mobterm_lk9.lemma_f_witnesses`, unchanged) and the 27 S-atoms. The S-atoms are re-run by LK12's procedure: balls of radius 2, 3 and 4 of at most 36 vertices around every $S$ vertex and $S$ edge, shrunk both ways, and each one re-certified by `mobterm_lk7.certify_exact` (`census.check_point` on $H[U]$, rational $x$, $w=1$). Hitting number: **6**, as in LK12.
- **B (rectangle routings, 547 new).** The Möbius grid is the $11\times11$ grid of `ep2.mobius` that `embed_mobius` subdivides into $X$. For grid rows $r_1<r_2$ and columns $c_1<c_2$:
  - the branch vertices are $(r_1,c_1),(r_1,c_2),(r_2,c_1),(r_2,c_2)$;
  - the four rectangle sides are straight grid paths;
  - the two diagonals are routed by a deterministic BFS (sorted neighbours) in the grid minus the paths already used, in both orders.

  `ep2.verify_k4` keeps the odd $K_4$ subdivisions, which is all 3,448 routings. Each is mapped to $X$ along the embedding's edge paths. 1,054 images contain no $S$ edge. For those, `ep3.k4_structure` asserts that $H[U]$ is exactly a $K_4$ subdivision (so induced and chordless), and `ep3.certify` gives $w\cdot x>\alpha_w$. That leaves 630 distinct certified witnesses, 547 of them not already in A. Hitting number of A+B: still **6**.
- **C (cutting-plane witnesses, 31 hard-coded).** A randomised search, which is not part of the check (sketched in §3), repeated three steps: compute a minimum hitting set $T$ of the current family, look for a grid $K_4$ subdivision whose image avoids $T$, then add it. The 31 witnesses are hard-coded in the script as grid edge lists, with 311–686 vertices each. The script re-certifies every one exactly as in B: it is a subset of $X$, has no $S$ edge, is exactly a $K_4$ subdivision, and has `ep3.certify` $w\cdot x>\alpha_w$. Hitting number of A+B+C (729 witnesses): **7**.

## 2. The hitting-number check

HiGHS (`mobterm_lk9.ilp`) returns a minimum hitting set of size 7 with mip_gap 0. The script asserts that this set hits every witness. The bound is then rechecked without the solver, as in LK12 §2, using `mobterm_lk12.can_hit` over the inclusion-maximal incidence classes. This swap is valid because a dominated vertex can be replaced by a dominating one **[paper proof]**. There are 316 classes, 100 of them maximal. The check confirms that **no 6-set hits the family** and that a 7-set does. So no solver is in the check path for $\tau\ge7$.

Before C, LK12's family has exactly 1,200 hitting 6-sets at the level of maximal classes, and all of them contain LK12's large class of 268 vertices. That count is from a development enumeration, not the script.

## 3. How C was found (not part of the check)

The search loop was as follows:
1. Delete the grid edges whose $X$-image meets $T$.
2. Pick 4 random grid vertices and route the 6 paths by randomised BFS in random order.
3. Keep the first routing that is odd, avoids $T$, has no $S$ edge and certifies.

Each round found a new witness within 20,000 tries. τ rose from 6 to 7 after 4 witnesses, and stayed at 7 through 27 more rounds; the run was stopped at its 12-minute limit. Whether $\tau\ge8$ can be reached the same way is **[open]**: the ILP time grows with the family (about 35 s per round at the end).

## 4. What remains [open]

- **τ ≥ 8**: more rounds of §3's cutting-plane search, or witnesses with $S$ chords. 205 of the 330 Lemma F specs have $S$ edges inside and are dropped, since they are not exact $K_4$ subdivisions. **[open]**
  - Done: witnesses that run through $S$ edges give τ_nhp(H) ≥ 10, checked without a solver: [MOBTERM_LK31](MOBTERM_LK31.md) (P9br).
- The exact τ; route (b), a $T$ with $H-T$ h-perfect, still needs a structural proof. **[open]**
  - Route (b) gives τ_nhp(H) ≤ 21 (LK11 OCT minus an apex, certified h-perfect without a solver): [MOBTERM_LK29](MOBTERM_LK29.md) (P9bo).
- ν (P9av), fractional τ* (P9ax), the 138-edge covers (P9bf; LK21's τ ≥ 7 there uses only A-type witnesses, and family B/C would apply there too) and the $L=10$ graph (P9bh/P9bi) are out of scope.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk7`, `mobterm_lk9`, `mobterm_lk12` and their imports) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk25.py | cmp - mobterm_lk25.log
```

The run takes 4:12 wall-clock at 456 MB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
