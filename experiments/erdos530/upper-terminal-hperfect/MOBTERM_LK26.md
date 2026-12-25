# MOBTERM_LK26 — certified odd cycle transversal lower bounds 18 for the 138-edge covers H′ (Erdős #530, BOUND P9bl, t-1b7295077e)

Erdős #530, BOUND P9bl. This note answers the first item of [MOBTERM_LK21 §4](MOBTERM_LK21.md) [open]. Notation is that of MOBTERM_LK17/LK21: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$), $G[X]$ the four-relation graph (2,583 edges), $S'$ = [mobterm_lk10_S138.txt](mobterm_lk10_S138.txt) or [mobterm_lk10_S138P.txt](mobterm_lk10_S138P.txt) (SHA-256 checked by `mobterm_lk17.host`), $H'=G[X]\cup S'$ (2,721 edges). [Script](mobterm_lk26.py) · [Log](mobterm_lk26.log) · Certificates: [S138](mobterm_lk26_cert_S138.txt), [S138P](mobterm_lk26_cert_S138P.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a), partial, with the reason it stops (b).**

| cover | certified packing `O` | min OCT $\lvert T\rvert$ | certified packing `T` | min LK9 $\lvert T'\rvert$ | before (LK21) |
|---|---|---|---|---|---|
| S138 | 17.599511 | $18\le\cdot\le21$ | 16.615964 | $17\le\cdot\le21$ | 14..21, solver-reported |
| S138P | 17.985170 | $18\le\cdot\le21$ | 16.976693 | $17\le\cdot\le21$ | 16..21, solver-reported |

The lower bounds are **[paper proof + exact computation]**. The upper bound 21 is LK21 §1's sets, re-checked here. The packing value does not reach 21 (it is below 18 in both cases), so **OCT = 21 is not claimed**. The exact minimum OCT lies in $\{18,\dots,21\}$ and is **[open]**.

## 1. Lemma [paper proof]

This is MOBTERM_LK14 §1 verbatim. If odd cycles $C$ of $H'$ carry weights $y_C\ge0$ with $\sum_{C\ni v}y_C\le1$ for every vertex, then every odd cycle transversal has $|T|\ge\sum_C y_C$. If every $C$ also uses an $S'$ edge, then every LK9 set $T'$ (every block of $H'-T'$ that contains an $S'$ edge is bipartite) has $|T'|\ge\sum_C y_C$. An OCT is in particular an LK9 set, so LK21's 21-sets bound both minima from above.

## 2. The check [exact computation]

Each certificate file (sha256 pinned in the script) has lines `tag a v1 … vk`: a cycle $v_1\cdots v_kv_1$ with weight $a/10^6$, tag `O` (odd cycle of $H'$) or `T` (odd cycle of $H'$ through an $S'$ edge). The script rebuilds $H'$ with `mobterm_lk17.base` / `mobterm_lk17.host` and runs `mobterm_lk14.check_packing` unchanged. That function checks that the vertices of each cycle are distinct, that consecutive vertices (closing pair included) are adjacent in $H'$, that the length is odd and, for `T`, that some edge is in $S'$. It then sums the vertex loads in exact integers and asserts that each is $\le10^6$. The script asserts the rounded-up totals $18$ (`O`) and $17$ (`T`) for both covers. It also re-checks with `mobterm_lk14.bipartite_minus` that $H'-T$ is bipartite for LK21's hard-coded 21-set $T$. No solver is called.

| cover | `O` cycles | lengths | max load | `T` cycles | lengths | max load |
|---|---|---|---|---|---|---|
| S138 | 149 | 3..273 | 999996 | 107 | 3..495 | 999997 |
| S138P | 154 | 3..273 | 999997 | 123 | 3..497 | 999997 |

## 3. How the packings were found, and why they stall at 18 (b)

The search code is not part of the check: only the listed certificates are certified. It is kept in the author's workspace (`search.py`). It first deletes vertices of degree ≤ 1 repeatedly, then runs column generation on the packing LP $\max\sum y_C$ subject to vertex loads $\le1$. HiGHS (`scipy.optimize.linprog`) solves the LP.

- **`O` pricing.** Every odd cycle meets LK21's 21-set $T$. For each $t\in T$, Dijkstra on the parity double cover finds a minimum-dual-weight odd closed walk through $t$, using duals $+10^{-7}$ as vertex weights. An odd simple cycle of no larger weight is then extracted by splitting at repeated vertices. The loop ended with no improving cycle (101 rounds for S138, 112 for S138P). So the values 17.5996 and 17.9853 are the fractional OCT numbers of $H'$, up to floating point and the $10^{-7}$ perturbation. A fractional packing therefore **cannot certify more than 18** for either cover. Going further needs an integral argument, for example branching or odd-cycle cuts on the OCT ILP. **[open]**
- **`T` pricing.** For each $S'$ edge $ab$, Dijkstra finds a cheapest even $a$–$b$ path in $H'-ab$. Non-simple walks are skipped, so the values 16.62 and 16.98 are valid packing values but are **not claimed** to be LP optima.
- The weights were scaled by $(1-2\cdot10^{-6})$ and rounded down to multiples of $10^{-6}$, which keeps every load $\le1$ (checked).

## 4. What this means [paper proof]

LK21 §3's picture is unchanged and now certified: every transversal route gives $\nu_{\rm nhp}(H')\le|T|$ with $|T|\ge18$, and LK9's route gives at best $\nu\le1+17=18$. Neither reaches a single-digit bound. The analogous barrier for LK6's host was 20 (LK14). The covers lower it by 2, not by the 6–8 that LK21's solver-reported dual bounds suggested.

## 5. Open [open]

- The exact minimum OCT of $H'$, in $\{18,\dots,21\}$, and the exact minimum $T'$, in $\{17,\dots,21\}$.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`, `mobterm_lk9`, `mobterm_lk11`, `mobterm_lk12`, `mobterm_lk14`, `mobterm_lk17`, `mobterm_lk21`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed (they are needed for imports only):

```sh
python3 -IB mobterm_lk26.py | cmp - mobterm_lk26.log
```

The run takes 0:45 wall-clock at 94 MB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
