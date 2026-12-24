# The three 3-mark Ruzsa images of REACHDENSE4 are excluded (P9y, route 2)

**Outcome: option (a), for all three images.** This follows up [REACHDENSE4](REACHDENSE4.md) §4 (a). That note left three 3-mark affine Ruzsa images plus extra marks $\{1,120\}$ (marks 0 and 1) "not excluded" by its level-2 bound. They are $h=g^{44471}$ (marks 3,5,6) and $h=g^{89323}$ (marks 4,6,7) at $p=374{,}719\approx0.82m$, and $h=g^{13261}$ (marks 5,6,7) at $p=388{,}403\approx0.85m$. Here, a stronger lower bound on deletions exceeds the slack for each of them. **[exact computation]** No lift-or-delete repair of any of the three images keeps its three marks plus $1$ and $120$ at density $\lceil4m/5\rceil$. (The name REACHDENSE5 is taken by P9v's submission.)

[Script](reachdense6.py) · [log](reachdense6.log). Run `python3 -IB reachdense6.py` in this directory. It takes 34 s, with peak RSS 1.04 GB (`/usr/bin/time -v`), and ends with `ALL CHECKS PASSED`. It imports `reachmob`, `ruzsa_marks`, `ruzsa_repair` and `reachdense4` (`constraints`, `packing`) unchanged. Notation, the marks and the lift-or-delete model are as in REACHDENSE4 §1, with $m=456{,}976$, $M=\ell^8$, $\lceil4m/5\rceil=365{,}581$ and slack $=(p-1)+2-\lceil4m/5\rceil$.

## 1. Cores and the bound [paper proof]

A repair chooses $\varepsilon_k\in\{0,1\}$ for every double element $k$ and deletes a set $D$. Each conflict of `reachdense4.constraints` with an extra mark $y\in\{1,120\}$ is an integer equation over the lifts: either $y+L(s)=L(s_1)+L(s_2)$ or $2y=L(s)+L(s_1)$. Every conflict that holds under $\varepsilon$ must meet $D$.

A **core** is a set of conflicts such that every choice of lifts makes at least one of them hold. So $D$ meets the union of a core's elements, whatever the lifts. The script uses four kinds of core, all built from conflicts with at most two double elements:

- **F**: a conflict with no double element that holds (REACHDENSE4's level 1).
- **U**: a conflict with one double element that holds at both of its lifts. None occur.
- **L2**: one conflict that blocks $\varepsilon_k=0$ and one that blocks $\varepsilon_k=1$, each having $k$ as its only double element. REACHDENSE4 kept one blocking conflict per $(k,\text{value})$. Here up to three per $(k,\text{value})$ are kept, smallest first.
- **B (new)**: for a pair $\{a,b\}$ of double elements, 2 to 4 constraints whose blocked assignments together cover all of $\{0,1\}^2$. The constraints may be conflicts whose only doubles are $a,b$ (for example $\varepsilon_a+\varepsilon_b=1$, $\varepsilon_a-\varepsilon_b=0$, $\varepsilon_a+\varepsilon_b=0$), or unary blocks on $a$ or $b$.

The bound ignores conflicts with three double elements, mark–mark conflicts, the 161 core sites, and the fixed lift of the in-image marks (they are treated as free and deletable). Each of these omissions only weakens the bound.

**Two certificates.**
1. **Disjoint packing.** Any family of pairwise disjoint cores is a lower bound on $|D|$.
2. **Fractional packing.** Suppose $y\ge0$ satisfies $\sum_{C\ni v}y_C\le1$ for every element $v$. Then $|D|\ge\sum_Cy_C$, because $D$ meets every core, so $\sum_Cy_C\le\sum_C y_C|D\cap C|=\sum_{v\in D}\sum_{C\ni v}y_C\le|D|$ (LP duality for hitting sets, weak direction).

The script solves the packing LP with scipy HiGHS and rounds $y$ down to multiples of $10^{-6}$. It then checks the packing constraints and the total in **exact integer arithmetic**.

**Independent check of every core used.** Each core that has positive weight, or is chosen by the greedy packing, is re-verified by brute force, independently of the coefficient bookkeeping. The check enumerates every lift choice ($r$, or $r+n$ when $r+n\le M$) of the core's elements and asserts that some conflict of the core holds as an integer equation (`verify_core`).

## 2. Results [exact computation]

| image | $p/m$ | conflicts ($\le2$ doubles) | cores F / L2 / B | greedy, level $\le2$ | greedy, all cores | LP (verified) | slack | |
|---|---:|---:|---:|---:|---:|---:|---:|:-:|
| $g^{44471}$, marks 3,5,6 | 0.820 | 280,593 | 113 / 19,269 / 39,549 | 11,199 | **15,939** | **18,110** | 9,139 | excluded |
| $g^{89323}$, marks 4,6,7 | 0.820 | 281,340 | 115 / 19,262 / 40,148 | 11,279 | **16,079** | **18,308** | 9,139 | excluded |
| $g^{13261}$, marks 5,6,7 | 0.850 | 286,532 | 10,387 / 49,907 / 62,593 | 26,226 | **28,856** | (not run) | 22,823 | excluded |

- The greedy disjoint packing alone exceeds the slack for all three images. The verified LP bound is about twice the slack at $0.82m$.
- The LP is skipped at $0.85m$. With about 83k distinct cores it ran for more than 8 minutes, which is over the rerun budget. An earlier run, without de-duplicating rows, gave a verified LP bound of 32,808 there. That run is not in the log.
- Even without the B cores, keeping several blocking conflicts per $(k,\text{value})$ already lifts REACHDENSE4's level-2 numbers (7,557 / 7,610 / 21,559) above the slack: to 11,199, 11,279 and 26,226.

## 3. What this settles and what stays open

- **[exact computation]** REACHDENSE4 §4 (a)'s three "not excluded" 3-mark images are excluded. For each of them, no lift-or-delete repair holding the image's 3 marks plus marks 1 and 120 reaches $\lceil4m/5\rceil$. Together with REACHDENSE4 §2, every image tested so far by REACHDENSE4's two scans fails to give a 5-mark lift-or-delete repair.
- **[open]** This covers only these three images. Other 3-mark images at $0.8m<p<0.86m$, and other $a$, were not scanned with the stronger bound. The level-$\le2$ bound with several blocking conflicts per $(k,\text{value})$ costs about 10 s per image, so such a scan is cheap. **[heuristic]** The margin (1.3–2× the slack) suggests it would exclude them too.
- **[open]** Exchange with non-image elements and route 3 (a paper bound on marks) are untouched, as stated in REACHDENSE4 §4. So is (b), a witness.
