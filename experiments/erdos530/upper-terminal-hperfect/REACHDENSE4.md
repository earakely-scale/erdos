# Re-lifting repair of Ruzsa images: measured costs (P9s, route 2)

**Outcome: option (c), a sharp [open] statement with measured costs.** This follows up [REACHDENSE3](REACHDENSE3.md) §4, route 2. Every repair tried here is a *lift-or-delete* repair of an affine Ruzsa image $A(h,\lambda,d)$ at a prime $p<m$. At a smaller prime, $n=p(p-1)<M$, so many residues have two lifts in $[1,M]$, and a conflict can be broken by re-lifting an element instead of deleting it. On the active $k=3$ row we tested seven primes from $0.805m$ to $m$, each with the image through the two largest marks.

- **[exact computation]** For each of these seven images, every lift-or-delete repair that holds **5 or more** of the eight marks falls below $\lceil4m/5\rceil$.
- **[exact computation]** A WalkSAT-style lift search is far from reaching even 4 marks at $p\approx0.805m$, $0.82m$ and $0.85m$.
- No witness for (a) is claimed. Route 3, a paper mark bound, was not attempted.

[Bounds script](reachdense4.py) · [log](reachdense4.log) · [Lift search](reachdense4_flip.py) · [log](reachdense4_flip.log)

Notation is as in REACHDENSE2/3: $m=\ell^4=456{,}976$, $M=\ell^8$, $\lceil4m/5\rceil=365{,}581$. The marks are $1, 120, 17402255676, 17402255677, 34804511099, 52206766487, 87011277249, 104413532642$, indexed 0–7 in that order. The scripts import `reachmob`, `ruzsa_marks` and `ruzsa_repair` unchanged (the `Image` class and `diff_solve`).

## 1. Lift-or-delete repairs and two lower bounds [paper proof]

Fix $p$ prime with $n=p(p-1)\le M$ and an image $A$ with residues $r\in[1,n]$ ($0\mapsto n$). A residue is *double* if $r+n\le M$ and *single* otherwise. A lift-or-delete repair picks a lift $r+\varepsilon_r n$ ($\varepsilon_r\in\{0,1\}$, and $\varepsilon_r=0$ for singles) for each kept residue, deletes the rest, and adds the marks that are not in the image ("extra"). Marks in the image keep their own lift. The kept lifts form a Sidon set by REACHDENSE2 Lemma 2, so the only conflicts are those that involve a mark. For an extra mark $y$, Lemma 1 (difference uniqueness mod $n$) gives at most one $\{s,s_2\}$ per $s_1$ with $y+s\equiv s_1+s_2$. With $t_0=(y+r_s-r_{s_1}-r_{s_2})/n\in\{-1,0,1\}$, the integer equation holds iff
$$\varepsilon_{s_1}+\varepsilon_{s_2}-\varepsilon_s=t_0 .$$
For $2y=s+s_1$ the condition is $\varepsilon_s+\varepsilon_{s_1}=t_0$.

**Level 1 (forced).** If every element of a conflict is single and $t_0=0$, then no choice of lifts breaks it, so one of its elements is deleted.

**Level 2.** Let $k$ be double. Suppose one conflict $T_0$ has $k$ as its only double element and holds at $\varepsilon_k=0$, and another such conflict $T_1$ holds at $\varepsilon_k=1$. Then the repair deletes an element of $T_0\cup T_1$ ($\le5$ elements), whichever lift $k$ gets.

A family of pairwise disjoint sets of these two kinds is a lower bound on the number of deletions. If it exceeds the slack $(p-1)+\#\text{extra}-\lceil4m/5\rceil$, no lift-or-delete repair of that image reaches density $4/5$ with those marks. This holds a fortiori with the 161 core sites, other conflict types, and conflicts with $\ge2$ doubles, which the bound leaves out.

**Why small marks are cheap at level 1.** A single residue satisfies $M-n<r\le n$. So a forced $y+s=s_1+s_2$ needs $y=s_1+s_2-s>2M-3n$, and a forced $2y=s+s_1$ needs $y>M-n$. At $p=0.805m$, $2M-3n\approx0.056M\approx1.17\cdot10^{10}$, so marks 0 and 1 have **no** forced conflicts there, while mark 2 ($1.74\cdot10^{10}$) has about 170. The table in §2 matches this.

**The trade-off.** The fraction of double residues is about $(M-n)/n$, which is positive only when $p<m$. The slack $p-1+\#\text{extra}-\lceil4m/5\rceil$ shrinks to $0$ as $p\downarrow0.8m$. Re-lifting therefore pays only in the window $0.8m<p<m$.

## 2. Measured bounds, active row [exact computation]

`reachdense4.py` first reports level 1 for the image through marks 0 and 1 ($h=g$, the least primitive root). The per-mark forced counts grow steeply with the mark's value: at $p=0.805m$ they are $167, 179, 2659, 8338, 25825, 28920$ for marks 2–7 (log). It then reports level 2 for the image through **marks 6 and 7** (the two most expensive marks), adding the cheapest extra marks first:

| $p$ | $p/m$ | double | slack | +{0,1} (4 marks) | +{0,1,2} (5) | +{0..3} (6) | +{0..5} (8) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 367,853 | 0.805 | 54% | 2,273 | **2,774** ✗ | 7,612 ✗ | 10,447 ✗ | 19,464 ✗ |
| 374,719 | 0.820 | 49% | 9,139 | 7,554 | 14,016 ✗ | 17,613 ✗ | 27,393 ✗ |
| 388,403 | 0.850 | 38% | 22,823 | 21,342 | 29,084 ✗ | 33,270 ✗ | 43,566 ✗ |
| 402,137 | 0.880 | 29% | 36,557 | 37,171 ✗ | 45,113 ✗ | 49,696 ✗ | 59,501 ✗ |
| 411,259 | 0.900 | 23% | 45,679 | 47,411 ✗ | 55,534 ✗ | 60,285 ✗ | 69,589 ✗ |
| 434,117 | 0.950 | 11% | 68,537 | 70,969 ✗ | 79,477 ✗ | 84,949 ✗ | 93,289 ✗ |
| 456,959 | 1.000 | 0.01% | 91,379 | 92,790 ✗ | 101,500 ✗ | 107,094 ✗ | 115,659 ✗ |

The entries are disjoint-family lower bounds on deletions, and ✗ means the bound exceeds the slack (the slack shown is for 2 extras; it grows by 1 per further extra, as in the log). The row $p=m$ reproduces REACHDENSE2's deletion-only bound ($92{,}799$ there, for a different image). **For each of these seven images, no lift-or-delete repair holds 5 marks.** The "double" column is the share of elements with two lifts.

## 3. The lift search does not reach the 4-mark window [exact computation]

Level 2 does not rule out 4 marks at $p=0.82m$ and $0.85m$. `reachdense4_flip.py` tests this directly at $p=0.805m$, for the same image plus marks 0 and 1. It enumerates every conflict involving a mark under the current lifts (the `ruzsa_repair` types plus core sites), using `diff_solve` and integer lookups. Each round it flips one double element of each conflict in a disjoint family (probability 0.8, seed 1). The best assignment is then repaired by deletion.

| $p/m$ | rounds | conflicts (start → best) | disjoint | deleted | $\lvert I\rvert$ (4 marks) | vs $365{,}581$ |
|---:|---:|---:|---:|---:|---:|:-:|
| 0.805 | 25 | 184,088 → 44,492 | 29,419 | 31,595 | 336,259 | no |
| 0.82 | 30 | → 57,682 | 36,209 | 39,926 | 334,794 | no |
| 0.85 | 30 | → 84,853 | 49,357 | 56,964 | 331,440 | no |
| 0.85, $h=g^{13261}$ (3-mark image, marks 5,6,7) | 30 | → 85,574 | 49,705 | 57,529 | 330,875 (5 marks) | no |

Only the $0.805$ row is in the committed log (23 s). The other rows are reproducible with `python3 -IB reachdense4_flip.py 0.82 30`, `... 0.85 30` and `... 0.85 30 13261` (about 30 s each). Their logs are not committed. The search stalls after about 20 rounds. Its best disjoint families are 2–11 times the level-2 bound, and every final $|I|$ is below both $\lceil4m/5\rceil$ and REACHDENSE2's identity-lift 4-mark target ($370{,}939$ at $p=m$). The conflicts with $\ge2$ double elements, which the bounds leave out, form a dense constraint system: each double element lies in about three conflicts per extra mark. In this search they cost more than deletion-only repair at $p=m$. [heuristic: a greedy search, not an optimum]

## 4. What stays open [open]

- **(a) is still open.** Re-lifting at $0.8m<p<m$ does not improve on deletion-only repair in any image tested. The rigorous level-2 bound excludes 5 marks in the seven images of §2 (one $h$ per $p$, line through marks 6, 7). It does not exclude **3-mark images plus extras $\{1,120\}$**. `reachdense4.py` finds such images by scanning $a$ upward: $h=g^{44471}$ (marks 3,5,6) and $h=g^{89323}$ (marks 4,6,7) at $p=0.82m$, with bounds $7{,}557$ and $7{,}610$ against a slack of $9{,}139$; and $h=g^{13261}$ (marks 5,6,7) at $p=0.85m$, with bound $21{,}559$ against $22{,}823$. All three are *not excluded*. The one we searched, at $0.85m$, ended at $49{,}705$ disjoint conflicts (§3), far above the slack. So the sharp remaining question for route 2 is whether some lift assignment for a 3-mark Ruzsa image at $0.8m<p<0.86m$ leaves at most the slack in conflicts with marks $1, 120$ (an exact 0/1 problem with about $2\times10^5$ variables), or whether a stronger relaxation, using the 2- and 3-double conflicts, already exceeds the slack. **Update (P9y): all three are excluded.** In [REACHDENSE6](REACHDENSE6.md), cores on pairs of double elements and an exactly verified fractional packing give deletion bounds 18,110 / 18,308 / ≥28,856 against slacks 9,139 / 9,139 / 22,823.
- **Exchange with non-image elements** (adding integers outside every lift) was not tried. Each new integer $x$ meets about one conflict $x+c=a+b$ per $b$ in the image whose difference class is hit. That is $\Theta(m)$ conflicts per added element, the same order as a mark [heuristic, not measured], so a one-for-one exchange looks unprofitable.
- **Route 3** (a paper bound $k<8$ on marks in any dense Sidon $I$) was not attempted. REACHDENSE3 §3.2 still applies: a bound below 5 for all $I$ would contradict the Singer heuristic.
- (b) and the ψ comparison still need a witness.

Run: `python3 -IB reachdense4.py` (about 2 min) and `python3 -IB reachdense4_flip.py` (about 25 s), both in this directory. Each ends with `ALL CHECKS PASSED`. Nothing in Lean is touched.
