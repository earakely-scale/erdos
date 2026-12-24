# MOBTERM_TAU5 — τ_nhp of the full k=11 Möbius host is 10 (Erdős #530, BOUND P9w, t-3328b64fa6)

Follow-up to [MOBTERM_TAU4.md §4](MOBTERM_TAU4.md) ("$k=11$ by this script. Not run."). [Script](mobterm_tau5.py) · [C search](hitbb2.c) · [Log](mobterm_tau5.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer: option (b).** For $G[X]=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` (the full $k=11$ square host, 2,473 vertices, 231 routed paths), $\tau_{\rm nhp}(G[X])=10=k-1$ **[exact computation + cited upper bound]**. So $\tau_{\rm nhp}=k-1$ on the full square host at $k=3,5,7,9,11$. The all-odd-$k$ question (option (a)) stays **[open]** (§4).

## 1. Upper bound $\le10$ [paper proof, cited]

MOBTERM_TAU2 §1: delete one interior vertex of each of $k-1$ of the $k$ closure paths.

## 2. Lower bound $\ge10$ [exact computation]

The method is MOBTERM_TAU4 §2's, with `mobterm_tau3`/`mobterm_tau4` functions imported, not copied (`find_k4_targeted`, `automorphisms`, `minimal`; `ep3.check_atom_full` for certificates). Two things change.

**Witnesses [exact computation].** As in MOBTERM_TAU4: odd-face $K_4$ subdivisions of $H=M(11,11)$, each added with all its images under the $2k=22$ automorphisms of $H$ (asserted to preserve adjacency, $|{\rm Aut}|=22$ asserted). Every image is re-certified in $G[X]$ by `ep3.check_atom_full`: a point of $H(G[U])$ with $w\cdot x=\alpha_w+1$, $\alpha_w$ exact. After 49 rounds there are **6,468 certified witnesses**, with 6,468 inclusion-minimal H-site masks of 24–69 sites. Domination of interior vertices by their path ends (MOBTERM_TAU2 §2) is asserted as before, so a hitting set may be taken on H-sites.

**Hitting-set search: `hitbb2.c`.** It is `mobterm_tau4.find_hit`'s branch and bound in C on 128-bit masks: branch on the unhit mask with the fewest allowed sites, branch $i$ takes $v_i$ and forbids $v_1,\dots,v_{i-1}$. It adds two prunes, both sound: (i) an unhit mask with no allowed site is a dead end; (ii) if more than $d$ unhit masks have pairwise disjoint allowed parts (found greedily), $d$ more sites cannot hit them all. It also takes a set of forbidden sites and one required site. Before the run, `mobterm_tau5.py` checks it against brute force on 400 random set systems with forbidden/required sites (asserted), and every set it returns is re-checked in Python.

**Orbit split [paper proof].** The 121 H-sites fall into 6 Aut-orbits $O_1,\dots,O_6$ (sizes 22,22,22,22,22,11); let $r_i=\min O_i$. The minimal-mask family is asserted to be Aut-closed. *Claim:* if some set $T$ of $\le9$ H-sites meets every mask, then for some $i$ there is such a set containing $r_i$ and avoiding $O_1\cup\dots\cup O_{i-1}$. *Proof.* Let $j$ be least with $T\cap O_j\ne\varnothing$ and pick $t\in T\cap O_j$, $g\in{\rm Aut}$ with $g(t)=r_j$. Since the family is Aut-closed, $g(T)$ meets every mask; it contains $r_j$; and it misses $O_1,\dots,O_{j-1}$ because $T$ does and $g$ maps each orbit onto itself. $\square$

**Result [exact computation].** For each $i$, `hitbb2` finds no set of $\le9$ H-sites containing $r_i$ and avoiding the earlier orbits:

| case $r_i$ | orbit size | nodes |
|---:|---:|---:|
| 0 | 22 | 234,305,617 |
| 11 | 22 | 136,462,964 |
| 22 | 22 | 31,911,903 |
| 33 | 22 | 2,818,936 |
| 44 | 22 | 36,897 |
| 55 | 11 | 36 |

So **no 9 H-sites meet every witness**, hence $\tau_{\rm nhp}\ge10$. With §1, $\tau_{\rm nhp}=10$.

**Controls [exact computation].** `--k 9 --target 8` reproduces MOBTERM_TAU4's $\tau_{\rm nhp}\ge8$: 3,780 witnesses after 35 rounds, all 5 orbit cases none (687,447 + 320,850 + 78,537 + 3,430 + 22 nodes), 283 s. Its witness list matches `mobterm_tau4.log`'s first 108 lines and then differs, because the C search returns different hitting sets, so later rounds search around different vertices. `--k 7 --target 6` gives $\ge6$. With `--checkpoint` the script saves its state after each round and resumes from it; a run killed and resumed at $k=7$ gave a log byte-identical to a fresh run. The committed log came from a `--checkpoint` run that was not interrupted. A fresh run without `--checkpoint` gave a byte-identical log (`cmp`), see Reproduce.

## 3. Consequences

- **MOBTERM's universal factor [paper proof + cited exact].** MOBTERM_LK's construction at $k=11$ with this core is built and checked in [MOBTERM_LK2](MOBTERM_LK2.md) (P9x). Its terminal graph has $\tau_{\rm nhp}=10$ and $\nu_{\rm nhp}=1$ (component argument: [MOBTERM_TAU6 §4](MOBTERM_TAU6.md)), so a universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs needs $c\ge10$.
- **$\tau_{\rm nhp}=k-1=2\tau_{\rm family}$ at $k=3,\dots,11$** [exact computation]: the family undercounts by exactly 2 (EP3: $\tau_{\rm family}=(k-1)/2$).

## 4. [open]

- **All odd $k$ [open].** Unchanged from MOBTERM_TAU4 §4: a paper proof that every $k-2$ H-sites leave an odd-face $K_4$ in $H-T$. **Update (P9ac):** [MOBTERM_TAU6](MOBTERM_TAU6.md) proves it when $T$ misses a mirror row pair or both boundary columns (all of $k=3$ up to Aut). The rest is its Lemma M° [open]. [MOBTERM_TAU7](MOBTERM_TAU7.md) (P9ag) settles Lemma M° at $k=5,7$ with explicit witnesses and reduces all odd $k$ to Lemma M°° [open].
- **$k=13$ by this script [open].** Not run. $169>128$ sites need wider masks, and the search grew from about $10^6$ nodes ($k=9$) to $4\cdot10^8$ ($k=11$, all cases).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
gcc -O2 -o hitbb2 hitbb2.c
python3 -B mobterm_tau5.py > mobterm_tau5.log      # 18:13 wall, 320 MB peak RSS (/usr/bin/time -v, host load 4-7 on 4 CPUs); deterministic (seed 1); timings on stderr
```
The binary `hitbb2` is not committed; build it first (the script calls it from its own directory). The script refuses to run without assertions and imports `ep.py`, `ep2.py`, `ep3.py`, `mobterm_tau3.py` and `mobterm_tau4.py`; no existing script or log is changed.
