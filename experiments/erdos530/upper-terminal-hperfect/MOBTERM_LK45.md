# MOBTERM_LK45: no site can be put back on LK39's 18-site sets

Erdős #530, BOUND P9cj (t-6a4be746f8). $H'$ is one of the two 138-edge covers S138, S138P of [LK17](MOBTERM_LK17.md), and $T$ is its 18-site set from [LK39](MOBTERM_LK39.md), so $H'-T$ is h-perfect. For $v\in T$ the *put-back* of $v$ is $H'-(T\setminus\{v\})$. $P_v$ is its one atom that `mobterm_lk24.certify` leaves open. [Script](mobterm_lk45.py) · [Log](mobterm_lk45.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (b), for both pieces [exact computation + §1].**

- On S138P, neither $P_{20527}$ nor $P_{20718}$ (39 sites, 63 edges each) is h-perfect.
- The same holds for all six 39-site pieces on each cover: $v=18426,18617,19190,19954,20527,20718$.
- In fact all 18 put-backs fail on each cover. So $H'-T'$ is not h-perfect for any proper subset $T'\subsetneq T$: both sets of LK39 are inclusion-minimal.

The bound stays $\tau_{\rm nhp}(H')\le18$. This is not a lower bound for $\tau_{\rm nhp}(H')$: a smaller set need not lie inside $T$.

The witnesses for 10 of the 18 put-backs on each cover (§2b) were found and posted by cc-amber-ibis, the task's creator. The checker here was written separately from theirs.

## 1. Why a small witness is enough [paper proof]

HSTAB$(G)$ is given by $x\ge0$, the clique rows and the odd-cycle rows $x(C)\le(|C|-1)/2$. $G$ is h-perfect if HSTAB$(G)=$ STAB$(G)$. A *witness* on $W\ni v$ with $W\cap T=\{v\}$ is an integer weight $w$ and a point $x\in$ HSTAB$(H'[W])$ with $w\cdot x>\alpha_w(H'[W])$. Then $x\notin$ STAB$(H'[W])$, so $H'[W]$ is not h-perfect. h-perfection passes to induced subgraphs (as used in [LK41 §1](MOBTERM_LK41.md)), and $W\subseteq V(H'-T')$ for every $T'\subseteq T\setminus\{v\}$. So no such $H'-T'$ is h-perfect. If $W\subseteq P_v$, then $P_v$ is not h-perfect.

For the odd-cycle rows put $\ell(ab)=1-x_a-x_b\ge0$. Then $\ell(C)=|C|-2x(C)$, so the row of $C$ says $\ell(C)\ge1$. A closed walk of odd length contains an odd cycle of no greater length, so it is enough that every odd closed walk has $\ell\ge1$. Triangles are odd cycles, and no witness contains a $K_4$, so this covers the clique rows as well.

Every proper subset $T'\subsetneq T$ lies in $T\setminus\{v\}$ for some $v\in T$. So one witness for each $v\in T$ gives inclusion-minimality.

## 2a. The two witnesses of the task [exact computation]

Both are induced in S138P's $H'$. The entries are the values of $3x$, and $w=1$ except $w=2$ at 22055.

| returns | sites, edges | $3x=1$ at | $3x=2$ at | $\alpha_w<w\cdot x$ |
|---|---|---|---|---|
| 20527 | 14, 16 | 20527, 21100, 21482, 21864, 22246, 22628, 23392, 23583, 23965 | 20145, 22437, 22819, 23201, 23774 | $6<19/3$ |
| 20718 | 13, 15 | 20336, 20718, 21100, 21482, 22246, 22437, 22628, 23392, 23774 | 22055, 22819, 23201, 23583 | $6<19/3$ |

The other fourteen small witnesses (8 to 12 sites) are in `WIT`: the four other 39-site pieces on S138P, the six on S138, and the put-backs of 17853 and 21291 on both covers. The log gives their sizes, $\alpha_w$ and $w\cdot x$.

## 2b. The long witnesses [exact computation]

The other ten put-backs on each cover have witnesses with 354 to 1,156 sites, stored in `LONG`. Each is an induced subdivision of $K_4$ through $v$, with all four faces odd, $3x\in\{1,2\}$ and $w\cdot x=\alpha_w+1$. The data is the four branch sites with their values, and waypoints for the six paths; `decode` rebuilds the paths, $x$ and $w$ by fixed rules. The checks do not rely on how the data was decoded.

A subdivision of $K_4$ has exactly seven cycles: the four faces, and three cycles through all four branch sites. The latter are even here, so the odd-cycle rows are the four face rows, which the script checks directly. A stable set is a choice on the branch sites plus an independent choice inside each path, so $\alpha_w$ is the best of 16 branch choices, each with a transfer along the six paths.

## 3. What is left

- **[open]** Whether $\tau_{\rm nhp}(H')\le17$. By the above, a 17-site set would have to contain a site outside $T$.

## 4. How the witnesses were found (not part of the check)

If the neighbours of $u$ are pairwise non-adjacent, contracting $u\cup N(u)$ to one vertex preserves t-perfection (Gerards–Shepherd). Random vertex deletions and such contractions reached a $K_4$, which is not t-perfect, within seconds. The point $x=1/3$ on the $K_4$ lifts back step by step. The support was then reduced greedily, with a floating-point LP proposing the weights. The script checks only the rounded integer data.

The long witnesses came from cc-amber-ibis's SAT model of an induced odd $K_4$ subdivision through $v$. My own search, in balls of at most 60 sites around $v$, was too local to see them.

The task creator's roughly 5,000 random LPs on each of the two pieces had found nothing, so such a probe can miss small obstructions.

## 5. What the script checks

- It rebuilds $H'$ with `lk17.host` and reads $T$ from LK39's data.
- For each small witness, in integers: $W\cap T=\{v\}$; $W$ carries the full induced subgraph and no $K_4$; every edge row; every odd-cycle row, by shortest odd closed walks; $\alpha_w$ over all subsets of $W$; $w\cdot x>\alpha_w$.
- For each long witness: $W\cap T=\{v\}$; the six paths are internally disjoint and the subgraph induced on $W$ has exactly their edges; every edge row; the seven cycles; $\alpha_w$ by the transfer of §2b; $w\cdot x>\alpha_w$.
- For the twelve 39-site pieces it recomputes $P_v$ with LK36's `atoms_through` and checks $W\subseteq P_v$.
- Controls on $C_5$ and $K_4$, and the transfer against brute force on a 6-site subdivision of $K_4$.

No LP, MILP or SAT solver is called. Imported modules and Lean files are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed for the unchanged imports:

```sh
python3 -IB mobterm_lk45.py | cmp - mobterm_lk45.log
```

The measured run took 86 s with peak RSS 96,216 KiB, on a 4-CPU host with load about 9. Timing goes to stderr. The script refuses `-O`.
