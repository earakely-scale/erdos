# SIGFOLD2 — the signature count $N$ is unbounded, and a local multiplicity replaces it (Erdős #530, BOUND P8i, t-f0618aa37e)

Follow-up to [SIGFOLD](SIGFOLD.md) §5 (l.93 [open]) and [ORBIT_WINDOW](ORBIT_WINDOW.md). [Script](sigfold2.py) · [Log](sigfold2.log)

**Question (P8i).** SIGFOLD §5 proves $\tau_{\rm nhp}\le Nw^*\nu_{\rm nhp}$. Here $N$ is the number of signatures that carry atoms and $w^*$ the largest orbit-window count. Is $N$ bounded under (T0)–(T5)? Or does some terminal-feasible host make the sum not $o(m)$?

**Answer.**
1. **$N$ is not bounded, not even by $m^{c}$ for $c<1/2$ [paper proof, §1].** DENSITY's helper-free $k$-pool layout is the actual output of a final refinement, where the process stops, so it is terminal. It has $N=k=\Theta(m^{1/2})$ distinct signatures, $5\le w^*\le6$ and $\nu_{\rm nhp}=\tau_{\rm nhp}=\Theta(m^{3/4})$. So the product $Nw^*\nu_{\rm nhp}=\Theta(m^{5/4})$ is not $o(m)$ on a terminal family. The quantity the proof actually needs, $\sum_\sigma w_\sigma\nu_\sigma\le6\nu_{\rm nhp}$, is $o(m)$ there. The checker confirms $N=k$ exactly for $k=1,\dots,4$ at $L=6$ and for $k=1,2$ at $L=7$ [exact computation, §3].
2. **$N$ can be replaced by a local multiplicity [paper proof, §2].** Let $\mu$ be the largest number of signatures that have an atom of the family through one vertex, and $a$ the largest atom size. Then
$$\tau(\mathcal F)\ \le\ \sum_\sigma w_\sigma\nu_\sigma\ \le\ w^*\,\min\bigl(N,\ 1+a(\mu-1)\bigr)\,\nu(\mathcal F),\qquad \mu\le\sum_{j=1}^{a}(e\Delta)^{j}.$$
   When the signature classes occupy disjoint vertex sets ($\mu=1$, as in every DENSITY layout), this gives $\tau\le w^*\nu$ for any $N$.
3. **What remains [open, §4].** The global count $N$ is no longer an obstacle. The remaining factors are $w^*$, which can be $\Theta(m)$ at $N=1$ ([ORBIT_WINDOW](ORBIT_WINDOW.md); full-chain reachability is P8h, [ORBIT_REACH](ORBIT_REACH.md) [open]), and the local term $a\mu$. No terminal host is known where $\mu\ge2$ and atoms of distinct signatures overlap. Note also that $a$ is unbounded on EP2's routed families.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. $N=\Theta(m^{1/2})$ on DENSITY's layout [paper proof]

[DENSITY](../upper-marginal-sharp/terminal/DENSITY.md) (accepted) builds, for either threshold table and all large $M$, a host $C\subseteq[1,M]$ with $k=\lfloor(M/(3\cdot10^6L^4))^{1/3}\rfloor=\Theta(m^{1/2})$ pools ("How many pools fit in the interval"). The final refinement returns $kT$ isolated five-wheels, $T$ per pool. The refinement stops there ("The queries and the terminal graph"), so the output is terminal. DENSITY verifies (T0)–(T2) explicitly, and every edge has its own rule-4 Yes witness with the same positive difference, which gives (T5). The atoms are exactly the wheels (each $W_5$ is minimally non-h-perfect, SIGFOLD §3). So $\nu_{\rm nhp}=\tau_{\rm nhp}=t=kT=\Theta(m^{3/4})$.

*Signatures.* A wheel of pool $j$ has its edges witnessed by translations $T_{s_jd}$, where $d$ runs over the ten unscaled edge lengths of the offset set $\{0,1,3,7,15,31\}$. All ten occur, so its signature is $\sigma_j=\{T_{s_jd}\}$, the same for all $T$ wheels of the pool. DENSITY proves that the 15 internal lengths of one pool are disjoint from those of every other pool (scales $s_j=31(k-1)+1+j$, ratio $\le32/31$). Hence $\sigma_j\ne\sigma_{j'}$ for $j\ne j'$, and $N=k$.

*Windows.* Since the offsets include the length $1$, $g_{\sigma_j}=s_j$, $B_{\sigma_j}=31s_j$ and $f=x$. A window $(r-31s_j,r]$ at a wheel's own maximum contains exactly five of its six sites, so $w_{\sigma_j}\ge5$. Block starts are $1+RA_i$ with distinct $A_i$ and radix $R=62\max_js_j+1$. Every block spans at most $31\max_js_j$, so consecutive blocks are more than $31\max_js_j\ge B_{\sigma_j}$ apart. Hence a window meets at most one block, and $w_{\sigma_j}\le6$. So $5\le w^*\le6$ for every $k$. The checker finds $w^*=5$ on every replay.

So $Nw^*\nu_{\rm nhp}\ge5kt=\Theta(m^{5/4})$, while $\sum_\sigma w_\sigma\nu_\sigma\le6\sum_jT=6t=\Theta(m^{3/4})=o(m)$. **No bound $N=O(m^{c})$ with $c<1/2$ holds for terminal graphs**, and the product form of SIGFOLD §5 cannot give $o(m)$ on this family. Its first inequality, $\tau\le\sum_\sigma w_\sigma\nu_\sigma$, does give $o(m)$ here.

The same holds for any fixed connected atom $G$ in DENSITY's "any fixed connected graph" construction, for example S1, with $N=k$.

## 2. A local replacement for $N$ [paper proof]

Fix a family $\mathcal F$ of atoms with fixed (T5) witnesses, as in SIGFOLD §1. Let $\mathcal F_\sigma$ be its members of signature $\sigma$, $\nu_\sigma=\nu(\mathcal F_\sigma)$, $w_\sigma=\max_O w_{\sigma,O}$ and $w^*=\max_\sigma w_\sigma$. Put
$$\mu_x=\#\{\sigma:\ x\in A\text{ for some }A\in\mathcal F_\sigma\},\qquad \mu=\max_x\mu_x,\qquad a=\max_{A\in\mathcal F}|A|.$$

**Lemma.** $\nu(\mathcal F)\le\sum_\sigma\nu_\sigma\le\min\bigl(N,\,1+a(\mu-1)\bigr)\,\nu(\mathcal F)$.

*Proof.* The left inequality: a disjoint subfamily splits by signature. On the right, $\nu_\sigma\le\nu(\mathcal F)$ for each of the $N$ classes. For the second term, let $P_\sigma$ be a maximum packing of $\mathcal F_\sigma$ and $P=\bigsqcup_\sigma P_\sigma$. Each vertex $x$ lies in at most one member of each $P_\sigma$, so in at most $\mu_x\le\mu$ members of $P$. Choose greedily: take any $A\in P$ and discard every member of $P$ that meets $A$. Each $x\in A$ lies in at most $\mu-1$ members other than $A$, so at most $1+|A|(\mu-1)\le1+a(\mu-1)$ members are discarded. The chosen members are pairwise disjoint, so $\nu(\mathcal F)\ge|P|/(1+a(\mu-1))$. ∎

**Theorem.** $\tau(\mathcal F)\le\sum_\sigma w_\sigma\nu_\sigma\le w^*\min\bigl(N,\,1+a(\mu-1)\bigr)\,\nu(\mathcal F)$.

*Proof.* SIGFOLD 2.3 gives $\tau(\mathcal F)\le\sum_{\sigma,O}k_{\sigma,O}w_{\sigma,O}$ with $\sum_Ok_{\sigma,O}\le\sum_O\nu(\mathcal F_{\sigma,O})\le\nu_\sigma$, since atoms in different orbits are disjoint. Then apply the Lemma. ∎

**Bounding $\mu$ (uses only (T1), through $\Delta$).** The signature of an atom is determined by its vertex set (one fixed witness per edge). Atoms are connected (SIGFOLD §1). So $\mu_x$ is at most the number of connected vertex sets of size $\le a$ containing $x$. In a graph of maximum degree $\Delta$ this is at most $\sum_{j=1}^{a}(e\Delta)^{j}$. Order the neighbours of every vertex. A connected $j$-set through $x$ has a breadth-first spanning tree from $x$, and that tree determines the set. The tree embeds injectively as a $j$-vertex subtree at the root of the infinite rooted tree in which every node has $\Delta$ ordered children. There are $\frac{1}{(\Delta-1)j+1}\binom{\Delta j}{j}\le(e\Delta)^j$ such subtrees (Fuss–Catalan). So $\mu$ is bounded by a function of $\Delta$ and $a$ alone, independent of $m$ and of $N$.

**Consequence.** With $\Delta<L=\lceil m^{1/8}\rceil$ (T1), $\tau_{\rm nhp}=o(m)$ follows whenever
$$w^*\,\min\bigl(N,\ 1+a(\mu-1)\bigr)\,\nu_{\rm nhp}=o(m),$$
for example when $\mu=1$ and $w^*\nu_{\rm nhp}=o(m)$, or when $a=O(1)$ and $w^*L^{a}\nu_{\rm nhp}=o(m)$. Combined with BARRIER's label-class bound $\nu_{\rm nhp}\le9r^2(T_4+2\Delta+2(T_3-1))$ for families whose atoms contain an induced $P_3$ of record edges (SIGFOLD §5), the global $N$ drops out completely.

The two terms in the minimum are incomparable. On EP $[1,28]$ (§3), $\mu=2$ and $a=10$, so the local term is $11$ while $N=2$.

**Lean status.** `ErdosSwarm/Erdos530LocalMultiplicity.lean` Lean-checks the Lemma's right-hand bound for packings $P_\sigma$, the Theorem with $4\max_\sigma\lceil B_\sigma/g_\sigma\rceil$ in place of $w^*$, and that at most $\sum_{j<a}\Delta^{2j}$ connected sets of size $\le a$ contain a given vertex (weaker than the count above); the exact window counts $w_\sigma$ and the $(e\Delta)^j$ count are not Lean-checked.

## 3. Exact computations [exact computation]

`sigfold2.py` imports `sigfold.py` (and through it `ep.py`, `density.py`, `reach_fastrefine.py`, `census.py`), `induced.py` and `ep2.py` unchanged. For each row it builds the terminal output or host as SIGFOLD does. It splits the atoms by signature and computes $N$, $\mu$ and $a$. It computes exact $\nu$, $\tau$ and every $\nu_\sigma$ by MILP (`ep.solve_pack_cover`), and runs SIGFOLD's cover with all its assertions. It then asserts
$$\tau\le|\text{cover}|\le\textstyle\sum_\sigma w_\sigma\nu_\sigma\le w^*\sum_\sigma\nu_\sigma,\qquad \nu\le\sum_\sigma\nu_\sigma\le(1+a(\mu-1))\nu,$$
and on the DENSITY rows $N=$ number of pools and $\mu=1$.

| row | U | Δ | atoms | a | N | μ | ν | τ | Σν_σ | w* | Σw_σν_σ | w*(1+a(μ−1))ν | N w* ν |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| DENSITY L=6, 1 pool | 216 | 5 | 36 | 6 | 1 | 1 | 36 | 36 | 36 | 5 | 180 | 180 | 180 |
| DENSITY L=6, 2 pools | 432 | 5 | 72 | 6 | 2 | 1 | 72 | 72 | 72 | 5 | 360 | 360 | 720 |
| DENSITY L=6, 3 pools | 648 | 5 | 108 | 6 | 3 | 1 | 108 | 108 | 108 | 5 | 540 | 540 | 1620 |
| DENSITY L=6, 4 pools | 864 | 5 | 144 | 6 | 4 | 1 | 144 | 144 | 144 | 5 | 720 | 720 | 2880 |
| DENSITY L=7, 1 pool | 294 | 5 | 49 | 6 | 1 | 1 | 49 | 49 | 49 | 5 | 245 | 245 | 245 |
| DENSITY L=7, 2 pools | 588 | 5 | 98 | 6 | 2 | 1 | 98 | 98 | 98 | 5 | 490 | 490 | 980 |
| EP [1,19], cap 14, all odd-K₄ | 19 | 6 | 60 | 12 | 1 | 1 | 1 | 3 | 1 | 10 | 10 | 10 | 10 |
| EP [1,28], cap 10, all odd-K₄ | 28 | 6 | 320 | 10 | 2 | 2 | 2 | 4 | 3 | 16 | 48 | 352 | 64 |
| EP2 M(3,3), family | 161 | 4 | 7 | 119 | 1 | 1 | 1 | 1 | 1 | 20 | 20 | 20 | 20 |
| EP2 M(5,5), family | 487 | 4 | 170 | 262 | 1 | 1 | 1 | 2 | 1 | 46 | 46 | 46 | 46 |

The DENSITY rows show $N$ growing with the pool count while $\Sigma w_\sigma\nu_\sigma=5\nu$ stays put, and the gap between $Nw^*\nu$ and the local bound grows linearly in $k$. The EP and EP2 rows are the hosts of SIGFOLD §3. They are not known to be terminal (MOBTERM realizes EP2's hosts as components for $k\le7$). On these hosts the local term is no better than $N$. EP $[1,28]$ is the only row with $\mu>1$: its two signature classes overlap, and $\Sigma\nu_\sigma=3>\nu=2$.

## 4. What is still [open]

- **$w^*$.** ORBIT_WINDOW gives a last-refinement output with $N=\mu=\nu=1$ and $w^*=\Theta(m)$. Whether a full chain from $[M]$ reaches it is P8h ([ORBIT_REACH](ORBIT_REACH.md) §3). A bound $w^*=o(m/\nu_{\rm nhp})$ on full-chain outputs would close the $\mu=1$ case.
- **$a\mu$ on terminal graphs.** No terminal host is known with $\mu\ge2$, i.e. with atoms of distinct signatures sharing a vertex. A terminal host with $\Theta(m^{c})$ such overlaps, each atom with a large window, is the remaining route to a sum $\sum_\sigma w_\sigma\nu_\sigma$ that is not $o(m)$. DENSITY-type layouts cannot give one, since there $\mu=1$ and $w^*\le6$. *(Update, P8j: [SIGFOLD3](SIGFOLD3.md) gives terminal hosts with $\mu=2$, in fact $\mu=h$ for any fixed $h$, from DENSITY's fixed-graph layout of $h$ five-wheels glued at a rim vertex. There $\sum_\sigma w_\sigma\nu_\sigma=O(m^{3/4})$.)*
- **The construction asked for in P8i** ($\Theta(m^{c})$ disjoint atoms of distinct signatures, each with a large orbit window) is not given here. §1 gives the distinct signatures with $w^*\le6$, and ORBIT_WINDOW gives the large window with $N=1$. Combining them needs ORBIT_WINDOW's middle-pair matching once per pool, and that host's reachability is exactly P8h.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold2.py > /tmp/erdos530-sigfold2.log
cmp sigfold2.log /tmp/erdos530-sigfold2.log
```

The full run took 9.9 s wall time and 189,032 KiB peak RSS (GNU time) on the shared machine.
