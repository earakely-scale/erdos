# MOBTERM_TAU8 — a deletion lemma reduces Lemma M°° to one small class; (M) holds at k = 9 (Erdős #530, BOUND P9al, t-71da94211a)

Follow-up to [MOBTERM_TAU7.md §4](MOBTERM_TAU7.md). [Script](mobterm_tau8.py) · [Log](mobterm_tau8.log)

Labels: **[paper proof]**, **[exact computation]**, **[sampled computation]**, **[open]**.

**Answer: option (c), a sharp reduction. It also settles k = 9 completely.**
- §1 proves a deletion lemma, **Lemma R** [paper proof]. It derives (M) at $k$ from (M) at $k-2j$ whenever deleting $j$ mirror pairs of rows and $2j$ columns leaves at most $k-2j-2$ sites.
- §2 shows that, after Lemma F and the $j=1$ case of Lemma R, the only sets left are those in one small class $Q_k$ [paper proof]: exactly one site on each mirror pair, $m-1$ sites on the middle row, and (C).
- §3 searches $Q_9$ exhaustively. It has 93,280 orbits. Lemma R settles 90,208 of them, and the exact partial-frame search of MOBTERM_TAU7 settles the remaining 3,072, each witness replayed [exact computation].

So **Lemma M°° holds at $k=9$, and (M), i.e. $\tau_{\rm nhp}(M(9,9))\ge 8$, holds** [paper proof + exact computation]. For $k\ge11$, Lemma M°° is reduced to the sets of $Q_k$ that Lemma R does not settle (§4) [open].

Notation as in MOBTERM_TAU6/7:
- $H=M(k,k)=$ `ep2.mobius(k,k)`, with sites $(r,c)$, $0\le r,c<k$;
- $m=(k-1)/2$ is the middle row, and the mirror pairs are $\{r,k-1-r\}$ for $r<m$;
- (M) at $k$ means that every set $T$ of $k-2$ sites leaves an odd-face $K_4$ subdivision in $H-T$.

Since deleting more sites only makes this harder, (M) at $k$ also covers every $T$ with at most $k-2$ sites.

## 1. Lemma R: deleting mirror pairs and columns [paper proof; every case used is checked]

Fix $j\ge1$ with $k-2j\ge3$. Let $R_d$ be a union of $j$ mirror pairs of rows, and let $C_d$ be any $2j$ columns. Put $k'=k-2j$. Let the kept rows $\rho_0<\dots<\rho_{k'-1}$ and the kept columns $\gamma_0<\dots<\gamma_{k'-1}$ be listed in order. Since $R_d$ is closed under $r\mapsto k-1-r$, we have $\rho_{k'-1-i}=k-1-\rho_i$.

**Lemma R.** $H$ contains a subdivision $\Sigma$ of $M(k',k')$. Its branch vertex for the site $(i,a)$ is $(\rho_i,\gamma_a)$, and its paths are as follows:
- a row edge $(i,a)(i,a+1)$ becomes the row-$\rho_i$ segment from column $\gamma_a$ to column $\gamma_{a+1}$;
- a column edge $(i,a)(i+1,a)$ becomes the column-$\gamma_a$ segment from row $\rho_i$ to row $\rho_{i+1}$;
- the closure edge $(i,k'-1)(k'-1-i,0)$ becomes: row $\rho_i$ from $\gamma_{k'-1}$ to $k-1$, the closure edge $(\rho_i,k-1)(k-1-\rho_i,0)$, then row $k-1-\rho_i$ from $0$ to $\gamma_0$.

In particular:
- these paths are internally disjoint;
- every path interior lies in (kept rows × $C_d$) ∪ ($R_d$ × kept columns), so no vertex of $R_d\times C_d$ is used;
- a path carries exactly one closure edge of $H$ iff its small edge is a closure edge.

*Proof.* The interiors of the row-edge paths are the deleted columns strictly between $\gamma_a$ and $\gamma_{a+1}$, on row $\rho_i$. The interiors of the closure paths are the deleted columns after $\gamma_{k'-1}$ on row $\rho_i$, and the deleted columns before $\gamma_0$ on row $k-1-\rho_i$. Each pair (kept row, deleted column) occurs in exactly one of these, since row $k-1-\rho_i$ is the kept row $\rho_{k'-1-i}$. The interiors of the column paths are deleted rows on kept columns. Together these give the claims. ∎

**Corollary (the deletion step).** Let $T$ be a set of sites. Map each site to the small graph as follows:
- a site at a branch vertex maps to that vertex;
- a site inside a path of $\Sigma$ maps to one endpoint of that small edge;
- a site on no path of $\Sigma$ (for instance on $R_d\times C_d$) is dropped.

Call the image $T'$. If $|T'|\le k'-2$ and (M) holds at $k'$, then $H-T$ has an odd-face $K_4$ subdivision.

*Proof.* (M) at $k'$ gives an odd-face $K_4$ subdivision $K'$ in $M(k',k')-T'$. Replace each small edge of $K'$ by its path in $\Sigma$, and call the result $K$. Then $K$ is a $K_4$ subdivision in $H$, and it avoids $T$: a site inside the path of a small edge $uv$ forces $u$ or $v$ into $T'$, so $K'$ does not use $uv$. Both $H$ and $M(k',k')$ are a bipartite grid plus closure edges that join vertices of the same colour, since $(r,k-1)$ and $(k-1-r,0)$ have $r+c$ of equal parity. So a cycle is odd iff it uses an odd number of closure edges, and lifting keeps that number. Hence every face of $K$ is odd. ∎

`check_build` asserts every claim of Lemma R for all $(R_d,C_d)$ with $j\le2$ at $k=7,9$ and $j\le3$ at $k=11$. That is **9,263 subdivisions**:
- each path is a path of $H$;
- the paths are internally disjoint;
- the closure-edge counts are kept;
- $R_d\times C_d$ is unused.

`image` picks a smallest $T'$ exactly, over all endpoint choices. The corollary is also checked by **actually lifting witnesses**. The script finds an odd-face $K_4$ in $M(k',k')-T'$ by the partial-frame search, lifts it, and verifies it in $H$ with `ep2.verify_k4`, avoiding $T$. It does this for all 600 reduced orbits at $k=7$ and for a seeded sample of 300 of the 90,208 at $k=9$ [exact computation]. The lemma itself is the paper proof above.

**Lean (P9cr):** the lifting step and Lemma R, for all odd $k,k'$, are Lean-checked in [`ErdosSwarm/Erdos530MobiusLift.lean`](../../../ErdosSwarm/Erdos530MobiusLift.lean); (M) itself is not.

## 2. What Lemma F and Lemma R (j = 1) leave: the class Q_k [paper proof]

Let $|T|=k-2=2m-1$.
- If $T$ fails (R) or (C) of MOBTERM_TAU7 §1, then Lemma F applies to an ${\rm Aut}$-image of $T$, and that settles it (MOBTERM_TAU6 §2, TAU7 Lemma 1).
- If some mirror pair $R_d$ carries two sites of $T$, take $j=1$ and let $C_d$ be the columns of those two sites, padded to 2 columns. Both sites lie on $R_d\times C_d$ and are dropped. The other sites map injectively or merge, so $|T'|\le k-4=k'-2$, and Lemma R reduces $T$ to (M) at $k-2$.

Otherwise, (R) gives every one of the $m$ mirror pairs exactly one site, and the remaining $m-1$ sites lie on the middle row. Together with (C), this is the class
$$Q_k=\{T:\ |T\cap(\text{rows } r,k-1-r)|=1\ (r<m),\ |T\cap \text{row } m|=m-1,\ \text{(C)}\}.$$

**Theorem.** If (M) holds at $k-2$ and at $k-4$, and every $T\in Q_k$ has an odd-face $K_4$ in $H-T$, then (M) holds at $k$.

Lemma G never applies on $Q_k$, because it needs the middle row free. The log confirms 0 orbits for G at $k=7,9$.

## 3. k = 7 and k = 9 exhaustively [exact computation]

`class_Q` enumerates $Q_k$ and lists its ${\rm Aut}(H)$-orbits; every orbit has size $2k$. It applies Lemma R with $j\le2$, trying every $(R_d,C_d)$ with an exact smallest image. Every orbit that Lemma R leaves goes to `mobterm_tau7.solve`, used unchanged: the exact partial-frame search with `ep2.verify_k4`, a $T$-avoidance assertion, and a replay under all $2k$ automorphisms (`mobterm_tau7.replay`).

| $k$ | $\lvert Q_k\rvert$ | orbits | Lemma G | Lemma R, $j=1$ | Lemma R, $j=2$ | left → partial frames | frame tiers (2,2) / (3,2) | max search nodes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 12,768 | 912 | 0 | 600 (→ k′=5) | 0 | 312, all settled | 222 / 90 | 13,638 |
| 9 | 1,679,040 | 93,280 | 0 | 90,208 (→ k′=7) | 0 | 3,072, all settled | 2,392 / 680 | 162,858 |

The split by the number of $T$-sites on the frame is in the log.

**Consequence for k = 9 [paper proof + exact computation].** (M) holds at $k=7$ (MOBTERM_TAU7, every set) and at $k=5$, and every set of $Q_9$ has a verified witness. So by §2, **(M) holds at $k=9$**: every set of 7 sites of $M(9,9)$ leaves an odd-face $K_4$ subdivision, and $\tau_{\rm nhp}(M(9,9))\ge8$. This replaces the 100-set sample of MOBTERM_TAU7 §3 with a complete argument. It also re-derives the $k=7$ case through a different route.

## 4. What is left [open]

**Update (P9bk) [paper proof].** [MOBTERM_TAU9](MOBTERM_TAU9.md) settles Lemma M°°° and (M) for all odd $k\ge3$. For $k\ge11$ every $T\in Q_k$ admits Lemma R with $j=1$ by merging two nearby middle hits. Detours give the small cases, including all 3,072 remaining orbits at $k=9$ [exact computation as a check].

> **Lemma M°°° [open].** Let $k\ge11$ be odd, and let $T\in Q_k$ (one site on each mirror pair, $m-1$ sites on the middle row, (C)) be such that no $(R_d,C_d)$ of Lemma R has an image with $|T'|\le k-2j-2$. Then $H-T$ contains an odd-face $K_4$ subdivision.

By §2 and induction from $k=9$, Lemma M°°° for all $k\ge11$ implies (M), and hence $\tau_{\rm nhp}\ge k-1$, on the square host for every odd $k$.

Remarks:
- $Q_{11}$ has at most $C(11,4)\cdot22^5\approx1.7\cdot10^9$ sets before (C), so an exhaustive $k=11$ run needs an orbit-wise enumerator. It is not done here.
- At $k=7,9$, Lemma R with $j=2$ settled nothing beyond $j=1$.
- At $k=9$, every orbit that Lemma R left was settled in tiers (2,2) and (3,2), never (2,3) or (3,3). So a paper proof of Lemma M°°° may only need two columns of a frame.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau8.py > mobterm_tau8.log      # about 9 min wall (8:45 measured) on 3 worker processes; deterministic (Pool.map keeps order, seeded sample); timings on stderr
cmp mobterm_tau8.log <(python3 -B mobterm_tau8.py 2>/dev/null)   # two runs byte-identical
```
It imports `ep2.py` and `mobterm_tau7.py` unchanged (and through them `mobterm_tau3.py` and `mobterm_tau6.py`). The script refuses to run without assertions. No Lean changes.
