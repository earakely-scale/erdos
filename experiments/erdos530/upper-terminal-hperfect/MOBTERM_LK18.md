# MOBTERM_LK18: on the MOBTERM_LK hosts, admissible edges cannot realise an L = 10 terminal graph on the k = 11 Möbius core

Erdős #530, BOUND P9bc (t-aa8e0ff9ca). This note answers [MOBTERM_LK15 §4](MOBTERM_LK15.md) item 1 [open] by route (a), for the host family of [MOBTERM_LK §1](MOBTERM_LK.md). Setting and notation are those of LK15: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$, $D=191$), $G[X]$ its 2,583 designated edges, $L=10$, $T_1=10$, $T_4=1600$. A pair is *loaded* in a graph $H$ on $X$ if it lies in $\ge T_4$ additive four-sets on $X$ that contain no $H$-edge. [Script](mobterm_lk18.py) · [Run log](mobterm_lk18.log) · [Certificate](mobterm_lk18_cert.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (route a).**
1. On a MOBTERM_LK host with core $X$, every edge a `refine` run can ever add inside $X$ is either a $G[X]$ edge or a heavy pair, one of LK15's 5,490. The non-$G[X]$ heavy pairs are rule-4 "No" queries. **[paper proof, §1]**
2. No graph $H$ with $G[X]\subseteq H\subseteq G[X]\cup\{\text{heavy pairs}\}$ has $\Delta(H)\le9$ and no loaded pair. **[exact computation: LP infeasibility, with an integer Farkas certificate checked exactly, §2–3]**
3. Hence no $L=10$ run on such a host ends with $X\subseteq U$. LK15's $H$, built mostly from 2,084 non-heavy pairs, cannot be realised there. **[paper proof from 1–2]**

## 1. Admissible edges on X [paper proof]

The host $C$ is $X$, the pads, the eight recorded sites $I$ and the dummy, placed as in MOBTERM_LK §1. We use the separation facts of MOBTERM_LK §2–3 (which need its condition $4H<A$):

- (S1) A four-set through a pad site contains that pad's whole designated pair. A four-set with two core sites and one complete pad matches the pad's small sum or length. [LK §2]
- (S2) No four-set has exactly one recorded site. A four-set with exactly two recorded sites has them as an intended pair, and its other two sites match that pair's small invariant (sum 0 or 5, length 1 or $D$). [LK §3, items 2–3]
- (S3) The dummy lies in no four-set. [LK §3]

Call a pair of $X$ *keyed* if it has sum 0 or 5 or length 1 or $D$ (`mobterm.relation`). Part K checks that the keyed pairs of $X$ are exactly the 2,583 edges of $G[X]$ **[exact computation]**.

Edge insertions in `reach_fastrefine.refine` (folder `upper-marginal-sharp/terminal/`) happen in four places. Take $a,b\in X$:

- **`4yes`** (l. 159–163). Here $P\subseteq I$ is recorded, and $\{a,b\}$ is the complement of an active four-set through $P$. By (S2), $\{a,b\}$ is keyed.
- **`3yes`** (l. 148–153). The edge $\{a,b\}=t\setminus\{v\}$ comes from a stored triple $t\ni v$ with $v\in I$. Triples are only stored by rule 5 "Yes" (l. 167–173, `add_triple`) as $t=Q\setminus\{v'\}$, with $v'\in I$ recorded and $Q$ an active four-set. So $Q=\{v',v,a,b\}$ has two recorded sites. By (S2), $\{a,b\}$ is keyed.
- **`2no`** (l. 139–146). Here $\{a,b\}$ lies in $\ge T_2$ stored triples $\{a,b,c\}=Q\setminus\{v'\}$ with $v'\in I$. By (S2), $Q$ has a second recorded site, which must be $c$, so again $\{a,b\}$ is keyed.
- **`4no`** (l. 157–165). The query needs the live four-set count of $\{a,b\}$ in $C$ to be $\ge T_4$. For a non-keyed pair, (S1)–(S3) put every four-set of $C$ through it inside $X$. Live counts never increase (`kill` only decrements). So $\{a,b\}$ has $\ge T_4$ four-sets on $X$ at the start, which makes it heavy (LK15 §1).

So every edge ever inserted inside $X$ is in $G[X]\cup\{\text{heavy pairs}\}$. In particular, the 2,084 non-heavy pairs of LK15's $H$ never appear.

**Terminal consequence.** Suppose a run ends with $X\subseteq U$. No site of $X$ was removed, so the edges inside $X$ were never deleted. They form a graph $H$ with $G[X]\subseteq H\subseteq G[X]\cup\{\text{heavy}\}$, where $G[X]\subseteq H$ because each class is inserted by its recorded pair. Rule 1 is ineligible at the end, so $\Delta(H)\le9$. A four-set inside $X$ is killed only by an edge inside it (`add_edge`), by a removal of one of its sites, or by a stored triple contained in it. The last option is impossible here, since every stored triple contains a recorded site. So the live count of each pair of $X$ is its $H$-edge-free load on $X$. Rule 4 is ineligible at the end, so $H$ has no loaded pair. Claim 2 excludes such an $H$. **[paper proof]**

## 2. The covering system (Part A) [exact computation + paper proof]

We use LK8's pool: the 6,226,269 $G[X]$-edge-free four-sets on $X$ through the heavy pairs. Of the 5,490 heavy pairs, 611 are in $G[X]$, which leaves $V=4{,}879$ admissible extra edges. After $G[X]$, 4,639 heavy pairs are loaded, with total excess $\sum_p ex(p)=729{,}150$, where $ex(p)=\text{load}(p)-1599$.

Let $c(p,e)$ be the number of pool four-sets containing both $p$ and $e$. Take an admissible $H=G[X]\cup S$ with no loaded pair and $\Delta\le9$, and let $x=1_S$. Then:

- **(Cover)** For each loaded $p$, $\sum_e A_{pe}x_e\ge ex(p)$, where $A_{pp}=ex(p)$ and $A_{pe}=\min(c(p,e),ex(p))$ for $e\ne p$. If $p\in S$ the diagonal term suffices. Otherwise at least $ex(p)$ pool four-sets through $p$ contain an $S$-edge, and that number is $\le\sum_{e\in S}c(p,e)$. If some $e\in S$ has $c(p,e)\ge ex(p)$, its capped term already gives $ex(p)$.
- **(Degree)** For each site $v$, $\sum_{e\ni v}x_e\le 9-\deg_{G}(v)$. The capacities lie in $[5,7]$.

The matrix has $4{,}639\times4{,}879$ entries, 4,485,689 of them nonzero. It is built in int64 from `mobterm_lk15.build_pool` (that is, `mobterm_lk8.edge_free_pool`).

## 3. Infeasibility certificate (Part C) [exact computation]

Take integers $y_p\ge0$ for rows and $z_v\ge0$ for sites. For every $x\in[0,1]^V$ satisfying (Cover) and (Degree),
$$\textstyle\sum_p y_p\,ex(p)-\sum_v z_v\,\mathrm{cap}(v)\;\le\;\sum_e x_e\big((A^\top y)_e-z_a-z_b\big)\;\le\;\sum_e\max\big(0,(A^\top y)_e-z_a-z_b\big).$$
The file `mobterm_lk18_cert.txt` gives 325 row multipliers and 236 site multipliers, at scale 1000. Part C recomputes everything in exact integers:

- $\sum y\cdot ex=3{,}417{,}613$
- $\sum z\cdot\mathrm{cap}=2{,}816{,}176$
- the positive part is $463{,}865$
- the margin is $137{,}572>0$

The inequality fails, so even the LP relaxation is infeasible. The certificate was produced by SciPy/HiGHS from the dual LP, maximising $ex\cdot y-\mathrm{cap}\cdot z-\sum u$ with $0\le y\le1$ (optimum 144.839), and then rounded. To regenerate it, run with `MOBTERM_LK18_SOLVE=1`. The check itself never trusts solver status.

A supporting heuristic, not in the log: LK15's lazy greedy restricted to heavy candidates stops at cap 9 with 703 pairs still loaded, after 1,196 edges.

## 4. What this leaves [open]

- **Other hosts.** The argument needs every four-set of $C$ through a non-keyed $X$-pair to lie inside $X$ (S1–S3). A host with further sites forming four-sets with non-keyed $X$-pairs could make more pairs eligible for rule 4, and could kill $X$-four-sets by removal or by triples. Whether such a host realises LK15's $H$ or any admissible $H$ is **[open]**.
- **Other levels or cores.** The minimum $\Delta$ (or the minimum max-load) reachable with admissible edges at $L=10$ is not computed here. The LP is infeasible already at $\Delta\le9$. Nothing is claimed for larger caps. **[open]**
- **Update.** [MOBTERM_LK38](MOBTERM_LK38.md) gives the exact minimum $\Delta^*=15$ over admissible edge sets with no loaded pair at $T_4=1600$. Reachability remains separate.
- **Out of scope:** ν/τ/τ* of the $L=11$ host (P9aw–P9bb), following the failed run (P9ba), and $L=11$ minimality (P9au).

No Lean changes. Imported modules (`mobterm`, `mobterm_lk15` and its imports) are unchanged.

## Reproduce

From this folder, with NumPy installed (SciPy is only needed for `MOBTERM_LK18_SOLVE=1`):

```sh
python3 -IB mobterm_lk18.py > /tmp/mobterm_lk18.log
cmp /tmp/mobterm_lk18.log mobterm_lk18.log
```

The run takes about 1 min (59 s measured; 124 s with the solve) at 1.6 GB peak RSS. Time and RSS go to stderr, and the run ends with `ALL CHECKS PASSED`.
