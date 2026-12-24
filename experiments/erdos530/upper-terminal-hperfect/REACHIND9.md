# REACHIND9: the load bounds (G0)–(G3) for INDUCED_TERM's $7^i$ pad layouts on general cores (Erdős #530, BOUND P5m, t-9b3d27cc30)

This takes up the last [open] line of [REACHIND6.md §4](REACHIND6.md): the load hypotheses (G0), (G1), (Grec), (G2), (G3) of [REACHIND2.md](REACHIND2.md) §3's lemma on general cores. Notation is REACHIND2 §1 and REACHIND4 §1. The refiner is the accepted `reach_fastrefine.refine`, unchanged. [Script](reachind9.py) · [Log](reachind9.log)

(Named REACHIND9 because REACHIND7 is P5k's note and REACHIND8 is taken by the pending P5l.)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a) for the `induced_term.build` layout; (c), a sharp reduction, for `reachind.active_layout`.**
- **Theorem 1 [paper proof], build layout (the idle case).** Take any core $X$ meeting REACHIND6's (Hb), with labels and layout threshold $T_4^{\rm lay}$ as built by `induced_term.build`. Run it at the ordinary table of level $\ell$. Four explicit inequalities in $n,R,\Delta,K,x_c,\mathrm{single}_c,T_4^{\rm lay},\ell$ then give $Q=\varnothing$, (Grec), (G2) and (G3). (G0) is vacuous and (G1) is $\Delta<\ell$. The only stray terms are bounded on paper: $\sigma_P\le\max(3(2K-1),60)$ and $\sigma_V\le3\binom{2K}{3}+24N+48$, where $N$ is the number of pads. This uses the Sidon property of the Erdős–Turán pad centres.
- **Theorem 2 [paper proof] + reduction, active layout.** If $T_4^{\rm lay}=\ell^2$, the layout itself gives $Q$ = all labels, down-closure and (G0). (Grec) is $3(2K-1)<\ell^2$. All strays with a recorded site are dead after the queries. So $P^*=\max(2,R-2)+\sigma^{\rm P}_P$ and $V^*=\lfloor(n-1)(R-2)/3\rfloor+\sigma^{\rm P}_V$ **exactly**. Here $\sigma^{\rm P}$ counts strays inside $X\cup P$. Under (C3-act) these are exactly the solutions of $e_1+e_2-e_3-e_4=\pm1$ in the Erdős–Turán index set with a matching residual. **[open]** A paper bound on that count that beats $\ell^3$.
- **Combined [paper proof].** Theorem 1 with REACHIND4's corollary and REACHIND6: REACHIND2's lemma holds for every 7^i host built by `induced_term.build` whose core meets (Hb), (C3) and (I1)–(I4). In that case (S1\*) holds vacuously ($Q=\varnothing$). Theorem 2 with REACHIND4/6 gives the active case as soon as the two $\sigma^{\rm P}$ inequalities hold. Down-closure there is automatic.
- **[exact computation]** `reachind9.py` evaluates every condition from the parameters alone, then runs REACHIND2's `check_row` unchanged on its four rows. The measured $P^*$, $V^*$ and stray loads lie below the paper bounds. On the active rows they equal Theorem 2's formula, with $\sigma^{\rm P}=0$. It also checks Theorem 1's conditions on all 89 REACHIND6 sweep cores. They all hold, with largest $P^*_{\rm bd}=1{,}651<2{,}401$ and $V^*_{\rm bd}=78{,}329<117{,}649$.

## 1. Which labels are queried [paper proof]

Both layouts give label $c$ exactly $m_c=\max(0,T_4^{\rm lay}-\mathrm{single}_c)$ pads (`induced_term.build` l. 43–44, `reachind.active_layout` l. 42–43). With $\mu_c=x_c-\mathrm{single}_c$ this gives

$$D_c=x_c+m_c=\max\bigl(x_c,\ T_4^{\rm lay}+\mu_c\bigr),\qquad \mathrm{single}_c+m_c=\max(\mathrm{single}_c,T_4^{\rm lay}).$$

**Lemma 1.**
- (Q-act) If $T_4^{\rm lay}\ge\ell^2$, then $Q$ = all labels. $Q$ is down-closed, and (G0) holds, because $\mathrm{single}_c+m_c\ge T_4^{\rm lay}\ge\ell^2$.
- (Q-idle) If **(I1)** $\max_c\max(x_c,T_4^{\rm lay}+\mu_c)<\ell^2$, then $Q=\varnothing$. (G0) is vacuous and (S1\*) is vacuous.

`make_row` uses $T_4^{\rm lay}=\ell^2=676$ for the active rows and $T_4^{\rm lay}=784<2401=49^2$ (the final table at $L=7$) for the published rows. So both layouts land in one of the two cases, never in a mixed $Q$. In particular REACHIND4's down-closure requirement never bites for these layouts.

## 2. Where strays live [paper proof]

Assume (H) and (Z-free) (REACHIND4 §1; (Z-free) holds under (Hb)/(Ha) by REACHIND6). Every site has a coefficient $\kappa$ (REACHIND4 §1). Sites of $X\cup P$ have $\kappa=0$; the sites of $\mathrm{rec}(c_i)$ have $\kappa=\pm i$. Under (H) the coefficient balance of every four-set vanishes.

**Lemma 2 (localisation).** Let $r(W)$ be the number of recorded sites of a four-set $W\not\ni\delta$.
- $r=0$: $W\subset X\cup P$.
- $r=1$: impossible, since a single nonzero coefficient cannot balance.
- $r=2$: the two coefficients cancel, so they have the same index $i$, and the sites are $\mathrm{rec}(c_i)$, the only sites of index $i$. For a sum label they lie on one side, since splitting them gives balance $\pm2i$, and the other two sites have sum $s_i$. For a length label they are split, and the other two sites have length $d_i$. In both cases the other two sites are a completion by (Z-free), so $W$ is normal (N1).
- $r\ge3$: $W$ is stray, since (N1) has exactly 2 recorded sites and (N2), (N3) have none.

So every stray is an **R-stray** ($r\ge3$) or a **P-stray** ($W\subset X\cup P$, $W\cap P\neq\varnothing$, not (N2)). $\square$

**Lemma 3 (recorded-site loads).**
- (i) Let $u$ be a recorded site and $\{u,v\}\ne\mathrm{rec}(c)$ for every $c$. Every four-set through $\{u,v\}$ contains a recorded site $w\notin\{u,v\}$:
  - if $v\in X\cup P$, by $r\ne1$;
  - if $v$ is recorded with another index, by the $r=2$ case.

  The fourth site is fixed by $w$ and by one of 3 partitions. So the initial load is $\le3(2K-1)$.
- (ii) $\mathrm{rec}(c)$ has load $\le D_c+3(2K-2)$: the $r=2$ four-sets are exactly the $D_c$ (N1) ones, and the rest contain one of the other $2K-2$ recorded sites.
- (iii) No R-stray passes through a pair inside $X\cup P$, because its other two sites cannot hold 3 recorded sites.
- (iv) At most $3\binom{2K}{3}$ R-strays pass through one vertex: choose the other recorded sites, then the partition.

Hence **(Grec) holds if (I2): $3(2K-1)<\ell^2$ and $D_c+3(2K-2)<\ell^2$ for every $c\notin Q$**. $\square$

## 3. Theorem 1: the build layout [paper proof]

In `induced_term.build` the pad centres are $\beta k$, with $\beta=B_0=4(\max X+V)+1$ and $k$ running over the first $N$ elements $E$ of the Erdős–Turán set. $E$ is a Sidon (B₂) set. The sites are core $x$, P+ $=\beta k+a$ and P− $=-\beta k+s$, as in REACHIND6 §1. Every residual ($x$, $a\in\{0\}\cup$lengths, or $s$) lies in $[lo,hi]$, where $lo=\min(\min X,0)$ and $hi=\max(\max X,V)$.

**(C3)** $\beta>2(hi-lo)$. This is automatic under $X\ge0$, because then $hi-lo\le\max X+V$. That covers every published and sweep core.

**Lemma 4 (P-strays, build).** Under (Z-free) and (C3), write a four-set of $X\cup P$ as $y_1+y_2-y_3-y_4=0$. Its signed centre sum is $\kappa$ and its residual sum is $\rho$, so $\beta\kappa=-\rho$ with $|\rho|\le2(hi-lo)<\beta$, which forces $\kappa=0$. Let $t$ be the number of pad sites.
- $t=1$: $\kappa=\pm k\ne0$. Impossible.
- $t=2$: $k_1=k_2$, so both sites lie in one pad, because each pad has its own centre. The case $\kappa=0$ means a sum pad on one side or a length pad split. The other two core sites then have the pad's sum or length, so they are a completion by (Z-free) and $W$ is (N2).
- $t=3$ (one core site): a relation $k_3=k_1+k_2$ in $E$ ($k_1=k_2$ allowed).
  - By Sidon each $k_3$ has at most one representation, so there are $\le N$ relations.
  - A given $k$ lies in $\le2$ of them: at most one as the sum, and at most one as a summand, because the differences $k_3-k_2=k$ are unique.
  - Per relation there are $\le2^3$ site choices and 3 partitions, and the core site is then fixed by $\rho=0$. That makes $\le24$ four-sets.
- $t=4$ (no core site): $\kappa=0$ with sign pattern (2,2) or (3,1).
  - **(2,2):** $k_1+k_2=k_3+k_4$ forces $\{k_1,k_2\}=\{k_3,k_4\}$ (Sidon). Four sites cannot share a centre. So two pads each contribute both sites with opposite signs: a sum pad on one side, a length pad split. Two sum pads on opposite sides give $s_A=s_B$. Two split length pads give $d_A=d_B$. Both are the same label, so the four-set is (N2). A mixed pair cannot fit two sites per side.
  - **(3,1):** $k_4=k_1+k_2+k_3$. A given $k$ lies in $\le2N$ relations: as $k_4$, choose $k_1$ and the rest is unique; as a summand, choose another summand and $(k_4,k_3)$ is unique by distinct differences. Two given centres lie in $\le3$ relations together.

Counting through a pair or a vertex:

| | P-strays through a pair | P-strays through a vertex |
|---|---|---|
| $t=3$ | $\le2\cdot24=48$ (the pair has a pad site) | core: $\le24N$; pad: $\le48$ |
| $t=4$ | $\le3\cdot4=12$ | pad: $\le2N\cdot8=16N$ |

So $\sigma^{\rm P}_P\le60$ and $\sigma^{\rm P}_V\le\max(24N,48+16N)\le24N+48$. A pair inside $X$ meets no P-stray, since $t\le2$ there. $\square$

**Theorem 1.** Fix a core $X$ meeting (Hb) and (C3), distinct labels with values $\ge1$, the `build` layout at $T_4^{\rm lay}$ with $N=\sum_c m_c$ pads, and (H), (S2), (S4) (scale separation, REACHIND2 §1). Run the ordinary table at level $\ell$. With $Q=\varnothing$, set

$$P_0=\max\Bigl(2,\ \max_c D_c,\ \max_{e\subset X}\bigl(R-2+\textstyle\sum_{c\in\ell(e)}(m_c+1)\bigr)\Bigr),\qquad V_0=\max\Bigl(\max_c D_c,\ \max_{z\in X}\Bigl\lfloor\tfrac{(n-1)(R-2)}3+\textstyle\sum_{e\ni z}\sum_{c\in\ell(e)}(m_c+1)\Bigr\rfloor\Bigr).$$

Suppose
- **(I1)** $\max_c\max(x_c,T_4^{\rm lay}+\mu_c)<\ell^2$; this gives $Q=\varnothing$ (Lemma 1);
- **(G1)** $\Delta<\ell$;
- **(I2)** $3(2K-1)<\ell^2$ and $\max_cD_c+3(2K-2)<\ell^2$; this gives (Grec) (Lemma 3);
- **(I3)** $P_0+\max(3(2K-1),60)<\ell^2$; this gives (G2);
- **(I4)** $V_0+3\binom{2K}3+24N+48<\ell^3$; this gives (G3).

Then REACHIND2's lemma applies: the ordinary run takes one step, queries nothing and removes nothing.

*Proof.* (G2) and (G3) follow from REACHIND2's definitions of $P^*,V^*$, using $\sigma_P\le\max(3(2K-1),60)$ and $\sigma_V\le3\binom{2K}3+24N+48$:
- R-strays through pairs: Lemma 3 (i)–(iii);
- R-strays through vertices: Lemma 3 (iv);
- P-strays: Lemma 4.

(S1\*) is vacuous for $Q=\varnothing$. $\square$

**Purely parametric corollary.** Use $m_c\le T_4^{\rm lay}$, at most two labels per pair, at most $\Delta$ labelled pairs at a vertex, $D_c\le T_4^{\rm lay}+R$, and $N\le KT_4^{\rm lay}$. For the published parameters $T_4^{\rm lay}=784$, $\ell=49$ and $K\le4$, Theorem 1 then holds for every core with $X\ge0$ and $\Delta<49$ such that
- $R<773$, and
- $(n-1)(R-2)/3+1570\,\Delta<42{,}169$.

Both INDUCED rows have $(n,R,\Delta)=(22,22,3)$ or $(20,15,3)$, far inside this region.

## 4. Theorem 2 and the reduction: the active layout [paper proof] / [open]

Here $T_4^{\rm lay}=\ell^2$, so Lemma 1 (Q-act) gives $Q$ = all labels, down-closure and (G0). Lemma 3 gives (Grec) iff $3(2K-1)<\ell^2$, since there is no $c\notin Q$. Every R-stray contains $\ge3$ recorded sites and so meets a recorded pair of $Q$, which makes it dead. So the surviving strays are exactly the P-strays. With $\mathrm{out}=\varnothing$, REACHIND2's definitions give **exactly**

$$P^*=\max(2,R-2)+\sigma^{\rm P}_P,\qquad V^*=\Bigl\lfloor\tfrac{(n-1)(R-2)}3\Bigr\rfloor+\sigma^{\rm P}_V.$$

**Lemma 5 (P-strays, active).** The centres are $\beta(h+e)$ with $\beta=149$, $e\in E$, $h=\max E$, and least gap $g$ in $E$. Assume **(C3-act)**: $hi-lo<\beta$ and $\beta g>2(hi-lo)$. Then the P-strays are exactly the four-pad sets with sign pattern (2,2) and $e_1+e_2-e_3-e_4=\kappa=\pm1$, $\rho=\mp\beta$.

*Proof.* Write $\kappa$ for the signed sum of the translated centres $h+e\in[h+1,2h]$. A nonzero $\kappa$ needs $|\beta\kappa|\le2(hi-lo)$, so $|\kappa|\le1$ by the first condition.
- **Unbalanced patterns:**
  - (1,0) gives $|\kappa|\ge h+1>g$;
  - (2,0) gives $|\kappa|\ge2h+2$;
  - (2,1) gives $\kappa=h+e_1+e_2-e_3\ge2$ (as $e_3\le h$);
  - (3,0) gives $|\kappa|\ge 3h+3$;
  - (3,1) gives $|\kappa|\ge 3(h+1)-2h=h+3$;
  - (4,0) gives $|\kappa|\ge 4h+4$.

  All of these are impossible.
- **(1,1):** distinct centres give $|\kappa|\ge g$, which contradicts $\beta g>2(hi-lo)$. Equal centres mean one pad, which is normal as in Lemma 4.
- **(2,2):** $\kappa=0$ is normal by Lemma 4's Sidon argument. What remains is $\kappa=\pm1$. $\square$

**Theorem 2.** Under (H), (Ha), (S2), (S4), (C3-act), $\Delta<\ell$ and $3(2K-1)<\ell^2$, REACHIND2's lemma (active case, $Q$ = all labels) holds iff
- $\max(2,R-2)+\sigma^{\rm P}_P<\ell^2$, and
- $\lfloor(n-1)(R-2)/3\rfloor+\sigma^{\rm P}_V<\ell^3$.

$\sigma^{\rm P}$ counts only Lemma 5's $\pm1$ near-relations. Strictly, "iff" holds for the hypotheses (G2)/(G3), which REACHIND2 uses as sufficient conditions.

- **[open] → answered in [REACHIND10.md](REACHIND10.md) (P5n):** a residual criterion ($\beta\notin|\Lambda|$) gives $\sigma^{\rm P}=0$ on both active rows and all in-scope sweep cores, and $\sigma^{\rm P}_P\le48$ holds in general. Original statement: a paper bound for the $\pm1$ near-relations, $e_1+e_2\equiv e_3+e_4\pm1$. In the Erdős–Turán set this means $2p(j_1+j_2-j_3-j_4)+(r_1+r_2-r_3-r_4)=\pm1$ with $r_j=j^2\bmod p$, and the residual must match as well. Per pair the count is $O(1)$, by Sidon differences. Per vertex the trivial bound is $O(N)$, roughly $32N\approx86{,}000$ on the rows. That does not beat $\ell^3=17{,}576$. So a proof needs to use the residual condition $\rho=\mp149$, not counting alone.
- **[exact computation]** On both active rows $\sigma^{\rm P}_P=\sigma^{\rm P}_V=0$, and $P^*,V^*$ equal the formula: $20=20+0$, $140=140+0$, $13=13+0$, $82=82+0$.

## 5. Exact computation [exact computation]

`reachind9.py` does two things:
- **Rows.** For each of REACHIND2's four rows it computes every condition of Theorems 1/2 and the bounds from $(X,\text{labels},\text{layout})$ alone. It asserts (H), the Sidon property of the recovered centres, (C3)/(C3-act), Lemma 1's $Q$, (G1), (I2), and for build (I3), (I4). Then it runs `reachind2.check_row` **unchanged**, which enumerates all four-sets and runs the refiner, and parses its printed $P^*$, $V^*$ and surviving stray loads. It asserts:
  - published rows: measured $\le$ paper bound;
  - active rows: measured $=$ Theorem 2's formula.
- **Sweep.** For the 89 REACHIND6 sweep cores under `build` at $T_4^{\rm lay}=784$, $\ell=49$, it checks all of Theorem 1's conditions from the parameters. No four-set enumeration is needed.

| row | $n$ | $R$ | $\Delta$ | $N$ | $Q$ | paper $P^*$ bound | measured $P^*$ | paper $V^*$ bound | measured $V^*$ |
|---|---:|---:|---:|---:|---|---|---:|---|---:|
| published INDUCED_B $F(5,15)$ | 22 | 22 | 3 | 3,113 | ∅ | 1,582+60 = 1,642 < 2,401 | 1,584 | 3,262+74,928 = 78,190 < 117,649 | 3,365 |
| published INDUCED5 $F(5,13)$ | 20 | 15 | 3 | 2,330 | ∅ | 794+60 = 854 < 2,401 | 797 | 2,415+56,028 = 58,443 < 117,649 | 2,922 |
| active INDUCED_B $F(5,15)$ | 22 | 22 | 3 | 2,681 | all 4 | 20+σᴾ | 20 (σᴾ=0) | 140+σᴾ | 140 (σᴾ=0) |
| active INDUCED5 $F(5,13)$ | 20 | 15 | 3 | 2,006 | all 3 | 13+σᴾ | 13 (σᴾ=0) | 82+σᴾ | 82 (σᴾ=0) |

On the active rows (C3-act) reads $hi-lo=117$ (resp. 71) $<149$, with gaps $g=2773$ (resp. 2089). On the published rows the measured stray loads are 2/103 and 3/507 against the paper bounds 60/74,928 and 60/56,028. The $24N$ vertex bound is loose, by a factor of about 100, but it is enough, because $\ell^3$ is large in the idle case. All 89 sweep cores satisfy (H), (C3), (I1), (G1), (I2), (I3) and (I4). The largest bounds are $P^*_{\rm bd}=1{,}651$ (INDUCED_B $F(21,21)$) and $V^*_{\rm bd}=78{,}329$ (INDUCED_B $F(5,5)$).

## 6. Scope and what stays open

- **Proved:** Theorem 1 covers the build/idle layout on every core meeting (Hb), (C3) and (I1)–(I4). Lemma 1 shows that both INDUCED_TERM layouts give $Q\in\{\varnothing,\text{all}\}$, so they never need a mixed $Q$. Lemma 5 reduces the active layout's (G2)/(G3) exactly to the count of $\pm1$ near-relations among the Erdős–Turán indices.
- **[open]:** a paper bound for that count (§4). See [REACHIND10.md](REACHIND10.md): it is closed when $\beta\notin|\Lambda|$, which covers the rows and all 41 in-scope sweep cores; it stays open only for cores with $\beta\in|\Lambda|$ at small $\ell$. Layouts with $T_4^{\rm lay}$ strictly between the two cases are not covered. → Answered in [REACHIND12.md](REACHIND12.md) (P5q): $Q(T)$ exactly (Lemma A), (G0) fails throughout the mixed range, and a greedy reduction (Theorem B) gives the queried set; on all tested cores the mixed range is empty or $\{\ell^2-1\}$, where the run is not REACHIND-shaped [exact computation]. Non-down-closed $Q$ (P5l), INDUCED5 level-8 hosts (P5k) and reachability (P8h) are out of scope.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind9.py | cmp - reachind9.log     # 517 s wall at machine load ~10 (REACHIND2 alone took 289 s), peak RSS 5.3 GB, single core; dominated by check_row on the four rows
```
Standard library, plus NumPy/SciPy at import via `induced_term`. It imports `reach_fastrefine`, `induced_term`, `reachind`, `reachind2`, `induced_b` and `induced5` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
