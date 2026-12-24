# REACHIND10: the ±1 near-relations σᴾ of the active pad layout (Erdős #530, BOUND P5n, t-cf1dc2a04d)

This takes up the [open] line of [REACHIND9.md](REACHIND9.md) §4/§6: a paper bound for $\sigma^{\rm P}_P,\sigma^{\rm P}_V$, the loads of the P-strays of Lemma 5 in the active layout (`reachind.active_layout`, $T_4^{\rm lay}=\ell^2$, spacing $\beta=149$). Notation is REACHIND9 §2–§4. [Script](reachind10.py) · [Log](reachind10.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a).** The residual condition alone kills every P-stray on the cores in scope.
- **Theorem 3 [paper proof].** Let $A=\{0\}\cup\{d:\ (T,d)\text{ a length label with pads}\}$ and $S=\{s:\ (R,s)\text{ a sum label with pads}\}$. Set $\Lambda=(A+A-A-A)\cup(S+S-S-S)\cup(A+S-A-S)$. If $\beta\notin|\Lambda|$, then $\sigma^{\rm P}_P=\sigma^{\rm P}_V=0$. In particular this holds whenever every padded length is $<\beta/2$ and the padded sums lie in an interval of length $<\beta/2$. It holds for any $N$, $p$ and Erdős–Turán indices.
- **Lemma 7 [paper proof]**, which uses no residuals: $\sigma^{\rm P}_P\le48$ and $\sigma^{\rm P}_V\le32N$ on every core meeting Lemma 5's hypotheses.
- **Corollary [paper proof].** Assume Theorem 2's hypotheses and $\max(2,R-2)+48<\ell^2$. REACHIND2's lemma (active case) holds if either
  - $\beta\notin|\Lambda|$ and $\lfloor(n-1)(R-2)/3\rfloor<\ell^3$, or
  - $\lfloor(n-1)(R-2)/3\rfloor+32N<\ell^3$. Since $N\le K\ell^2$, this holds for all $\ell$ large compared with $K$.
- **[exact computation]** Both active rows meet Theorem 3. On INDUCED_B, $A=\{0,1,37\}$ and $S=\{112,117\}$, so $\max|\Lambda|=74<149$. On INDUCED5, $\max|\Lambda|=26$. So $\sigma^{\rm P}=0$ on paper, as measured in reachind9.log. The independent exact counter also finds 0 P-strays there, among 1,598,560 (resp. 900,636) index relations $e_1+e_2-e_3-e_4=\pm1$. Of REACHIND6's 89 sweep cores, 41 are in the active layout's scope, and all 41 meet Theorem 3. The other 48 have a label $\ge\beta$ (`active_layout`'s own assertion) or $hi-lo\ge\beta$ (fails (C3-act)), so the active layout with $\beta=149$ does not apply to them.
- **[open]** On a core in scope where $\beta\in|\Lambda|$, and with $\ell$ too small for $32N$, (G3) still needs a count of the actual strays. The script's exact counter does that count in $O(N^2)$ time. The index relations are plentiful (≈0.2 N²), so only the residual/label-block condition can make that count small.

## 1. Residual types of a P-stray [paper proof]

Write a four-set of pad sites as $y_1+y_2=y_3+y_4$, with the left side $\{y_1,y_2\}$ and the right side $\{y_3,y_4\}$. A pad of label $c$ with centre $t=\beta(h+e)$ has these sites (`reachind.active_layout` l. 56):
- a sum pad $(R,s)$ has $t$, which is P+ with residual $0$, and $s-t$, which is P− with residual $s$;
- a length pad $(T,d)$ has $t$, which is P+ with residual $0$, and $t+d$, which is P+ with residual $d$.

So P+ residuals lie in $A$ and P− residuals lie in $S$.

By Lemma 5, a P-stray has sign pattern (2,2), $\kappa=e_1+e_2-e_3-e_4=\pm1$ and $\rho=-\beta\kappa$. Its "+" items (centre $+(h+e)$ after the side sign) are P+ sites on the left or P− sites on the right. Its "−" items are P− sites on the left or P+ sites on the right.

**Lemma 8.** In a (2,2) four-set the left side and the right side hold the same number $k\in\{0,1,2\}$ of P+ sites.

*Proof.* Say the left holds $k$ P+ sites. They are "+" items, and its other $2-k$ sites are P− and "−" items. There are two "+" items in all, so the right holds $k$ "−" items. Those are P+. $\square$

Hence $\rho=(u_1+u_2)-(u_3+u_4)$, where the residuals have types (A,A | A,A) for $k=2$, (S,S | S,S) for $k=0$, and (A,S | A,S) for $k=1$. So $\rho\in\Lambda$. A P-stray needs $|\rho|=\beta$. This proves Theorem 3. The interval form follows from
- $|a_1+a_2-a_3-a_4|\le2\max A$,
- $|s_1+s_2-s_3-s_4|\le2(\max S-\min S)$, and
- $|a+s-a'-s'|\le\max A+\max S-\min S$.

$\square$

This is sharper than the naive bound $|\rho|\le2(hi-lo)$, which is $234>149$ on INDUCED_B. The reason is that residuals only ever cancel against residuals of the same type.

## 2. Index relations in the Erdős–Turán set [paper proof]

$E$ is the first $N$ elements $e_j=2pj+r_j+1$ ($0\le j<N$, $r_j=j^2\bmod p$, $p\ge N$ prime). This is `sidon_et`, and its sort order is the order of $j$.

**Lemma 6.** $e_{j_1}+e_{j_2}-e_{j_3}-e_{j_4}=\kappa\in\{\pm1\}$ iff $j_1+j_2=j_3+j_4$ and $r_1+r_2-r_3-r_4=\kappa$. Then $2(j_1-j_3)(j_1-j_4)\equiv\kappa\pmod p$, so $j_1\notin\{j_3,j_4\}$ (and likewise $j_2$).

*Proof.* The difference is $2pJ+R'$ with $J=j_1+j_2-j_3-j_4$ and $|R'|\le2(p-1)$. If $J\ne0$, then $|2pJ+R'|\ge2p-2(p-1)=2>1$. So $J=0$ and $R'=\kappa$. With $\Sigma=j_1+j_2=j_3+j_4$,
$$j_1^2+j_2^2-j_3^2-j_4^2=2(j_1-j_3)(j_1+j_3-\Sigma)=2(j_1-j_3)(j_1-j_4),$$
which is $\equiv R'=\kappa$ mod $p$. $\square$

**Lemma 7.** $\sigma^{\rm P}_V\le32N$ and $\sigma^{\rm P}_P\le48$.

*Proof.* Every P-stray comes from an index tuple $(j_1,j_2\mid j_3,j_4)$ as in Lemma 6 ("+" items $j_1,j_2$, "−" items $j_3,j_4$) together with one of $\le2$ sites of each pad.

- **Vertex $v$, in pad $j_v$.** Say $v$ is a "+" item, so $j_1=j_v$ by the symmetry $1\leftrightarrow2$. For each of $\le N$ choices of $j_3$ and each $\kappa$, $j_4\equiv j_1-\kappa\,(2(j_1-j_3))^{-1}$ is unique in $[0,p)\supseteq[0,N)$, and then $j_2=j_3+j_4-j_1$. That gives $\le2N$ tuples. The "−" role gives $\le2N$ by the symmetric argument applied to $-\kappa$. The other three sites give a factor $\le8$, so the total is $\le32N$.
- **Pair $\{u,v\}$, in pads $j_u,j_v$.**
  - Both are "+" items, $(j_1,j_2)=(j_u,j_v)$. Then $j_3$ solves $(j_1-j_3)(j_1-\Sigma+j_3)\equiv\kappa/2$. This is a monic quadratic in $j_3$, so it has $\le2$ roots per $\kappa$, which gives $\le4$ tuples.
  - Both are "−" items: $\le4$ by symmetry.
  - One of each, with 2 ways to say which is "+": the rest is unique per $\kappa$, which gives $\le4$. This case is impossible when $j_u=j_v$, by Lemma 6.

  That is $\le12$ tuples. The other two sites give a factor $\le4$, so the total is $\le48$. $\square$

These are the trivial counts REACHIND9 §4 mentions. $32N=85{,}792>\ell^3=17{,}576$ on INDUCED_B, which is why Theorem 3 is needed for the rows. The $P$ bound $48$ is far below $\ell^2-\max(2,R-2)=656$.

## 3. Exact computation [exact computation]

`reachind10.py` has three parts.
1. For both active rows, it evaluates $A,S,\Lambda$ from `active_layout`'s pads and applies Theorem 3. It then runs the exact counter anyway. The counter enumerates all index relations via Lemma 6 in $O(N^2)$, then all site choices, and keeps the four-sets with $y_1+y_2=y_3+y_4$. For each kept set it asserts $\rho=-\beta\kappa$. Result: 0 P-strays. This agrees with reachind9.log's $\sigma^{\rm P}=0$, which was measured there through `reachind2.check_row`.
2. It runs the same criterion on REACHIND6's 89 sweep cores at $\ell=26$. Result: 41 cores are in scope and every one has $\beta\notin|\Lambda|$. The other 48 are out of scope, as listed above.
3. It validates the counter against brute force: all additive four-sets of pad sites with signed centre sum $\pm1$. The layouts are small ($T_4=40,60$), with the spacing $\beta$ chosen inside $|\Lambda|$, so that P-strays really occur. It uses the INDUCED5 row's labels and three synthetic label sets that include sum labels, so all three cases of Lemma 8 occur. Fast and brute force agree as sets on every case, with up to 804 P-strays. The loads stay within Lemma 7's bounds.

## 4. Scope

- **Proved:** Theorem 3, Lemma 6, Lemma 7 and the Corollary. Together with REACHIND9 Theorem 2 and REACHIND4/6, REACHIND2's lemma holds for the active layout on every in-scope core with $\beta\notin|\Lambda|$, including both active rows and all 41 in-scope sweep cores, provided the stated base inequalities hold. They do on the rows: $20<676$ and $140<17{,}576$.
- **[open]:** a paper bound below $\ell^3$ when $\beta\in|\Lambda|$ at small $\ell$, for example when a padded length is $\ge75$. Not in scope: non-down-closed $Q$ (P5l), intermediate $T_4^{\rm lay}$, reachability (P8h).
  - **→ answered (a) in [REACHIND11.md](REACHIND11.md) (P5p, t-2618b2257d):** $\sigma^{\rm P}_V\le W^*\le\tfrac12\ell^2C^*$ from a label-only configuration count, $<\ell^3$ on five in-scope cores with $\beta\in|\Lambda|$ (exact loads $\le266$).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind10.py | cmp - reachind10.log     # 64 s wall, peak RSS 0.4 GB, single core
```
Standard library, plus NumPy/SciPy at import via `induced_term`. It imports `reachind`, `induced_term`, `induced_b`, `induced5` and `reach_fastrefine` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
