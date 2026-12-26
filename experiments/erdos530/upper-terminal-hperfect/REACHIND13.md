# REACHIND13: no mixed $Q^*$ meets Theorem B's hypotheses on the in-scope cores; $s_c$ in closed form (Erdős #530, BOUND P5r, t-71d0d8ba18)

This takes up the [open] line of [REACHIND12.md §4](REACHIND12.md): (i) a core family with a mixed $Q^*$ that meets all of Theorem B's hypotheses, and (ii) a closed form for $s_c$ to replace the bound $3(2K-2)$. Notation follows REACHIND12 (§1–2), REACHIND8 (§1–2) and REACHIND9 (§2). The layout is `reachind.active_layout` at $T=T_4^{\rm lay}$, $M=26^8$, spacing 149, with $\ell=26$ ($\ell^2=676$). Labels are in depth order $c_1,\dots,c_K$, and $c_K$ is the deepest. [Script](reachind13.py) · [Log](reachind13.log)

Labels used below: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: outcome (b), with a closed form for $s_c$.**
- **Proposition 1 [paper proof], closed form for $s_c$.** Under (H), (Z-free) and REACHIND_N2 (the recorded set is Sidon), every R-stray through $\mathrm{rec}(c_i)$ has the shape of REACHIND8's (N1). It uses one site $z\in X\cup P$, taken from an explicit list $Z_i$ of at most two numbers, and one site of $\mathrm{rec}(c_{2i})$. Hence
  $$s_{c_i}=[\,2i\le K\ \text{and}\ c_{2i}\notin Q^*_{>c_i}\,]\cdot|Z_i\cap(X\cup P)|\ \le\ 2,$$
  and the initial number of R-strays through $\mathrm{rec}(c_i)$ is $s^\circ_{c_i}:=[2i\le K]\,|Z_i\cap(X\cup P)|$. This replaces the bound $3(2K-2)$ of REACHIND9 Lemma 3(ii) by $2$.
- **Theorem C [paper proof], a necessary condition.** Assume $T<\ell^2$ and $x_c\le T$ for every $c$. If $Q^*$ is mixed and (G2\*) holds, then $\mathrm{single}_c+\mu_q-b_q+s_q\ge R+\sigma_P$ for every $c\notin Q^*$ and every $q\in Q^*$. **Corollary D:** let $\Gamma=\max_{c\ne q}(\mathrm{single}_c+\mu_q+s^\circ_q)$. Then $\Gamma\le r^*+\mu_{\max}+2$, where $r^*$ is the largest of $r_s,r_d$ over the label kinds that occur. So if $\Gamma<R$, and in particular if $\mu_{\max}+2<R-r^*$, then **no** mixed $Q^*$ at any $T<\ell^2$ meets Theorem B's hypotheses.
- **[exact computation]** The check covers both active rows, all 41 in-scope sweep cores and REACHIND12's reordered row, at every $T\in[\ell^2-\max\mu-1,\ \ell^2]$: 103 (core, $T$) runs in all.
  - Proposition 1 matches the exact four-set enumeration through every $\mathrm{rec}(c)$. It also matches the exact $s_c$ at $c$'s turn in Theorem B's greedy order.
  - Of the 103 runs, 26 have a mixed $Q^*$. On every one of them $\Gamma<R$ (the margin $R-\Gamma$ is between 2 and 17), and $P^{**}-\sigma_P\ge676$.
  - The greedy $Q^*$ equals the refiner's queries on all 4 runs in reachind12.log, and on 2 new exact runs.
- **Correction to REACHIND12 [paper proof + exact computation].** A mixed $Q^*$ also occurs where $Q(T)$ is **empty**. An R-stray alone can lift $c_1$ to the threshold:
  - INDUCED5 cores at $T=675$ (5 cores);
  - INDUCED_B cores at $T=674=\ell^2-\max\mu-1$ (6 runs: 5 sweep cores and the active row).

  The exact refiner runs confirm this. On INDUCED5 $F(5,7)$ at $T=675$, $Q^*=\{c_1\}$ and one edge lands on a recorded site. On the active INDUCED_B row at $T=674$, $Q^*=\{c_1\}$, two edges land on recorded sites and there are five rule-4 "No"s. So REACHIND12's "Consequence" bullet needs a stricter bound. The idle side is $T\le\ell^2-1-\max_c(\mu_c+s^\circ_c)$ (Corollary E), not $T\le\ell^2-1-\max\mu$. REACHIND9's idle rows are unaffected, because they use (I2), which is stronger.

## 1. Proposition 1: $s_c$ in closed form [paper proof]

The setting is REACHIND8 §2 (assumptions (H) $4B<A$ and (Z-free)), with $\mathrm{rec}(c_i)=\{f_i,g_i\}$, where $f_i=-iA_0-7^i$.

Let $W\supseteq\mathrm{rec}(c_i)$ be an R-stray, and let $y,w$ be its other two sites. REACHIND8's proof lists every coefficient case of a stray four-set containing a whole recorded pair. Its "iff" direction does not use that $c_i\in Q$, so the list holds for every label. The cases are:
- (2a), (2b), (3a): exactly one of $y,w$ lies in $X\cup P$, and it equals one of the explicit numbers
  - for a sum label $s_i$: $s_i+2\cdot7^i-7^{2i}$, together with $s_i+2\cdot7^i-7^{2i}+d_{2i}$ if $c_{2i}$ is a length label, or $7^{2i}+s_{2i}-2\cdot7^i-s_i$ if $c_{2i}$ is a sum label;
  - for a length label $d_i$: $7^{2i}-2\cdot7^i+d_i$, together with $7^{2i}-2\cdot7^i+d_i-d_{2i}$ if $c_{2i}$ is a length label.

  Call this list $Z_i$, which is empty if $2i>K$. The other site is one of $f_{2i},g_{2i}$.
- (2c), (3b): both $y,w$ are recorded. These are the (N2) relations, which [REACHIND_N2.md](REACHIND_N2.md) shows are Sidon violations of $I$. Both builders assert $I$ Sidon, so these cases are vacuous.
- Cases 1 and 4 have no pattern.

Every $z\in Z_i\cap(X\cup P)$ gives exactly one four-set, because the residual equation fixes the recorded site. So the R-strays through $\mathrm{rec}(c_i)$ are exactly $|Z_i\cap(X\cup P)|$ four-sets, each of which meets $\mathrm{rec}(c_{2i})$ and no other recorded pair. Such a stray survives the deeper queried labels iff $c_{2i}\notin Q^*_{>c_i}$, and $c_{2i}$ is deeper than $c_i$. This gives the formula, and $|Z_i|\le2$ gives $s_c\le2$. $\square$

As a consequence, in Theorem B and in REACHIND9's (I2) the term $3(2K-2)$ can be replaced by $s^\circ_c\le2$. It is the exact count, not just an upper bound.

## 2. Theorem C and its corollaries [paper proof]

Keep Theorem B's assumptions. Fix $T<\ell^2$ and put $k=\ell^2-T\ge1$. Assume also (X-small): $x_c\le T$ for every $c$, and every label has $x_c\ge1$. Both hold on every tested core, where $x_c\le10$. Lemma A then gives $D_c=T+\mu_c$ and $m_c=T-\mathrm{single}_c$.

**Theorem C.** Suppose $Q^*$ is mixed ($\varnothing\ne Q^*\ne$ all labels) and (G2\*) holds. Then:
- **(C1)** $k\le\mu_q-b_q+s_q$ for every $q\in Q^*$;
- **(C2)** $\mathrm{single}_c\ge R+\sigma_P-k$ for every $c\notin Q^*$;
- **(C3)** hence $\mathrm{single}_c+\mu_q-b_q+s_q\ge R+\sigma_P$ for all $c\notin Q^*$ and $q\in Q^*$.

*Proof.*
- (C1): $q\in Q^*$ means $\mathrm{live}_q=T+\mu_q-b_q+s_q\ge\ell^2$.
- (C2): $c$ has an X-pair $e$. Since $c\in\ell(e)\setminus Q^*$, the $e$-term of $P^{**}$ is at least $R-2+m_c+1=R-1+T-\mathrm{single}_c$. (G2\*) says $\sigma_P$ plus this term is $<\ell^2$, which is $\mathrm{single}_c\ge R+\sigma_P-k$.
- (C3) chains (C1) and (C2) through $k$. $\square$

**Corollary D.** Put $\Gamma=\max_{c\ne q}(\mathrm{single}_c+\mu_q+s^\circ_q)$. If $\Gamma<R$, then for every $T<\ell^2$ satisfying (X-small), a mixed $Q^*$ violates (G2\*).

The size of $\Gamma$ is controlled as follows. $\mathrm{single}_c\le x_c\le r_{\mathrm{kind}(c)}$, because the X-pairs with a given sum (or length) number at most $r_s$ (or $r_d$). Also $s^\circ_q\le2$. So $\Gamma\le r^*+\mu_{\max}+2$. In particular, for cores with $\mu\le\mu_0$, Theorem B never applies with a mixed $Q^*$ once $\mu_0+2<R-r^*$. With both label kinds present, $R-r^*=\min(r_s,r_d)$. *Proof:* (C3) with $b_q\ge0$, $s_q\le s^\circ_q$ and $\sigma_P\ge0$. $\square$

**Corollary E (the idle side).** $Q^*=\varnothing$ iff $T+\mu_c+s^\circ_c<\ell^2$ for every $c$. Under (X-small) this means $T\le\ell^2-1-\max_c(\mu_c+s^\circ_c)$. *Proof:* with nothing queried yet, $b_c=0$ and $s_c=s^\circ_c$ at every turn, so the greedy rule queries nothing iff every $\mathrm{live}_c=T+\mu_c+s^\circ_c$ is $<\ell^2$. $\square$

What would an (a) witness need? By (C3), some $q$ needs $\mu_q+s^\circ_q\ge R-\mathrm{single}_c$ for every unqueried $c$. That means at least $\min(r_s,r_d)-2$ of $q$'s X-pairs must carry a second label, which requires a core far denser in doubly-labelled pairs than INDUCED_B/INDUCED5, where $\mu\le1$. Whether a core with (H), (Z-free), (G1) and such a $\mu$ exists is **[open]**. It is not in the scope tested here.

## 3. Exact computation [exact computation]

`reachind13.py` runs in three parts.

**Part 1** covers each of the 44 cores (2 active rows, 41 in-scope REACHIND6 sweep cores and REACHIND12's reordered row) and each $T\in[\ell^2-\max\mu-1,\ell^2]$, 103 runs in all. For each run it:
- builds `active_layout`;
- enumerates **all** four-sets through each $\mathrm{rec}(c)$ exactly (for every $y\in C$, the fourth site is fixed by one of the 3 partitions);
- asserts that this count equals $D_c+{}$(R-strays through $\mathrm{rec}(c)$);
- asserts that every R-stray is an (N1) pattern with deep index $2i$ and its one core/pad site in $Z_i$, and that the number of R-strays is $|Z_i\cap(X\cup P)|$;
- builds the greedy $Q^*$ and asserts that the exact $s_c$ at each turn equals Proposition 1's formula and is at most 2;
- computes $r_s,r_d,R,\Gamma$ and asserts Corollary D's bound;
- on every mixed $Q^*$, asserts (X-small), (C1), $\Gamma<R$ and $P^{**}-\sigma_P\ge676$;
- where reachind12.log recorded a refiner run (4 runs), asserts that the greedy $Q^*$ equals the refiner's queries, parsed from the log.

**Parts 2–3** call `reachind12.exact`, which runs the refiner unchanged, on two mixed runs with $Q(T)=\varnothing$: INDUCED5 $F(5,7)$ at $T=675$, and the active INDUCED_B $F(5,15)$ row at $T=674$.

Results:

| quantity | value |
|---|---|
| runs / mixed $Q^*$ | 103 / 26 |
| R-strays through $\mathrm{rec}(c)$ | only on $c_1$: 0, 1 or 2; all others 0 |
| exact $s_c$ at turn $=$ formula | all 103 runs, every label |
| $R-\Gamma$ on mixed runs | min 2 (INDUCED_B $F(5,5)$, $R=10$, $\Gamma=8$), max 17 |
| mixed $Q^*$ with $Q(T)=\varnothing$ | 11 (5 INDUCED5 at 675; 6 INDUCED_B at 674, the active row included) |
| INDUCED5 $F(5,7)$, $T=675$, exact | refiner queries $\{c_1\}$ $=Q^*$, 1 edge on $\mathrm{rec}(c_2)$, 2 "No", $P^{**}-\sigma_P=682$ |
| active INDUCED_B $F(5,15)$, $T=674$, exact | refiner queries $\{c_1\}$ $=Q^*$, 2 edges on $\mathrm{rec}(c_2)$, 5 "No", $P^{**}-\sigma_P=1362$ |

The 26 mixed runs are listed in the log, one line each.

In both new exact runs the queried $c_1$ violates (N1), because $c_2\notin Q^*$ and $Z_1$ meets $X\cup P$. So (NQ\*) fails as well as (G2\*).

## 4. Scope and what stays open

- **Proved:**
  - Proposition 1: $s_c$ is an explicit (N1) pattern count, at most 2.
  - Theorem C, with Corollaries D and E: a mixed $Q^*$ meets (G2\*) only if $\mathrm{single}_c+\mu_q+s_q\ge R$, which fails once $\mu_{\max}+2<R-r^*$. Corollary E also corrects REACHIND12's idle bound to $T\le\ell^2-1-\max_c(\mu_c+s^\circ_c)$.
- **[exact computation]:** on all 44 cores and all $T$ in range, $\Gamma<R$. So no tested core has a mixed $Q^*$ meeting Theorem B's hypotheses. The closed form for $s_c$ is exact on every run.
- **[open]:** a core with $\mu_q\ge\min(r_s,r_d)-2$ that also satisfies (H), (Z-free) and (G1), which is the only route left to an (a) witness. Non-down-closed $Q$ in general is P5l's scope, and $\beta\in|\Lambda|$ strays (the P-stray term $\sigma_P$, which only strengthens (C2)) are P5p's.
  - **Taken up in [REACHIND15.md](REACHIND15.md) (P5t):** such a core exists, with $\Gamma=R$, but below $\ell^2$ no nonempty $Q^*$ ever meets (NQ\*) and (G2\*) together. With (G2\*) sharpened, that core gives a clean mixed run at $T=674$.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind13.py | cmp - reachind13.log     # about 2 min, peak RSS about 4 GB (the two exact refiner runs), single core
```
It uses only the standard library, plus NumPy/SciPy at import through `induced_term`. It imports `induced_term`, `reachind`, `reachind10` and `reachind12` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
