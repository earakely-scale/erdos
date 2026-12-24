# REACHIND12: the active pad layout at intermediate layout thresholds $\ell^2-\max\mu\le T_4^{\rm lay}<\ell^2$ (Erdős #530, BOUND P5q, t-929c32b2a5)

This takes up the [open] line of [REACHIND9.md §6](REACHIND9.md): layouts with $T_4^{\rm lay}$ strictly between the idle case (Theorem 1, (I1)) and the active case (Theorem 2, $T_4^{\rm lay}\ge\ell^2$). Notation is REACHIND2 §1, REACHIND4 §1 and REACHIND9 §1. Throughout, the layout is `reachind.active_layout` at $T=T_4^{\rm lay}$, $M=26^8$, spacing 149, and the run is the ordinary table at $\ell=26$ ($T_4=676$, $T_5=17{,}576$). Labels are in depth order $c_1,\dots,c_K$; $c_K$ is the deepest and is queried first. [Script](reachind12.py) · [Log](reachind12.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
- **Lemma A [paper proof], the exact $Q(T)$.** $Q(T)=\{c:x_c\ge\ell^2\}\cup\{c:\mu_c\ge\ell^2-T\}$. It grows with $T$, changes only at $T=\ell^2-\mu_c$, and (when every $x_c<\ell^2$) is mixed exactly for $\ell^2-\max\mu\le T<\ell^2-\min\mu$. It is then depth-down-closed iff no $i<j$ has $\mu_{c_i}\ge\ell^2-T>\mu_{c_j}$.
- **Lemma B [paper proof], (G0) fails in the whole mixed range.** For $c\in Q(T)$ with $\mathrm{single}_c<\ell^2$, $\mathrm{single}_c+m_c=T<\ell^2$. So REACHIND2's lemma never applies there as stated, and $Q(T)$ need not be the set the refiner queries.
- **Theorem B [paper proof], a sharp reduction.** The queried set is the greedy set $Q^*$ (deepest first, live load $D_c-b_c+s_c\ge\ell^2$, §2). If $Q^*$ satisfies REACHIND8's $(N_Q)$ (for example, is down-closed) and the load bounds (G2\*), (G3\*) hold, the run queries exactly $Q^*$, each a "Yes", and stops REACHIND-shaped. The only stray terms are REACHIND9's: R-strays $\le3(2K-1)$ per pair and P-strays $\sigma^{\rm P}$.
- **[exact computation] On the tested cores the mixed range is tiny and always bad.** On both active rows and all 41 in-scope REACHIND6 sweep cores, $\mu\in\{0,1\}$:
  - INDUCED5 cores have $\mu\equiv0$, so there is **no** intermediate $T$: $Q$ jumps from $\varnothing$ ($T=675$) to all labels ($T=676$).
  - INDUCED_B cores have $\mu=(0,1,0,1)$, so the only intermediate value is $T=675$, with $Q(675)=\{c_2,c_4\}$, **not** down-closed. No down-closed mixed $Q$ occurs on any tested core.
  - At $T=675$ the refiner never queries $Q(T)$. On every exact run it queries the greedy set $Q^*$ of Theorem B, and the run is **not** REACHIND-shaped. Two different hypotheses of Theorem B fail:
    - **Active INDUCED_B $F(5,15)$ (the REACHIND2 row): (NQ\*) fails.** $c_2$ drops to $675$ after $c_4$'s "Yes" kills their shared X-pair, and $c_1\notin Q(T)$ is lifted from $675$ to $677$ by two R-strays. So $Q^*=\{c_4,c_1\}$, which violates REACHIND8's $(N_Q)$ ($c_1\in Q^*$, $c_2\notin Q^*$). The "Yes" on $\mathrm{rec}(c_1)$ inserts **two edges on recorded sites** ($\{77,f\},\{40,f'\}$ with $f,f'\in\mathrm{rec}(c_2)$), and three rule-4 "No"s follow.
    - **Sweep cores $F(5,5)$, $F(7,7)$ (no R-strays): (NQ\*) holds, (G2\*) fails.** $Q^*=\{c_4\}$ (down-closed), but an X-pair carrying an unqueried label keeps load $R-2+m_c+1\ge\ell^2$, and the run answers a rule-4 "No" on it: an edge outside $G[X]$.
  - **A constructed down-closed $Q(T)$ does not help.** Reordering the INDUCED_B row's labels to depth order $(c_1,c_3,c_2,c_4)$ makes $\mu=(0,0,1,1)$ monotone, so $Q(675)=\{3,4\}$ is down-closed (Lemma A.3). The refiner still queries $Q^*=\{4,1\}$, and one edge lands on a recorded site.
  - **Consequence:** for these cores, $T_4^{\rm lay}$ must stay at $\le\ell^2-\max\mu-1$ ($Q=\varnothing$) or $\ge\ell^2$ (active, Theorem 2). REACHIND9's rows do this.

## 1. Lemma A: which labels have $D_c\ge\ell^2$ [paper proof]

`active_layout` gives label $c$ exactly $m_c=\max(0,T-\mathrm{single}_c)$ pads (REACHIND9 §1). With $\mu_c=x_c-\mathrm{single}_c$ (the X-pairs of $c$ that carry a second label):

$$D_c=x_c+m_c=\max(x_c,\ T+\mu_c),\qquad \mathrm{single}_c+m_c=\max(\mathrm{single}_c,\ T).$$

**Lemma A.** Let $Q(T)=\{c:D_c\ge\ell^2\}$ (REACHIND2's definition).
1. $Q(T)=\{c:x_c\ge\ell^2\}\cup\{c:\mu_c\ge\ell^2-T\}$. *Proof:* $\max(x_c,T+\mu_c)\ge\ell^2$ iff one of the two terms is. $\square$
2. $Q(T)$ is non-decreasing in $T$ and changes exactly at the values $T=\ell^2-\mu_c$ ($c$ with $x_c<\ell^2$). With $x_c<\ell^2$ for all $c$ (true whenever (I1) can hold at all), $Q(T)=\varnothing$ for $T<\ell^2-\max\mu$, $Q(T)$ is all labels for $T\ge\ell^2-\min\mu$, and $Q(T)$ is mixed iff $\ell^2-\max\mu\le T<\ell^2-\min\mu$.
3. $Q(T)$ is depth-down-closed iff there are no $i<j$ with $c_i\in Q(T)$ (i.e. $x_{c_i}\ge\ell^2$ or $\mu_{c_i}\ge\ell^2-T$) and $x_{c_j}<\ell^2$, $\mu_{c_j}<\ell^2-T$. When every $x_c<\ell^2$, it is down-closed for **every** $T$ iff $\mu$ is non-decreasing in depth.

Since a pair carries at most one sum and one length label (REACHIND2 §2), $\mu_c$ counts the X-pairs that carry $c$ together with a label of the other kind.

**Lemma B ((G0) in the mixed range).** If $T<\ell^2$ and $c\in Q(T)$ has $\mathrm{single}_c<\ell^2$, then $\mathrm{single}_c+m_c=T<\ell^2$: REACHIND2's (G0) fails for $c$. Also, for $c\notin Q(T)$ with $\mu_c=\ell^2-T-1$, $D_c=\ell^2-1$, so REACHIND9's (I2) ($D_c+3(2K-2)<\ell^2$) fails as soon as $K\ge2$. $\square$

So in the mixed range both of REACHIND2's mechanisms are gone: a label of $Q(T)$ is guaranteed eligible only before any shared X-pair becomes an edge, and an unqueried label can sit one below threshold, where a few R-strays lift it.

## 2. Theorem B: the greedy queried set [paper proof]

Assume (H), (Z-free), (S2), (S4), (C3-act), (G1) $\Delta<\ell$ and $3(2K-1)<\ell^2$ (REACHIND9 §2–4; all asserted for these layouts by REACHIND9/REACHIND6). Define $Q^*$ by going through the labels deepest first. For $c$, let $Q^*_{>c}$ be the deeper labels already put in $Q^*$, and set
- $b_c=\#\{e\in\mathrm{cls}(c):\ \ell(e)\cap Q^*_{>c}\ne\varnothing\}$, the X-pairs of $c$ already made edges;
- $s_c=\#$ R-strays $\supseteq\mathrm{rec}(c)$ that meet no $\mathrm{rec}(d)$, $d\in Q^*_{>c}$;
- $\mathrm{live}_c=D_c-b_c+s_c$.

Put $c\in Q^*$ iff $\mathrm{live}_c\ge\ell^2$. Paper bounds: $0\le s_c\le3(2K-2)$ (REACHIND9 Lemma 3(ii)), so $D_c-b_c\ge\ell^2$ forces $c\in Q^*$, and $D_c-b_c+3(2K-2)<\ell^2$ forces $c\notin Q^*$.

For $c\notin Q^*$ let $D^{\rm live}_c=D_c-b_c(Q^*)$ with $b_c(Q^*)$ counted over all of $Q^*$. Define

$$P^{**}=\sigma_P+\max\Bigl(2,\ \max_{c\notin Q^*}D^{\rm live}_c,\ \max_{e\subset X}\bigl(R-2+\textstyle\sum_{c\in\ell(e)\setminus Q^*}(m_c+1)\bigr)\Bigr),$$
$$V^{**}=\sigma_V+\max\Bigl(\max_{c\notin Q^*}D^{\rm live}_c,\ \max_{z\in X}\bigl(\tfrac{(n-1)(R-2)}3+\textstyle\sum_{e\ni z}\sum_{c\in\ell(e)\setminus Q^*}(m_c+1)\bigr)\Bigr),$$

where $\sigma_P,\sigma_V$ are the stray loads surviving $Q^*$ (R-strays: $\le3(2K-1)$ per pair and $\le3\binom{2K}3$ per vertex, REACHIND9 Lemma 3; P-strays: $\sigma^{\rm P}$, $=0$ when $\beta\notin|\Lambda|$ by REACHIND10).

**Theorem B.** Under the assumptions above, suppose
- **(NQ\*)** $Q^*$ satisfies REACHIND8's $(N_Q)$ (in particular, if $Q^*$ is depth-down-closed);
- **(G2\*)** $P^{**}<\ell^2$; **(G3\*)** $V^{**}<\ell^3$.

Then the ordinary run takes $|Q^*|+1$ steps, each of the first $|Q^*|$ a rule-4 "Yes" on $\mathrm{rec}(c)$, $c\in Q^*$, deepest first, removes nothing else, and stops with edge set the completions of $Q^*$ (no edge on a recorded site). If (NQ\*) fails, the "Yes" on the shallowest $c\in Q^*$ violating it inserts an edge on a recorded site (REACHIND8, "only if").

*Proof.* REACHIND2's induction, with (G0) replaced by the exact live count. Before $c$'s turn the edges are the completions of $Q^*_{>c}$ (induction), none on a recorded site (by (NQ\*) and REACHIND8). The four-sets through $\mathrm{rec}(c)$ are its $D_c$ normal ones and its R-strays (REACHIND9 Lemma 2).
- A normal (N1) four-set $\mathrm{rec}(c)\cup e$ with $e$ an X-pair is dead iff $e$ is already an edge, i.e. iff $e$ carries a label of $Q^*_{>c}$: that removes exactly $b_c$. With $e$ a pad of $c$ it is live (pads of $c$ carry only $c$, REACHIND2 §4).
- An R-stray through $\mathrm{rec}(c)$ has its other two sites containing a recorded site, so they are not an edge; it is live iff it meets no removed site, i.e. no $\mathrm{rec}(d)$, $d\in Q^*_{>c}$: that is $s_c$.

So the live load of $\mathrm{rec}(c)$ at its turn is exactly $\mathrm{live}_c$. Pairs before $\mathrm{rec}(c)$ in lexicographic order are ineligible: removed pairs of $Q^*$, pairs with one recorded site ($\le3(2K-1)<\ell^2$), and $\mathrm{rec}(d)$ for deeper $d\notin Q^*$, whose live load was $<\ell^2$ at $d$'s turn and loads never rise. So rule 4 acts on $\mathrm{rec}(c)$ iff $c\in Q^*$, and then answers "Yes" ($\mathrm{rec}(c)\subset I$). After the last query, the live loads are bounded as in REACHIND2 §3, except that an unqueried $\mathrm{rec}(c)$ and the pads of $c$ have normal load $D_c-b_c(Q^*)$ instead of $D_c$: an (N2) four-set of a pad of $c$ with an X-pair of $c$ that became an edge is dead. So (G2\*), (G3\*) make rules 4 and 5 ineligible and the run stops. $\square$

Theorem B is sharp in the sense that $\mathrm{live}_c$ is the exact eligibility count at $c$'s turn. The only quantity not evaluated on paper in general is $s_c$, which is bounded by $3(2K-2)$ and is a finite pattern count by REACHIND8 §2.

**When Theorem B reproduces REACHIND2.** If $Q(T)$ is down-closed and every $c\in Q(T)$ has $D_c-b_c\ge\ell^2$ and every $c\notin Q(T)$ has $D_c-b_c+s_c<\ell^2$, then $Q^*=Q(T)$. In the mixed range Lemma B shows the first condition needs $\mu_c-b_c\ge\ell^2-T$: the label must keep enough multi-label pairs that are *not* shared with a deeper queried label.

**Corollary C ((G2\*) at the top of the mixed range) [paper proof].** Let $c\notin Q^*$ have $x_c<\ell^2$ and an X-pair $e$ carrying only labels outside $Q^*$. Its (G2\*) term is $R-2+m_c+1=R-1+T-\mathrm{single}_c$, so (G2\*) fails as soon as $T\ge\ell^2-R+1+\mathrm{single}_c$. At $T=\ell^2-1$ this is $R\ge\mathrm{single}_c+2$, which holds on every tested INDUCED_B core. (G2\*) is only sufficient, but the exact runs below show the predicted rule-4 "No"s. $\square$

## 3. Exact computation [exact computation]

`reachind12.py` does three things.
- **Lemma A** on both active rows and the 41 in-scope REACHIND6 sweep cores (the (C3-act) cores of REACHIND10): for every $T\in[\ell^2-\max\mu-1,\ell^2]$ it builds `active_layout` and asserts $D_c=\max(x_c,T+\mu_c)$, $\mathrm{single}_c+m_c=\max(\mathrm{single}_c,T)$, and $Q(T)$ as in Lemma A.1, with $Q=\varnothing$ at the bottom endpoint. The $\mu$ vectors are $(0,0,0)$ on 29 cores (INDUCED5) and $(0,1,0,1)$ on 14 (INDUCED_B). So there are 14 mixed (core, $T$) pairs, all at $T=675$ with $Q=\{c_2,c_4\}$, and none is down-closed.
- **Exact runs** at $T=675$ on active INDUCED_B $F(5,15)$ and the sweep cores $F(5,5)$, $F(7,7)$. Each enumerates all additive four-sets of the $\approx5{,}400$ sites, asserts initial $\mathrm{rec}(c)$ load $=D_c+$ (R-strays through it), evaluates Theorem B's greedy $Q^*$ with the exact $s_c$, runs `reach_fastrefine.refine` **unchanged** (ordinary table, $\ell=26$), and asserts that the refiner's queries equal $Q^*$. Where (NQ\*) holds it asserts Theorem B's dichotomy: (G2\*) holds ⇒ the run is REACHIND-shaped; a rule-4 "No" ⇒ (G2\*) fails.
- **A constructed variant:** the $F(5,15)$ row with its labels reordered so that $Q(675)$ is down-closed.

| core at $T=675$ | $D$ | R-strays through rec | $Q(T)$ | refiner queries $=Q^*$ | (NQ\*) | $P^{**}-\sigma_P$ | outcome |
|---|---|---|---|---|---|---|---|
| active INDUCED_B $F(5,15)$ | 675, 676, 675, 676 | 2, 0, 0, 0 | $\{2,4\}$ | $\{4,1\}$ | fails | 690 ≥ 676 | 2 edges on $\mathrm{rec}(c_2)$, 3 "No" |
| INDUCED_B $F(5,5)$ | 675, 676, 675, 676 | 0 | $\{2,4\}$ | $\{4\}$ | holds | 683 ≥ 676 | 1 "No" ($\{10,32\}$) |
| INDUCED_B $F(7,7)$ | 675, 676, 675, 676 | 0 | $\{2,4\}$ | $\{4\}$ | holds | 685 ≥ 676 | 2 "No" |
| reordered $F(5,15)$, depth $(c_1,c_3,c_2,c_4)$ | 675, 675, 676, 676 | 1, 0, 0, 0 | $\{3,4\}$ (down-closed) | $\{4,1\}$ | fails | 690 ≥ 676 | 1 edge on a recorded site, 3 "No" |

In every run the shallower $\mu=1$ label loses exactly its one shared pair to $c_4$'s "Yes" (live load $675$), as Theorem B says, and nothing is removed. The end loads stay below $T_4/T_5$ (pair $675$, vertex $\le1{,}355$), so each run stops after its "No"s, but the output carries edges outside the REACHIND shape. The 2 R-strays of the row are REACHIND2 §4's $f_2+(112-f_1)=f_1+77$ type; with $c_2$ unqueried they stay live and lift $c_1$.


## 4. Scope and what stays open

- **Proved:** Lemma A characterises $Q(T)$ and its down-closure exactly. Lemma B: (G0) fails throughout the mixed range. Theorem B gives the queried set $Q^*$ and the run's outcome under (NQ\*), (G2\*), (G3\*).
- **[exact computation]:** on every tested core the mixed range is empty (INDUCED5) or $\{675\}$ (INDUCED_B), and at $T=675$ every exact run is not REACHIND-shaped: edges on recorded sites ((NQ\*) fails) or a rule-4 "No" ((G2\*) fails). Layout thresholds strictly between the two cases are therefore **not** usable for these cores; INDUCED_TERM's layouts should keep $T_4^{\rm lay}\in\{\le\ell^2-\max\mu-1\}\cup\{\ge\ell^2\}$, as REACHIND9's rows do.
- **[open]:** a core family with a mixed $Q^*$ meeting all of Theorem B's hypotheses (none of the tested cores does; for $\mu\le1$ every unqueried label has $m_c\ge\ell^2-1-x_c$, which makes (G2\*) tight); and a closed form for $s_c$ in place of the bound $3(2K-2)$. Non-down-closed $Q$ in general is P5l's scope ([REACHIND8.md](REACHIND8.md)); β∈|Λ| stray counts are P5p's.
  - **Taken up in [REACHIND13.md](REACHIND13.md) (P5r):** $s_c$ in closed form ($\le2$, an (N1) pattern count); Theorem C: no mixed $Q^*$ meets (G2\*) on any tested core ($\Gamma<R$); the idle bound above is corrected to $T\le\ell^2-1-\max_c(\mu_c+s^\circ_c)$.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind12.py | cmp - reachind12.log     # 263 s wall at machine load ~10, peak RSS 3.9 GB, single core; dominated by the four exact runs
```
Standard library, plus NumPy/SciPy at import via `induced_term`. It imports `reach_fastrefine`, `induced_term`, `reachind` and `reachind10` (and through them `induced_b`, `induced5`) unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
