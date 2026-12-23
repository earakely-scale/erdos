# K = O(p): coincident columns of HEAVYDENSE2 are exactly the parallel ones (Erdős #530, P1k)

This note closes the **[open]** step of [HEAVYDENSE2](HEAVYDENSE2.md) §3 with option **(a)**. In the construction as stated (6 centres, carries $E$, unchanged), two used columns are geometrically coincident **iff they are parallel in $\pi$**. Hence
$$K=\sum_{w}c_w(c_w-1)\le 30(p+1),$$
where $w$ runs over the $p+1$ directions of $\pi$ and $c_w\le6$ is the number of used columns of direction $w$. With this bound, HEAVYDENSE2's selection gives $t=\Theta(p^2)=\Theta(m)=\Theta(n^2)$ for all large $p$, while $X$ stays Sidon including doubles [paper proof]. Script: [heavydense3_k.py](heavydense3_k.py), log: [heavydense3_k.log](heavydense3_k.log).

Notation is that of HEAVYDENSE2: $q=p^2$, $F=\mathbb F_{q^2}$, $\theta\notin\mathbb F_q$, $\pi=\mathbb F_p+\mathbb F_p\theta$, and $\ell=c_\ell\ell_0$ for a column $\ell$. A column is $\ell=Z_k+\mathbb F_q w$ with $w$ a $\pi$-direction, and $L_\ell:=\pi\cap\ell=Z_k+\mathbb F_p w$ is an $\mathbb F_p$-line of $\pi$ not through $0$. *Coincident* means $\rho(\pi\cap\ell)=\pi\cap\ell'$ with $\rho=c_{\ell'}/c_\ell$, i.e. $\{P/c_\ell\}=\{P'/c_{\ell'}\}$ as $p$-point sets.

## 1. Proof [paper proof]

**Lemma A (stabiliser of $\pi$).** If $\rho\in F^*$ and $\rho\pi\subseteq\pi$, then $\rho\in\mathbb F_p^*$.

*Proof.* $\rho=\rho\cdot1\in\pi$, so $\rho=a+b\theta$ with $a,b\in\mathbb F_p$. Also $\rho\theta=a\theta+b\theta^2\in\pi$. If $b\ne0$ then $\theta^2\in\mathbb F_p+\mathbb F_p\theta$. Then $\theta$ is a root of a degree-2 polynomial over $\mathbb F_p$, so $\theta\in\mathbb F_{p^2}=\mathbb F_q$, a contradiction. So $b=0$ and $\rho=a\ne0$. ∎

**Lemma B (coincident ⇔ parallel).** Let $\ell\ne\ell'$ be used columns (the used columns are distinct lines of $\pi$: a geometric line lying in two pencils is a join $Z_iZ_j$, which carries no wheel). Then $\ell,\ell'$ are coincident iff $L_\ell\parallel L_{\ell'}$. In that case $\rho=c_{\ell'}/c_\ell\in\mathbb F_p^*\setminus\{1\}$ and $L_{\ell'}=\rho L_\ell$ (a homothety of $\pi$ centred at $0$).

*Proof.* (⇒) This uses the geometric fact $\rho(\pi\cap\ell)=\pi\cap\ell'$. Write $L_\ell=A+\mathbb F_pB$. Since $0\notin L_\ell$, $A,B$ are $\mathbb F_p$-independent and span $\pi$. Now $\rho A\in L_{\ell'}\subset\pi$, and $\rho B=\rho(A+B)-\rho A\in L_{\ell'}-L_{\ell'}\subset\pi$ because $\pi$ is an $\mathbb F_p$-space. So $\rho\pi\subseteq\pi$, and Lemma A gives $\rho\in\mathbb F_p^*$. Then $L_{\ell'}=\rho A+\mathbb F_pB$ has the same direction $B$. Also $\rho\ne1$, since $L_\ell\ne L_{\ell'}$.
(⇐) Suppose $L_{\ell'}=A'+\mathbb F_pB$ is parallel to $L_\ell$ and distinct from it, and $0\notin L_{\ell'}$. Write $A'=\alpha A+\beta B$. Then $\alpha\ne0$ (else $0\in L_{\ell'}$) and $\alpha\ne1$ (else $L_{\ell'}=L_\ell$). So $\alpha L_\ell=L_{\ell'}$, and $\alpha\ell=\alpha A+\mathbb F_qB=\ell'$. Then $\ell'=(\alpha c_\ell)\ell_0$, and uniqueness of $c_{\ell'}$ (HEAVYDENSE2 §1) gives $c_{\ell'}=\alpha c_\ell$. So $\rho=\alpha$ and $\rho L_\ell=L_{\ell'}$. ∎

**Theorem.** $K=\sum_w c_w(c_w-1)\le 6\cdot5\cdot(p+1)=30(p+1)$.

*Proof.* By Lemma B, the ordered coincident pairs are the ordered pairs of distinct used columns with the same direction. Each pencil has at most one column per direction, so $c_w\le6$, and there are $p+1$ directions. ∎

**Per-wheel form.** A residue collision on a coincident pair $(\ell,\ell')$ is $P'=\rho P$ with $\rho\in\mathbb F_p^*$. Fix a wheel $P$ and one of its 6 columns $\ell\ni P$. There are at most 5 parallel used columns $\ell'$, and each fixes $\rho$, hence $P'$. So each wheel has at most $30$ coincident-pair collision partners, and these collisions number at most $30V$ in total.

## 2. Consequence: HEAVYDENSE2 §3 holds unconditionally [paper proof]

Let $d$ denote conflict degree. By HEAVYDENSE2's Lemma and the Theorem,
$$\sum_i d_i\ \le\ \sum h(h-1)\ \le\ n_0(n_0-1)+\min\bigl((p-1)K,\ 30V\bigr)\ \le\ 36(p+1)^2+30(p^2-1).$$
With $V\ge p^2-21p-1$ (HEAVYDENSE2 §2), the average degree is $\bar d\le 66+O(1/p)$. Caro–Wei for the min-degree greedy then gives $t\ge V/(1+\bar d)\ge(1-o(1))\,p^2/67$. With $M\le62p^4$ ($m<\sqrt{62}\,p^2$) and $n\le6(p+1)$:
$$t\ \ge\ (1-o(1))\,\frac{m}{528},\qquad t\ \ge\ (1-o(1))\,\frac{n^2}{2412}.$$
So $t=\Theta(m)=\Theta(n^2)$ for all large $p$, with $D'$ Sidon including doubles and $X$ Sidon including doubles in $\mathbb Z$. For $D'$ this is HEAVYDENSE2 §2's carry argument, whose swapped case uses only the centres. For $X$ it is §1: the residues are injective after the selection. HEAVYDENSE §4 item 2 asks about arbitrary constants $c,c'$ ($t\ge cm$, $t\ge c'n^2$), so $\Theta$ is all it needs. **Caveat on constants:** the specific constants $t\ge m/200$ and $t\ge n^2/400$ of HEAVYDENSE2 are asserted only on its computed rows. The Caro–Wei constants above ($1/528$, $1/2412$) are what is proved for all large $p$. The greedy does better in practice: at $p=47$ the greedy picks $t=127$ while the Caro–Wei bound (with $n_0(n_0-1)+30V$) gives $17.5$.

The asymptotic consequence of HEAVYDENSE2 §5 item 1 is therefore **unconditional**. For general bases, the core hypotheses (wheel sites, Sidon $D'$, (U), (P), $t=\Theta(m)=\Theta(n^2)$) do not force any stray load for all large $p$. An $o(m)$ wheel bound must use CHAIN2's helper/booster constraints, the specific ruler $D'$, or the dynamics. The helper/booster branch stays **[open]**.

## 3. Exact computation [exact computation]

`python3 -IB heavydense3_k.py 17 19 23 29 31 37 41 43 47 > heavydense3_k.log` (≈3.5 min, stdlib only, stdout deterministic). The script imports `quartic_field` from heavydense2.py and rebuilds HEAVYDENSE2's construction verbatim. For $p\le37$ it asserts that $(V,n_0,K)$ equal the values in heavydense2.log. For each $p$ it asserts:

- (S) $\{\rho\in\pi\setminus0:\rho\theta\in\pi\}=\mathbb F_p^*$ (Lemma A; $\rho\pi\subseteq\pi$ forces $\rho\in\pi$);
- the used columns are distinct lines of $\pi$;
- (C) the set of geometrically coincident ordered pairs equals the set of ordered parallel pairs; for each such pair, $\rho=c_{\ell'}/c_\ell\in\mathbb F_p^*\setminus\{1\}$ and $\rho(\pi\cap\ell)=\pi\cap\ell'$ (Lemma B);
- $c_w\le6$, $K=\sum_wc_w(c_w-1)\le30(p+1)$ (Theorem);
- at most 30 coincident collision partners per wheel, and $\sum h(h-1)\le n_0(n_0-1)+30V$;
- the min-degree greedy size satisfies $t\,(V+n_0(n_0-1)+30V)\ge V^2$.

| p | V | n₀ | K | 30(p+1) | K/p | max coincident partners | greedy t |
|---|---|---|---|---|---|---|---|
| 17 | 62 | 72 | 246 | 540 | 14.47 | 14 | 13 |
| 23 | 177 | 108 | 410 | 720 | 17.83 | 20 | 24 |
| 31 | 442 | 156 | 646 | 960 | 20.84 | 24 | 51 |
| 37 | 725 | 192 | 826 | 1140 | 22.32 | 26 | 77 |
| 41 | 956 | 216 | 934 | 1260 | 22.78 | 27 | 96 |
| 43 | 1077 | 228 | 1022 | 1320 | 23.77 | 28 | 106 |
| 47 | 1360 | 252 | 1110 | 1440 | 23.62 | 28 | 127 |

The observed growth of $K/p$ in HEAVYDENSE2 §3 is the histogram of $c_w$ filling up as $n_0\to6(p+1)$: at $p=47$, 27 of the 48 directions already carry all 6 columns. The limit is $K/p\to30$.

Claim labels: §1 and §2 [paper proof]; §3 [exact computation]. The helper/booster branch of HEAVYDENSE §4 item 2 is [open], as before.
