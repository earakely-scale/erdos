# REACHIND7: the ordinary stage is idle on the 921 INDUCED5 level-8 final-table hosts (Erdős #530, BOUND P5k, t-ec7cde28b1)

This closes the **[open]** item of [REACHIND5.md §4](REACHIND5.md): the 921 INDUCED5 $F(a,b)$ final-table hosts at $L(a,b)=8$ that fail clause 2 of [REACHIND3.md](REACHIND3.md)'s criterion (2). The task asked for option (a), a sharper (G3), and that is what this note gives. [Script](reachind7.py) · [Log](reachind7.log)

(Named REACHIND7 because REACHIND6 is taken by the pending P5j t-bd10a985a6, an unrelated note.)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a).**
- **[paper proof]** In REACHIND2's lemma, the (N3) part of the vertex bound $V^*$, which is $(n-1)(R-2)/3$, can be replaced by the exact number $N_3(z)$ of additive four-sets of $X$ through $z$. Call the resulting bound $V^{*\prime}$. It still bounds every initial vertex load, so the lemma holds with (G3') $V^{*\prime}<\ell^3$ in place of (G3).
- **[exact computation]** On all 921 hosts, $Q=\varnothing$, (G1) and (G2) hold, and $V^{*\prime}\le110{,}720<L^6=262{,}144$, with $L=8$ and $\ell=L^2=64$. So REACHIND2's lemma applies in its idle case: the ordinary stage at $\ell=64$ stops after one step with $F=E=\varnothing$ and returns $C$ unchanged. INDUCED_TERM2's final-stage input is passed on as it is, exactly as REACHIND3 §2 concludes for the hosts that meet (2).
- Combined with REACHIND5, **the ordinary stage is idle on every one of the 86,842 $F(a,b)$ final-table hosts with $L(a,b)\le10$**. Together with REACHIND3's $L\ge11$ theorem, this covers every $F(a,b)$ final-table host in REACHIND5's scope (INDUCED_B, and INDUCED5 with $b\ge7$; REACHIND5's two candidates with no level $\le10$ have $L(a,b)\ge11$). Nothing from REACHIND5's list stays open.

## 1. The sharper vertex bound [paper proof]

The setting is REACHIND3 §2's. $C$ is an INDUCED_TERM2 final-table host at level $L$, the ordinary stage runs at $\ell=L^2$, and every four-set of $C$ is (N1), (N2) or (N3), with no stray four-sets ($\sigma_P=\sigma_V=0$). REACHIND3 §2 proves this from INDUCED_TERM2's Lemmas 2–4, using only (1), which holds at $L=L(a,b)$.

**Lemma.** For $z\in X$, the initial load of $z$, meaning the number of four-sets of $C$ through $z$, is at most
$$N_3(z)+\sum_{e\ni z,\ e\in G[X]}\ \sum_{c\in\ell(e)}(m_c+1),\qquad N_3(z)=\sum_{w\in X\setminus\{z\}}\bigl(r(z+w)-1\bigr),$$
where $r(s)=\#\{\{u,v\}\subset X: u\ne v,\ u+v=s\}$.

*Proof.* (N1) and (N2) four-sets consist of a completion of some label $c$ (an $X$-pair carrying $c$) together with $\mathrm{rec}(c)$ or a pad of $c$. Only the completion can contain $z\in X$. The labelled $X$-pairs are exactly the edges of $G[X]$ (INDUCED5 [paper proof], as used in REACHIND5 §2). So these four-sets number at most $\sum_{e\ni z}\sum_{c\in\ell(e)}(m_c+1)$, which is REACHIND2 §2's term, unchanged.

The (N3) four-sets are the additive four-sets inside $X$, that is, 4-sets $\{a,b,c,d\}$ of distinct elements with $a+b=c+d$. Such a set has only one partition into two equal-sum pairs: if also $a+c=b+d$, then $b=c$, and if $a+d=b+c$, then $b=d$. Now take a four-set through $z$. Its equal-sum pair containing $z$ is $\{z,w\}$ with $w\ne z$, and its other pair is one of the $r(z+w)-1$ further pairs with sum $z+w$. Any such pair is disjoint from $\{z,w\}$, since a pair with the same sum that shares an element is the same pair. Conversely, $\{z,w\}$ together with any of those $r(z+w)-1$ pairs gives a four-set through $z$. So the count is exactly $N_3(z)$. $\square$

The other rows of REACHIND2 §2's table do not change: recorded sites and pad sites have load $D_c$. So
$$V^{*\prime}=\max\Bigl(\max_cD_c,\ \max_{z\in X}\bigl(N_3(z)+\textstyle\sum_{e\ni z}\sum_{c\in\ell(e)}(m_c+1)\bigr)\Bigr)\ \ge\ \text{every initial vertex load},$$
and $3V^{*\prime}\le3V^*$, because each four-set through $z$ is counted by its three pairs at $z$, each of which has at most $R-2$ other same-sum or same-difference pairs.

**Corollary.** REACHIND2's lemma holds with (G3) replaced by (G3') $V^{*\prime}<\ell^3$. Its proof (REACHIND2 §3, final paragraph) uses $V^*$ only as an upper bound on live vertex loads, and loads never rise. This needs $Q=\varnothing$, (G1), (Grec) and (G2) as before. REACHIND3 §2 proves (Grec) for every INDUCED_TERM2 host with $Q=\varnothing$.

## 2. The 921 hosts [exact computation]

`reachind7.py` takes the following steps.
1. **The failing set.** It recomputes REACHIND5's FAIL set and asserts that it equals the 921 `FAIL` lines of [reachind5.log](reachind5.log). A host that fails clause 2 at $L=8$ has $R\le16\cdot64-1$. So $(n-1)\cdot1021+18\cdot1025\ge3\cdot8^6$, which gives $n\ge754$ **[paper proof]**. It also satisfies REACHIND5's necessary conditions (N1)+(N2) at $L=8$ (REACHIND5 §2 lemma, since (1) holds at $L(a,b)=8$). The script runs `reachind5.exact` (unchanged) on the 1,786 INDUCED5 candidates (`reachind5.candidates`, unchanged) with $n\ge754$ that meet `reachind5.necessary(...,8)`, and keeps those with $L(a,b)=8$ that fail `reachind5.crit2`.
2. **$N_3(z)$ on each host.** It builds $X$ with `induced_term2.row` and computes $N_3(z)$ for every $z\in X$ from the sum-representation array. That array is an exact int64 convolution, done after translating $X$ to start at 0, which leaves four-sets unchanged. Two cross-checks are asserted: $\sum_zN_3(z)=4\sum_s\binom{r(s)}2$, and $\max_s r(s)$ equals reachind5's $r_s$.
3. **The formula against brute force.** It asserts that $N_3(z)$ equals a brute-force four-set count through each $z$ on seven small INDUCED5 rows, $F(5,7)$ to $F(21,23)$.
4. **The lemma's hypotheses on each host.** From the edges of `induced.family` and their labels (`reachind5.carried`) it computes $\mathrm{deg\_term}(z)$, $D_c=x_c+m_c$ and $P^*$. It asserts $Q=\varnothing$ ($D_c<\ell^2$), (G1) $\Delta<\ell$, (G2) $P^*<\ell^2=4096$, $V^{*\prime}\le V^*$ and (G3') $V^{*\prime}<\ell^3=262{,}144$.

| quantity over the 921 hosts | min | max |
|---|---:|---:|
| $\max_z N_3(z)$ | 100,162 | 110,285 |
| REACHIND3's $(n-1)(R-2)/3$ term | 256,020 | 280,775 |
| $\max_z\mathrm{deg\_term}(z)$ | 2,247 | 2,319 |
| $V^{*\prime}$ (vs $\ell^3=262{,}144$) | 100,652 | **110,720** |
| REACHIND3's $V^*$ | 258,305 | 283,022 |

$D_c=(1024,1024,1024)$ on every host, and $P^*\le2042<4096$. The largest $V^{*\prime}$, 110,720, is at $F(377,437)$, a margin of 151,424. The coarse term overestimates $\max_zN_3$ by at least a factor of 2.4. The sites are far from Sidon: $r_d$ is about 750 and $r_s$ about 200–280. Even so, every $N_3(z)$ is well under half of $(n-1)(R-2)/3$.

Option (b) is therefore not needed: no replay was run.

## 3. Scope

- The ordinary stage here is the one just before the final refinement, under REACHMOB's handoff ($M=L^{16}$, $\ell=L^2$), as in REACHIND3. Full-chain reachability from $[1,M]$ (P8h) and the 7^i hosts (P5h/P5j) remain out of scope.
- No Lean changes.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind7.py | cmp - reachind7.log     # 44–94 s wall at load ~7, peak RSS 85 MB
```
The script imports `reachind5`, `induced_term2` and `induced` unchanged, with nothing copied; NumPy is the only non-stdlib dependency. It is deterministic, prints timings on stderr only, refuses to run without assertions, and ends with `ALL CHECKS PASSED`.
