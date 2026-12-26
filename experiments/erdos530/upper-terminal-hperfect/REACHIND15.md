# REACHIND15: a core with $\Gamma\ge R$ and a mixed queried set that runs cleanly below $\ell^2$; Theorem B can never see it, a one-term sharpening does (Erdős #530, BOUND P5t, t-2393b64a33)

This takes up the [open] line of [REACHIND13.md §4](REACHIND13.md): is there a core with $\mu_q\ge\min(r_s,r_d)-2$ that also satisfies (H), (Z-free) and (G1), and does it give a mixed $Q^*$ meeting Theorem B? Notation is REACHIND12 §1–2 and REACHIND13 §1–2. The layout is `reachind.active_layout` (unchanged) at $T=T_4^{\rm lay}$, $M=26^8$, spacing $\beta=149$, $\ell=26$, $\ell^2=676$. Labels are in depth order, $c_K$ deepest. [Script](reachind15.py) · [Log](reachind15.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: outcome (a) for the core. Theorem B as stated does not apply to it, and cannot apply to any core below $\ell^2$.**
- **The core [exact computation].** $X=\{2,4,5,6,7\}$ with labels $c_1,\dots,c_4=$ len 1, sum 12, sum 6, len 2. It has $r_s=2$, $r_d=3$, $R=5$, $\mu_{c_4}=2=\min(r_s,r_d)$ and $\Gamma=5=R$. (H), (Z-free) and (G1) hold at every tested $T\in\{673,674,675\}$. $G[X]$ is connected and not bipartite.
- **Theorem F [paper proof].** Let $T<\ell^2$ and $x_c<\ell^2$ for all $c$. If $Q^*\ne\varnothing$, then (NQ\*) and (G2\*) never both hold. So Theorem B with a nonempty $Q^*$ covers only $T\ge\ell^2$, where $Q^*$ is all labels. No core is a witness for REACHIND13's question as posed, whatever its $\mu$ and $\Gamma$.
- **Why, and the repair: Theorem B′ [paper proof].** (G2\*) also charges X-pairs that the queried labels have already turned into edges, and those have live load 0. Dropping them gives a weaker sufficient condition (G2′) with the same conclusion.
- **Witness for Theorem B′ [exact computation].** On the core above at $T=674$, $Q^*=\{c_4\}$ is mixed and down-closed, and all hypotheses of Theorem B′ hold. The unchanged refiner makes the one predicted query, answers no rule-4 "No", puts no edge on a recorded site and stops REACHIND-shaped. So layout thresholds strictly between idle and active **are** usable on some cores.
- **The old cores stay excluded [exact computation].** On REACHIND13's 44 cores, none of the 26 mixed runs meets (G2′).

## 1. The core [exact computation]

| label (depth order) | X-pairs | $x_c$ | $\mathrm{single}_c$ | $\mu_c$ |
|---|---|---|---|---|
| $c_1$ = len 1 | 45, 56, 67 | 3 | 3 | 0 |
| $c_2$ = sum 12 | 57 | 1 | 0 | 1 |
| $c_3$ = sum 6 | 24 | 1 | 0 | 1 |
| $c_4$ = len 2 | 24, 46, 57 | 3 | 1 | 2 |

$\Gamma=\mathrm{single}_{c_1}+\mu_{c_4}=3+2=5=R$. On the layout there are no R-strays through any recorded pair ($s^\circ=0$), and $\Delta=3$. Also $\beta\notin|\Lambda|$, so there are no P-strays (REACHIND10 Theorem 3).

| $T$ | $\mathrm{live}_{c_1},\dots,\mathrm{live}_{c_4}$ | $Q^*$ | (NQ\*) | (G2\*) max | (G2′) max | refiner |
|---|---|---|---|---|---|---|
| 673 | 673, 674, 674, 675 | $\varnothing$ | – | – | – | not run (idle side of Corollary E) |
| 674 | 674, 674, 674, 676 | $\{c_4\}$ | holds | 678, fails | 675, **holds** | queries $\{c_4\}$, 676 edges, clean |
| 675 | 675, 675, 675, 677 | $\{c_4\}$ | holds | 679, fails | 676, fails | queries $\{c_4\}$, 677 edges, clean |

"Clean" means: 2 steps, no removal, no edge on a recorded site, no rule-4 "No", and edge set equal to the completions of $c_4$. The output therefore induces on $X$ only the three len-2 pairs, not all of $G[X]$, as it must for a mixed $Q^*$. The row $T=675$ shows that (G2′) is still only sufficient.

**A family (combinatorial data only) [paper proof].** Let $X=\{\pm5^i:1\le i\le n\}$, $n\ge2$, with labels len $20$, len $2\cdot5^i$ ($i\le n$) and, deepest, $q=$ sum $0$.
- Pair sums and differences are $\pm5^i\pm5^j$. Base-5 representations with digits in $\{-2,\dots,2\}$ are unique, so sum 0 occurs $n$ times, every other sum once, the lengths $5^i\pm5^j$ ($i>j$) twice, and the lengths $2\cdot5^i$ once.
- So $r_s=n$, $r_d=2$, $\mu_q=n$, $\mathrm{single}_{20}=2$, and $\Gamma\ge n+2=R$. Thus $\mu$ can exceed $\min(r_s,r_d)$ by any amount.
- Let $2\le n\le\ell^2-2$ and $T=\ell^2-n$, so $T\ge2$. If no strays occur, then $Q^*=\{q\}$ and the (G2′) maximum is $\ell^2-1$. It is attained at the pairs of length 20, which do not carry $q$: their term is $R-2+m_{20}+1=n+\max(0,T-2)+1=\ell^2-1$. The upper limit on $n$ is needed. At $n=\ell^2-1$ we have $T=1$ and $m_{20}=0$, so that term is $n+1=\ell^2$ and (G2′) fails.
- `active_layout` requires every label to be below its spacing $\beta=149$, and the label len $2\cdot5^3=250$ is not. So that layout is not available for $n\ge3$. No layout is claimed here for the family.

## 2. Theorem F [paper proof]

**Theorem F.** Assume (H) and (Z-free), $T<\ell^2$, and $1\le x_c<\ell^2$ for every $c$. If $Q^*\ne\varnothing$ and (G2\*) holds, then (NQ\*) fails, at the shallowest queried label.

*Proof.* Under (H) and (Z-free), REACHIND8's theorem says that $(N_Q)$ holds for $Q^*$ iff every stray containing $\mathrm{rec}(q)$, $q\in Q^*$, meets a deeper queried recorded pair, i.e. iff $s_q=0$ for every $q\in Q^*$. Let $q$ be the shallowest label of $Q^*$. We show $s_q\ge1$. Recall $m_c=\max(0,T-\mathrm{single}_c)$, so $D_c=\max(x_c,T+\mu_c)$, and $\mathrm{live}_q=D_q-b_q+s_q\ge\ell^2$.

If $D_q=x_q<\ell^2$, then $s_q\ge1$ at once. So let $D_q=T+\mu_q$. Each of the $\mu_q$ doubly-labelled X-pairs of $q$ carries exactly one other label, of the other kind. Call these labels the partners of $q$.
- **Every partner is queried.** The partners are deeper than $q$, since $q$ is shallowest. So all $\mu_q$ pairs are already edges and $b_q=\mu_q$. Then $T+s_q\ge\ell^2$, hence $s_q\ge\ell^2-T\ge1$.
- **Some partner $d$ is unqueried.** Let $e$ carry $q$ and $d$. Since $\sigma_P\ge0$, the $e$-term of (G2\*) gives $R-2+m_d+1<\ell^2$, so $T-\mathrm{single}_d\le m_d\le\ell^2-R$. The pair $e$ is not single for $d$, so $\mathrm{single}_d\le x_d-1\le r_{\mathrm{kind}(d)}-1$. As $R=r_{\mathrm{kind}(q)}+r_{\mathrm{kind}(d)}$, this gives $T\le\ell^2-r_{\mathrm{kind}(q)}-1$. With $\mu_q\le x_q\le r_{\mathrm{kind}(q)}$ we get $s_q\ge\ell^2-T-\mu_q+b_q\ge1$. $\square$

For $T\ge\ell^2$ every label has $D_c-b_c\ge T+\mu_c-b_c\ge\ell^2$, so $Q^*$ is all labels. Hence, when $x_c<\ell^2$, Theorem B's three hypotheses leave exactly two regimes: $Q^*=\varnothing$, or $T\ge\ell^2$ (REACHIND9 Theorem 2). In REACHIND13's terms, Theorem C is a true necessary condition, but $\Gamma\ge R$ is far from sufficient.

## 3. Theorem B′ [paper proof]

Keep REACHIND12's standing assumptions for Theorem B: (H), (Z-free), (S2), (S4), (C3-act), (G1) and $3(2K-1)<\ell^2$. Put

$$P'=\sigma^{\rm P}_P+\max\Bigl(2,\ R-2,\ \max_{c\notin Q^*}(D_c-b_c(Q^*)),\ \max_{e\subset X,\ \varnothing\ne\ell(e),\ \ell(e)\cap Q^*=\varnothing}\bigl(R-2+\textstyle\sum_{c\in\ell(e)}(m_c+1)\bigr)\Bigr).$$

**Theorem B′.** Theorem B holds with (G2\*) replaced by **(G2′)** $P'<\ell^2$.

*Proof.* Theorem B's proof uses (G2\*) only after the last query, to show that rule 4 is not eligible on any remaining pair. The edges at that point are the completions of $Q^*$. Loads count edge-free four-sets.
- **An X-pair $e$ with $\ell(e)\cap Q^*\ne\varnothing$** is an edge. Every four-set containing it is dead, so its load is 0. This is the term dropped from (G2\*).
- **Any other X-pair** has at most $R-2+\sum_{c\in\ell(e)}(m_c+1)$ normal four-sets (REACHIND2 §2). No R-stray passes through a pair inside $X\cup P$ (REACHIND9 Lemma 3(iii)), so its strays number at most $\sigma^{\rm P}_P$.
- **A pad of $c\notin Q^*$** has $D_c-b_c(Q^*)$ live normal four-sets, and again only P-strays. A pad of $c\in Q^*$ is an edge.
- **$\mathrm{rec}(c)$ with $c\notin Q^*$** had live load $\mathrm{live}_c<\ell^2$ at $c$'s turn, and loads never rise.
- **Other pairs with a recorded site** have load $\le3(2K-1)<\ell^2$ (REACHIND9 Lemma 3(i)).
- **Remaining pairs inside $X\cup P$** (a pad site with a site outside its pad) have at most 2 normal four-sets, plus P-strays.

So rule 4 is ineligible. The rest of the proof, including rule 5 under (G3\*), is unchanged. $\square$

**What replaces Theorem C.** Let $c\notin Q^*$ have an X-pair with no queried label, and let $\mathrm{single}_c\le T$. Then (G2′) still gives $\mathrm{single}_c\ge R-(\ell^2-T)$, by Theorem C's computation. A label all of whose X-pairs carry a queried label gives no such constraint. In §1 those are $c_2$ and $c_3$, which are the labels that broke (G2\*).

**Hypotheses on the witness at $T=674$.** The script asserts:
- (H), with $4B=17{,}276{,}527{,}364<A=17{,}402{,}255{,}381$, and (Z-free), by checking every pair of $X\cup P$;
- (G1), with $\Delta=3$; the in-scope condition behind (C3-act); and $3(2K-1)=21<676$;
- $\sigma^{\rm P}=0$, from $\beta\notin|\Lambda|$;
- (NQ\*) and (G2′), with $P'=675$;
- (G3\*), with $V^{**}\le2023+3\binom83=2191<17{,}576$.

(S2) and (S4) are properties of `active_layout` (REACHIND2 §1, REACHIND9).

## 4. Exact computation [exact computation]

`reachind15.py` has five parts.
1. The core of §1 on `active_layout` at $T=673,674,675$.
2. The family's data for $n=2,\dots,8$.
3. Theorem F, tested as a statement about the counts. It takes every $T\in[\ell^2-\max\mu-2,\ell^2-1]$, **every** stray vector $s\in\{0,1,2\}^K$ and $\sigma_P=0$, on three groups. There is no violation. The last column counts runs with a mixed $Q^*$, $s=0$ on $Q^*$ and (G2′).

| group | runs | $Q^*\ne\varnothing$ | of these, (G2\*) holds (always with $s_q\ge1$) | (G2′) holds, mixed, $s=0$ on $Q^*$ |
|---|---|---|---|---|
| REACHIND13's 44 cores | 5,211 | 4,350 | 651 | 0 |
| the core of §1, all 24 label orders | 7,776 | 6,192 | 1,032 | 112 |
| 1,500 random cores (seed 15) | 135,423 | 114,909 | 27,768 | 45 |

4. REACHIND13's 44 cores with their actual strays (Proposition 1). Of the 26 mixed runs, 6 meet (NQ\*) and 0 meet (G2′).
5. `reachind12.exact` with the refiner unchanged, at $T=674$ and $675$, the two $T<\ell^2$ that Corollary E leaves non-idle.

**A note on `reachind12.exact`.** It contains `assert g2 or tags.get("4no", 0) > 0`, i.e. "if (G2\*) fails, some rule-4 'No' occurs". That was true of REACHIND12's cores, but it is not proved there and it is false here. On both runs exactly this assertion trips, after the refiner has finished. The script records the refiner's return value through a pass-through wrapper, checks that the tripped line is this one and no other, and then checks the recorded output itself. All of `exact`'s earlier assertions pass, including initial loads $=D_c+$ strays and refiner queries $=$ greedy prediction. `reachind12.py` is not modified.

## 5. Scope and what stays open

- **Proved:** Theorem F, Theorem B′ and the family's combinatorial data.
- **[exact computation]:** the core of §1 with its two refiner runs, and the exclusion of the 44 old cores under (G2′).
- **REACHIND12's "Consequence" bullet** (keep $T$ out of the mixed range) stands for the cores tested there. It is not a general rule.
- **[open]:** whether a mixed run can be useful, i.e. whether some core has a mixed $Q^*$ meeting (G2′) whose *queried* part of $G[X]$ is itself not h-perfect. Here it is only the path 2–4–6 and the edge 57.
- **Out of scope:** P-stray counts (P5s), non-down-closed $Q$ in general (P5l).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB reachind15.py | cmp - reachind15.log     # about 2.7 min wall at machine load ~8; two processes, 3.9 GB peak RSS each
```
Standard library, plus NumPy/SciPy at import via `induced_term`. It imports `induced_term`, `reachind`, `reachind10`, `reachind12` and `reachind13` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
