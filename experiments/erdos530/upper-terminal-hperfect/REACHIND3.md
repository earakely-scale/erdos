# REACHIND3: the ordinary stage before INDUCED_TERM2's final-table inputs is idle (Erdős #530, BOUND P5g, t-79346db55d)

This answers the Reachability line of [INDUCED_TERM2.md §6](INDUCED_TERM2.md), for the stage just before the final refinement. It is the per-row replay that [REACHIND.md](REACHIND.md) did for INDUCED_TERM's $F(5,13)$/$F(5,15)$ hosts, together with a paper proof that applies [REACHIND2.md](REACHIND2.md)'s lemma. The refiner is the accepted `reach_fastrefine.refine`, unchanged. [Script](reachind3.py) · [Log](reachind3.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
- **Option (c), for every final-table host at level $L\ge11$ [paper proof].** This covers any core and any label list, not only $F(a,b)$. Under REACHMOB's handoff ($M=L^{16}$, ordinary level $\ell=L^2$), the ordinary stage is idle. It stops on its first eligibility test with $F=E=\varnothing$ and returns $F_1\cup U_1=C$. So the final refinement receives INDUCED_TERM2's input unchanged, and INDUCED_TERM2 §3 applies to it as written.
- **Option (a), on every INDUCED_TERM2 row [exact computation].** That is both final-table rows (INDUCED5 $F(21,23)$ at $L=7$, the smallest final input with $|C|=4{,}661$, and INDUCED_B $F(21,23)$ at $L=9$, the largest with $|C|=10{,}329$), so both placements. The six ordinary-table hosts are replayed too. All eight are idle. For $L\le10$ the paper bound does not apply, and the rows meet the explicit criterion (2) below instead.
- **Option (b) does not arise.** No row has a rule that fires in the ordinary stage.

## 1. Setting

The final-table host at level $L$ is INDUCED_TERM2 §1's $C=X\cup\text{pads}\cup I\cup\{\delta\}\subset[1,L^{16}]$ after the shift. Here $m_c=(16L^2-\mathrm{single}_c)_+$, and condition (1) holds with the final table:
$$\Delta<L,\qquad R<16L^2,\qquad (n-1)R<3072L^3,\qquad 4(H+\Lambda)<A.$$
REACHMOB's handoff with $M=L^{16}$ takes $m=\sqrt M=L^8$ and $\ell=\lceil m^{1/4}\rceil=L^2$. The ordinary stage therefore runs at the thresholds $(L^2,L^2,L^4,L^4,L^6)$, and the final stage runs at $L$ on what the ordinary stage returns. Both stages use the same Sidon target $I$. The script asserts $(\ell-1)^8<M\le\ell^8$ and $(L-1)^{16}<M\le L^{16}$.

## 2. Theorem [paper proof]

*Let $C$ be an INDUCED_TERM2 final-table host at level $L$, so that (1) holds. The ordinary stage at $\ell=L^2$ is idle whenever*
$$R+32L^2<L^4\quad\text{and}\quad (n-1)(R-2)+6\Delta(16L^2+1)<3L^6. \tag{2}$$
*(2) holds for every $L\ge11$. With $\Delta\le3$, as for $F(a,b)$, the second clause reads $(n-1)(R-2)+18(16L^2+1)<3L^6$.*

*Proof.* We apply REACHIND2's lemma with $Q=\varnothing$.

**No stray four-sets: (S2), (S4) and (S1\*) hold with $\sigma_P=\sigma_V=0$.** INDUCED_TERM2's Lemma 3 says $\delta$ lies in no four-set, which is (S2). The deepest recorded pair has the least site, $f_K=-5^{K-1}A$. More generally, $f_i$ lies below every non-recorded site (they have $|y|\le H<A/4$) and below the sites of the shallower pairs, which gives (S4). Lemma 2 says a four-set with a recorded site is $\mathrm{rec}(c)$ plus a completion of $c$, which is (N1).

A four-set inside $X\cup$pads that meets a pad contains both sites of that pad (Lemma 4: every index occurs with both signs). A sum pad $(s-Bt,Bt)$ must have both its sites on one side, since the digits $-t,+t$ cancel only there. A length pad $(Bt,Bt+d)$ must have its sites on opposite sides. So the other two sites have sum $s$, or difference $d$. If they are a pad, it is a pad of the same label: a sum pad and a length pad cannot share a four-set, since one fills a side and the other needs both sides. If they lie in $X$, they form an $X$-pair carrying the label, using the digit argument of Lemma 2. Either way the four-set is (N2). Every remaining four-set lies in $X$, which is (N3).

So every four-set is normal, and (S1\*) is vacuous. This is REACHIND2 §5's remark, now resting on INDUCED_TERM2, which is accepted.

**The load hypotheses with $Q=\varnothing$.** (G0) is vacuous. (G1): $\Delta<L\le L^2$. (Grec): by REACHIND2 §2 with $\sigma=0$, a pair (recorded site, other site) has load $\le2<L^4$. The remaining conditions use three facts:
- the $X$-pairs carrying a label $c$ all have one sum or one difference, so $x_c\le\max(r_s,r_d)<R$;
- $m_c\le16L^2$;
- an $X$-pair carries at most two labels.

Hence
- $D_c=x_c+m_c<R+16L^2$, and $Q=\varnothing$ needs $D_c<L^4$;
- $P^*=\max\bigl(2,\max_cD_c,\max_e(R-2+\sum_{c\in\ell(e)}(m_c+1))\bigr)\le R+32L^2$, so (G2) needs $P^*<L^4$;
- $3V^*\le\max\bigl(3\max_cD_c,\ (n-1)(R-2)+3\cdot2\Delta(16L^2+1)\bigr)$, so (G3) needs $V^*<L^6$.

Condition (2) gives all three. Then the lemma's idle case gives one step, $F=E=\varnothing$ and $U=C$.

**$L\ge11$.** Using $R<16L^2$, the first clause follows from $48L^2\le L^4$, which holds for $L\ge7$. For the second clause, $(n-1)(R-2)<3072L^3$ by (1), and $6\Delta(16L^2+1)\le6(L-1)(16L^2+1)<96L^3$ because $\Delta\le L-1$. The total is below $3168L^3\le3L^6$ exactly when $L^3\ge1056$, that is, when $L\ge11$. $\square$

**Why $L\le10$ is not automatic.** At $L=10$, the ordinary $T_5=L^6=10^6$ is smaller than the final $T_5=1024L^3=1.024\cdot10^6$. So (1) bounds the core's vertex load only by the final threshold, and (2) has to be checked on the row.

## 3. The rows [exact computation]

`reachind3.py` rebuilds each INDUCED_TERM2 host with `induced_term2.level`/`plan`, unchanged, and asserts that $|C|$ equals the value in `induced_term2.log`. It enumerates all additive four-sets of $C$ and asserts:
- the dummy is in none;
- every four-set is (N1), (N2) or (N3), so none is stray;
- every pad carries only its own label;
- each recorded pair's load is exactly $D_c$, and every other pair through a recorded site has load $\le2$;
- $Q=\varnothing$, (G1), (G2), (G3), the bounds measured load $\le P^*,V^*$, and criterion (2).

It then runs `refine` at the ordinary table and level $\ell=L^2$ with `check=True`, and asserts that it takes 1 step with $F=E=\varnothing$ and $U=C$.

| INDUCED_TERM2 row | table | $L$ | $\ell$ | $\lvert C\rvert$ | four-sets N1 / N2 / N3 | $D_c$ | $P^*$ vs $\ell^2$ | $V^*$ vs $\ell^3$ | initial max pair / vertex load |
|---|---|---:|---:|---:|---|---|---|---|---|
| INDUCED_B $F(21,23)$ | **final** | 9 | 81 | 10,329 | 5,186 / 3,358,855 / 1,504 | 1296, 1297, 1296, 1297 | 2,615 < 6,561 | 5,657 < 531,441 | 2,593 / 5,349 |
| INDUCED5 $F(21,23)$ | **final** | 7 | 49 | 4,661 | 2,352 / 920,144 / 2,152 | 784, 784, 784 | 827 < 2,401 | 2,997 < 117,649 | 795 / 2,493 |
| INDUCED_B $F(21,23)$ | ordinary | 9 | 81 | 609 | 326 / 12,745 / 1,504 | 81, 82, 81, 82 | 185 < 6,561 | 797 < 531,441 | 163 / 489 |
| INDUCED_B $F(25,27)$ | ordinary | 9 | 81 | 601 | 326 / 12,599 / 2,474 | 81, 82, 81, 82 | 189 < 6,561 | 987 < 531,441 | 163 / 564 |
| INDUCED_B $F(31,41)$ | ordinary | 12 | 144 | 1,085 | 578 / 40,541 / 6,606 | 144, 145, 144, 145 | 328 < 20,736 | 1,971.7 < 2,985,984 | 289 / 1,061 |
| INDUCED5 $F(21,23)$ | ordinary | 9 | 81 | 443 | 243 / 9,056 / 2,152 | 81, 81, 81 | 124 < 6,561 | 888 < 531,441 | 92 / 384 |
| INDUCED5 $F(27,29)$ | ordinary | 11 | 121 | 671 | 363 / 20,618 / 4,764 | 121, 121, 121 | 179 < 14,641 | 1,465 < 1,771,561 | 135 / 612 |
| INDUCED5 $F(33,45)$ | ordinary | 14 | 196 | 1,099 | 588 / 54,881 / 13,811 | 196, 196, 196 | 282 < 38,416 | 2,852.7 < 7,529,536 | 211 / 1,135 |

Every row is idle, so the refiner's end loads are the initial loads in the last column, all below $\ell^2$ and $\ell^3$.
- **Final-table rows.** These are the final-refinement inputs. The ordinary stage passes $C$ on unchanged, so the final stage is exactly INDUCED_TERM2's own run on $C$: same $C$, $I$, level and table. Its row in `induced_term2.log` (4 or 3 rule-4 "Yes", $F=I$, $G[X]=F(a,b)$ as one component) is therefore the second stage of the chain, and it is not rerun here.
- **Ordinary-table rows.** These hosts are not final-stage inputs: their pads target the ordinary $T_4=L^2$ at level $L$. They are replayed at $\ell=L^2$ only for completeness, as the ordinary stage of $M=L^{16}$. Their final stage would not reproduce INDUCED_TERM2's ordinary-table run.

## 4. Scope and what stays open

- **[open]** $F(a,b)$ final hosts at levels $4\le L\le10$ other than the two rows. Criterion (2) is explicit and cheap to check per pair, needing only $n$, $R$ and $\Delta$, but no sweep over all such pairs is done here. At $L\le5$, $D_c\ge L^4$ is possible, so $Q\neq\varnothing$; REACHIND2's lemma would then also need (G0). **Update (P5i):** [REACHIND5.md](REACHIND5.md) sweeps every such pair (complete finite set, [paper proof] + [exact computation]): no pair has $L(a,b)\le5$; (2) holds on 85,921 of the 86,842 hosts; 921 INDUCED5 hosts at $L(a,b)=8$ fail clause 2 (Q empty) and stay [open], each passing (2) at $L=9,10$.
- Full-chain reachability from $[1,M]$ (P8h's kind) is out of scope, as in the task. The (T0)–(T5) checks on the final output are INDUCED_TERM2's.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind3.py | cmp - reachind3.log     # 242 s wall, peak RSS 15.1 GB (the final INDUCED_B row dominates)
```
It uses the standard library, plus NumPy/SciPy through `induced_term` → `mobterm` → `ep` at import. It imports `reach_fastrefine`, `induced_term2`, `induced` and `induced_term` unchanged, with nothing copied: the host is assembled from `induced_term2.level`'s plan and tied to `induced_term2.log` by $|C|$. It is deterministic, prints timings on stderr only, and refuses to run without assertions. `python3 -B reachind3.py INDUCED5:21,23:final` runs one row. `induced_term2.py` and its log are unchanged.
