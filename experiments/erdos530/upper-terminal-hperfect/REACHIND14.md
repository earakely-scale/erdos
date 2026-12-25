# REACHIND14: a residue-aware P-stray count for the active pad layout (Erdős #530, BOUND P5s, t-2ead8177fd)

This takes up the first [open] item of [REACHIND11.md](REACHIND11.md) §1: a count that uses the exact residue condition $r_1+r_2-r_3-r_4=\kappa$ inside the label blocks, to close the 10–32× gap between $W^*$ (Theorems 4/4′) and the exact loads $\sigma^{\rm P}_V$. Notation is REACHIND11 §1 (types $t=(c,k)$, admissible ordered configurations $\tau$, blocks $B_c$) and REACHIND10 (Lemma 6, $r_j=j^2\bmod p$). [Script](reachind14.py) · [Log](reachind14.log)

Labels: **[paper proof]**, **[exact computation]**, **[heuristic]**, **[open]**.

**Answer: (a).**
- **Theorem 5 [paper proof].** For a pad site $v$ of type $t_v$ at index $j_v$,
  $$\mathrm{load}(v)=\tfrac14\sum_\tau R_\tau(j_v)=:W'(v),$$
  where $R_\tau(j_1)$ counts index triples $(j_2,j_3,j_4)\in B_{c_2}\times B_{c_3}\times B_{c_4}$ with $j_1+j_2=j_3+j_4$, the **exact** residue condition $r_{j_1}+r_{j_2}-r_{j_3}-r_{j_4}=\kappa(\tau)$, and no repeated site ($j_2=j_1$ is excluded when $t_2=t_v$, and $j_3=j_4$ when $t_3=t_4$). Set $W'(t)=\max_{j\in B_c}W'(\cdot)$ over the block of type $t$, so $\sigma^{\rm P}_V=W'^*:=\max_tW'(t)$. $R_\tau$ depends only on the label blocks, $p$ and $\kappa$, not on the site values.
- **Corollary 5a [paper proof]: Theorem 4 halves.** $\mathrm{load}(v)\le\tfrac12W(t_v)$, so $\sigma^{\rm P}_V\le\tfrac12W^*\le\tfrac14T_4^{\rm lay}C^*$. REACHIND11's proof counts two ordered tuples per four-set. There are four, because the global sign flip ("+"↔"−" items, $\kappa\to-\kappa$) gives a second admissible description (§1). In REACHIND11's Corollary, the sufficient condition becomes $C^*\le4\ell-1-\lceil4\lfloor(n-1)(R-2)/3\rfloor/\ell^2\rceil$. At $\ell=26$ with core term $\le140$ that is $C^*\le102$, up from 50.
- **[exact computation]** On REACHIND11's five cores ($\beta=149$, $T_4=676$), the script asserts $4\,\mathrm{load}(v)=\sum_\tau R_\tau(j_v)$ for **every** pad site. Hence $W'^*=\sigma^{\rm P}_V$, which is a factor 1, inside the task's 3. It also asserts $2\,\mathrm{load}(v)\le W(t_v)$. The same assertions pass at $T_4\in\{30,50\}$ against REACHIND10's brute force.

  | core (labels) | $N$ | $p$ | $W^*$ (4′) | $W^*/2$ (5a) | $W'^*$ (Thm 5) | $\sigma^{\rm P}_V$ |
  |---|---|---|---|---|---|---|
  | INDUCED_B; R112, R117, T37, T112 | 2688 | 2689 | 5,392 | 2,696 | 168 | 168 |
  | INDUCED5; T74, T75 | 1352 | 1361 | 2,704 | 1,352 | 266 | 266 |
  | INDUCED5; T51, T100 | 1349 | 1361 | 1,346 | 673 | 115 | 115 |
  | INDUCED5; T100, R50, R99 | 2025 | 2027 | 1,350 | 675 | 86 | 86 |
  | INDUCED5; R19, R56, R112 | 2023 | 2027 | 0 | 0 | 0 | 0 |

- **Where the gap goes [exact computation].** Fix the worst index $j$ of the type maximising $W$. Theorem 4′ charges $\min(|B_{c_3}|,|B_{c_4}|,2|B_{c_2}|)$ per $\tau$. Imposing the Lemma 6 constraints one at a time on $j_3\in B_{c_3}$ gives these sums over $\tau$ (log, "gap split"):

  | core | $\sum\min$ $(=2W)$ | $j_4\in B_{c_4}$ (hyperbola) | $j_2\in B_{c_2}$ (line) | exact residue, no repeat |
  |---|---|---|---|---|
  | INDUCED_B | 10,784 | 2,960 (÷3.6) | 740 (÷4.0) | 592 (÷1.25) |
  | INDUCED5 T74, T75 | 5,408 | 2,684 (÷2.0) | 1,258 (÷2.1) | 968 (÷1.3) |
  | INDUCED5 T51, T100 | 2,692 | 1,312 (÷2.1) | 636 (÷2.1) | 460 (÷1.4) |
  | INDUCED5 T100, R50, R99 | 2,700 | 864 (÷3.1) | 408 (÷2.1) | 324 (÷1.3) |

  Since $W=\tfrac12\sum\min$ and $\mathrm{load}=\tfrac14\sum R$, the ratio is $W/\mathrm{load}=2\times$hyperbola$\times$line$\times$residue. So the 10–32× gap is a factor 2 of proof slack (Corollary 5a), then the hyperbola factor $\approx p/|B_{c_4}|$ (2 to 4, roughly the number of labels), then the line factor $\approx2$–4. The exact residue condition contributes only ÷1.25–1.4, not the bulk of the gap.
- **[heuristic]** If $j_4$ is equidistributed mod $p$ as $j_3$ runs through $B_{c_3}$, the hyperbola factor is $\approx p/|B_{c_4}|$. If the residues $r_j$ behave like independent uniforms on $[0,p)$, then $r_1+r_2-r_3-r_4\in\kappa+p\mathbb Z$ takes the value $\kappa$ with probability $f(0)=2/3$ (the density at 0 of $U_1+U_2-U_3-U_4$). The measured residue factors (kept fraction 0.72–0.80) are of that order.
- **[open]** A closed-form, label-only bound on $R_\tau(j)$ within a factor 3. Weil–Kloosterman completion gives $\#\{(x,y)\in I\times J: xy\equiv c\}=|I||J|/p+O(\sqrt p\log^2p)$. At $p\approx1361$ its error term exceeds the main term ($|I||J|/p\approx340$), so it says nothing at $\ell=26$. Also still open: REACHIND11's a-priori bound on $C^*$ (not attempted here). **Answered (negatively) in [REACHIND16.md](REACHIND16.md) (P5u):** an in-scope 5-label layout has $C^*=116$ (Theorem 4) and $68$ (Theorem 4′), above both 50 and 102, while its exact $\sigma^{\rm P}_V$ is 421.

## 1. Proof of Theorem 5 and Corollary 5a [paper proof]

Site values (REACHIND10 `sites_of`): the pad of label $c$ at index $j$ has centre $\beta(h+e_j)$ with $e_j=2pj+r_j+1$. A sum label $(R,s)$ gives sites $\beta(h+e_j)$ (P+, residual 0) and $s-\beta(h+e_j)$ (P−, residual $s$). A length label $(T,d)$ gives $\beta(h+e_j)$ and $\beta(h+e_j)+d$ (both P+). So every site is $y=\sigma\beta(h+e_j)+\mathrm{res}$, with $\sigma$ its site sign.

**Step 1 (tuple ⇒ P-stray).** Take $\tau$ admissible through $t_v$ with $\kappa=\kappa(\tau)$, and a triple counted by $R_\tau(j_v)$. Let $w_2,w_3,w_4$ be the sites of the given types in the pads at $j_2,j_3,j_4$; each index carries exactly one pad.
- $j_1+j_2=j_3+j_4$ and the exact residue condition give $e_{j_1}+e_{j_2}-e_{j_3}-e_{j_4}=\kappa$.
- For an item with item sign $g$ and site sign $\sigma$: if it is on the left ($\sigma=g$) it contributes $+y=g\beta(h+e)+\mathrm{res}$; if on the right ($\sigma\ne g$) it contributes $-y=g\beta(h+e)-\mathrm{res}$.
- Summing, $\sum_Ly-\sum_Ry=\beta(e_1+e_2-e_3-e_4)+\rho=\beta\kappa+\rho=0$, by admissibility ($\rho=-\beta\kappa$, two items per side). The $h$ terms cancel because there are two items of each sign.
- The four sites are distinct. Equal sites need equal index and type. $j_1=j_3$, $j_1=j_4$, $j_2=j_3$ and $j_2=j_4$ each force $2(j_1-j_3)(j_1-j_4)\equiv0\not\equiv\kappa \pmod p$ (Lemma 6). The remaining coincidences ($j_2=j_1$, $t_2=t_v$; $j_3=j_4$, $t_3=t_4$) are excluded by definition.

So $\{v,w_2,w_3,w_4\}$ is a four-set with $y_L+y_L'=y_R+y_R'$ and signed centre sum $\pm1$: a P-stray (Lemma 5).

**Step 2 (P-stray ⇒ exactly four tuples).** Let $Q\ni v$ be a P-stray. By REACHIND11's unique-representation step, $Q$ has one split into equal-sum pairs, and the sides are determined.
- The split is determined, but not which of its two pairs is called "left": $y_1+y_2=y_3+y_4$ is symmetric. Once the left pair is chosen, the item signs are forced: $g=\sigma$ on the left and $g=-\sigma$ on the right.
- Swapping left and right flips every item sign. That maps $\rho\to-\rho$ and $\kappa\to-\kappa$, and it keeps the (2,2) item-sign pattern that Lemma 5 forces ($\sum g=0$, since the signed centre sum is $\pm1$). So both labellings are admissible descriptions. REACHIND11's unique-representation step fixes one labelling and overlooks this swap.
- So there are exactly 2 sign assignments. In each, $v$'s same-sign partner is fixed, and the two opposite-sign items can be ordered in 2 ways.
- This gives 4 distinct tuples, each realising one admissible $\tau$ through $t_v$, with indices counted by $R_\tau(j_v)$. For the flip, $v$'s role ("+" or "−") changes, and the script's `configs` lists both roles. Each tuple satisfies REACHIND11's block test, so it is among the Theorem 4′ configurations.

Steps 1 and 2 give a 4-to-1 map from the counted tuples onto the P-strays through $v$, so $\mathrm{load}(v)=\tfrac14\sum_\tau R_\tau(j_v)$. $\square$

**Corollary 5a.** REACHIND11's proof bounds the tuples realising a given $\tau$ by $\min(|B_{c_3}|,|B_{c_4}|,2|B_{c_2}|)$. With four tuples per four-set (Step 2), $\mathrm{load}(v)\le\tfrac14\sum_\tau\min(\cdot)=\tfrac12W(t_v)$. The Corollary's arithmetic follows: $\tfrac14\ell^2C^*\le\ell^3-\ell^2/4-\lfloor(n-1)(R-2)/3\rfloor$ under the stated condition. $\square$

## 2. Exact computation [exact computation]

`reachind14.py` does the following for each core.
1. It builds the active layout exactly as REACHIND11 does.
2. It lists the Theorem 4′ configurations (`configs`), checking that their $\min$-terms reproduce REACHIND11's $W(t)$ for every type.
3. For every index $j$ of every block it computes $R_\tau(j)$, vectorised over $j_3\in B_{c_3}$, along with the hyperbola and line intermediate counts and the number of dropped repeated-site tuples. It asserts that the relation holds mod $p$ for every candidate.
4. It runs REACHIND10's `count_fast` unchanged, and at $T_4\in\{30,50\}$ also `count_brute`, asserting equality.
5. It asserts the following:
   - $4\,\mathrm{load}(v)=\sum_\tau R_\tau(j_v)$ for every pad site, including sites of load 0;
   - $2\,\mathrm{load}(v)\le W(t_v)$;
   - $\sigma^{\rm P}_V=W'^*$, with $2W'^*\le W^*$.

Repeated-site tuples do occur: 904, 1896 and 1320 on the first three $T_4=676$ cores, and 16 at INDUCED5 T51/T100 with $T_4=50$. Without their exclusion, $\sum_\tau R$ is not divisible by 4. The fifth core has $W^*=0$ already by Theorem 4′.

## 3. Scope

- **Proved:** Theorem 5 and Corollary 5a, for every in-scope core of the active layout (any $N$, $p$, β, labels), in REACHIND11's setting.
- **Measured:** the five REACHIND11 cores at $T_4=676$ and at $T_4=30,50$: $W'^*=\sigma^{\rm P}_V$ exactly.
- **[open]:** a closed-form bound on $R_\tau$ within a factor 3 at $\ell=26$, and the a-priori $C^*$ bound. Out of scope: non-down-closed $Q$ (P5l), the mixed-$Q^*$ core of REACHIND13 [open], intermediate $T_4^{\rm lay}$, reachability (P8h).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind14.py | cmp - reachind14.log     # about 2.5 min wall, single core
```
Standard library plus NumPy. It imports `reachind`, `reachind10`, `reachind11` (and through them `induced_term`) unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
