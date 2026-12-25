# REACHIND16: no a-priori bound C* ≤ 50 for in-scope active layouts (Erdős #530, BOUND P5u, t-ea24ee926d)

This takes up the a-priori $C^*$ item left [open] in [REACHIND11.md](REACHIND11.md) §1/§3 and [REACHIND14.md](REACHIND14.md) §4. $C(t)$ counts the admissible ordered configurations through a type $t$ (REACHIND11 §1), $C^*=\max_tC(t)$, and REACHIND11's Corollary closes REACHIND2's lemma (active case) when $C^*\le50$ at $\ell=26$. REACHIND14's Corollary 5a relaxes that to $C^*\le102$. Setting: `reachind.active_layout`, $\beta=149$, $T_4=\ell^2=676$, $M=\ell^8$. [Script](reachind16.py) · [Log](reachind16.log) · [Exhaustive search](reachind16_exh.c) · [its log](reachind16_exh.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (b).** Take the labels T1, T2, T3, T4, T148 on the core $X=[0,148]$. This layout is in scope: `active_layout`'s own assertions pass, as do (C3-act) and $\beta\in|\Lambda|$. Its blocks are 528–531 and 675, so $N=2793$. **[exact computation]**
- Theorem 4 gives $C^*=116$. That exceeds both 50 and 102.
- In label order (T148, T2, T3, T1, T4), the best of the 120 orders, Theorem 4′ gives $C^*=68>50$. Its $W^*=17{,}989$ exceeds $\ell^3=17{,}576$, so REACHIND11's sufficient condition fails.
- REACHIND14 Corollary 5a still gives $W^*/2=8{,}994<\ell^3$.
- REACHIND10's exact counter (`count_fast`, unchanged) gives $\sigma^{\rm P}_V=421$ and $\sigma^{\rm P}_P=3$, both far inside the bounds.

So no label-only bound $C^*\le50$ holds on the in-scope class. The lemma itself is not refuted on this core: it only needs the exact load (REACHIND14 Theorem 5), and that is 421.

## 1. The signed-residual form of C(t) [paper proof]

Write $\varphi$ for the signed residual of a type:
- $\varphi=0$ for a centre;
- $\varphi=d$ for the other site of a length label $(T,d)$;
- $\varphi=-s$ for the other site of a sum label $(R,s)$.

**Lemma 1.** $C(t_v)=2\,\#\{(p,q_1,q_2):\varphi_v+\varphi_p-\varphi_{q_1}-\varphi_{q_2}=\pm\beta,\ \#\{\varphi_v,\varphi_p<0\}=\#\{\varphi_{q_1},\varphi_{q_2}<0\}\}$. Here $p,q_1,q_2$ range over the types.

*Proof.*
- **The factor 2.** Flipping every item sign maps admissible configurations with $v$ a "+" item bijectively onto those with $v$ a "−" item ($\rho\to-\rho$). So count the configurations $(v,p\mid q_1,q_2)$ with $v$ "+" and double.
- **Sides.** An item with item sign $g$ is on the left iff its site sign is $g$, and only R non-centres have site sign −.
  - A "+" item is left unless it is an R non-centre.
  - A "−" item is left iff it is an R non-centre.
  - So "two items per side" is the balance condition on the number of negative $\varphi$.
- **The residual.** A "+" item contributes $+r$ to $\rho$ if left and $-r$ if right, which is $\varphi$ in both cases. A "−" item contributes $-\varphi$. So $\rho=\pm\beta$ is the displayed equation. $\square$

The non-centre types map injectively to $\varphi\ne0$, and all $k$ centres have $\varphi=0$. So $C^*$ depends only on the set of $\varphi$ values. Since $|\varphi|\le148<\beta$, a "+β" solution has $\varphi_v,\varphi_p\ne0$ and zeros only among the $q$'s. A "−β" solution has zeros only among $v,p$. **[exact computation]** The script checks Lemma 1 against REACHIND11's `bound_W` (Theorem 4) on REACHIND11's five cores and on 300 random sets of 1–5 labels.

## 2. How many labels are in scope [paper proof + exact computation]

- **The cap on N.** `active_layout` asserts $3\max|{\rm site}|<M/12$. Its largest pad centre is $2\beta e_{N-1}$, with $e_{N-1}\ge2N(N-1)+1$ (since $p\ge N$). So the assertion fails for every $N\ge3121$, and the script computes that it fails at $N=3120$. Hence $N\le3119$.
- **The cap on labels.** By (C3-act), $X\subset[lo,lo+148]$. A label has $\mathrm{single}(T\,d)\le149-d$ and $\mathrm{single}(R\,s)\le74$, so $\mathrm{need}[c]\ge676-148=528$. Six labels would need $N\ge3168$. So **at most 5 labels**, each with pads.
- **What 5 labels require.** They need $\sum\mathrm{single}\ge3380-3119=261$, which forces small-$d$ length labels. The core $X=[0,148]$ gives T1…T4 their 148, 147, 146, 145 single pairs, which is how the layout above fits.

## 3. Exact maxima of C* (Theorem 4) [exact computation]

`reachind16_exh.c` enumerates every set of $k$ distinct $\varphi$ values in $[-148,148]\setminus\{0\}$, which is every label set, and evaluates Lemma 1.

| $k$ | max $C^*$ | attained by | label sets |
|---|---|---|---|
| 2 | 8 | T1, T75 | 43,660 |
| 3 | 30 | T1, T2, T148 | 4,278,680 |
| 4 | 68 | T1, T146, T147, T148 | 313,413,310 |
| 5, ∋ T1, T2 | 116 | T1, T2, T3, T4, T148 | 4,192,244 (sets containing T1, T2; a fixed-element variant of the search, not in the repo) |

- The family T148, T147, …, T(149−k) has $C^*=4k(k-1)$ exactly for $k\le6$ (script). That is 48 at $k=4$ and 80 at $k=5$. At $k=5$ it is out of scope (singles ≈ 0, so $N\approx3380$).
- Every 4-label core with $N\le3119$ is in scope as far as the label count goes. The $k=4$ maximum of 68 (for example T1, T146, T147, T148) also exceeds 50 but stays $\le102$. Whether it is realised with Theorem 4′ $C^*>50$ by a core passing all assertions is not checked here.

## 4. Scope

- **Proved:** Lemma 1; $N\le3119$ and at most 5 labels for in-scope active layouts at $\ell=26$.
- **Measured:** the in-scope counterexample of §0 and the exhaustive maxima for $k\le4$.
- **[open]:**
  - the exact maximum of $C^*$ over all 5-label sets, which is at least 116;
  - a bound on Theorem 4′'s $C^*$ over in-scope layouts (68 found here).
  The route that remains for REACHIND2's lemma is the exact load (REACHIND14 Theorem 5), or a closed-form bound on $R_\tau$ (REACHIND14 §4), not a label-only $C^*$.
- **Out of scope:** a closed-form $R_\tau$ bound, REACHIND13's mixed-$Q^*$ core (P5t), non-down-closed $Q$ (P5l), reachability (P8h).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind16.py | cmp - reachind16.log        # about 1 min wall, peak RSS 0.47 GB
gcc -O2 -o $TMPDIR/exh reachind16_exh.c && { $TMPDIR/exh 2; $TMPDIR/exh 3; $TMPDIR/exh 4; } | cmp - reachind16_exh.log   # about 5 min
```
Python uses the standard library plus NumPy/SciPy at import via `induced_term`. It imports `reachind`, `reachind10`, `reachind11` and `mobterm` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
