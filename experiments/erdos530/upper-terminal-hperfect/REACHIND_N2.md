# REACHIND_N2: what kills every (N2) relation of REACHIND8 (Erdős #530, BOUND P5o, t-ad0b75f466)

This settles [REACHIND8.md](REACHIND8.md) l.78 / §4 [open], route (b): is there a base other than 7, or a shift of the recorded sites $f_i=-iA-7^i$, that always kills the label-only relations (N2)? Notation is REACHIND8 §1. [Script](reachind_n2.py) · [Log](reachind_n2.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a).** No base change is needed.
- **[paper proof] Lemma 1.** Every (N2) relation is a Sidon violation of the recorded set $I$. This holds for any base $b$, any shift $t_i$, any $A$ and any core. Both builders (`induced_term.build` and `reachind.active_layout`) already assert "I must be Sidon". So on every row they build, base 7 included, **(N2) is empty, and REACHIND8's $(N_Q)$ reduces to (N1)**.
- **[paper proof] Lemma 2.** For base $b\ge2$ and $K\ge3$ labels with values in $[1,M]$, shifts $|t_i|\le T$: every (N2) relation needs $b(b-1)^2\le 2M+4T$. So **$b(b-1)^2>2M+4T$ kills (N2) for every label list**, with no Sidon check. For $K\le2$ there is no (N2) pattern at all. At $b=7$, $T=0$ this reads $M\le125$.
- **[exact computation]** The size bound is sharp up to $+2$. The labels $c_1$ = length 126, $c_2$ = sum 127, $c_3$ = sum 1 ($2M=254=7\cdot6^2+2$) have an (N2) relation at $b=7$. Unchanged `reachind8.patterns` replays it.

## 1. Lemma 1: (N2) ⇒ a Sidon violation [paper proof]

Let the recorded sites be $f_i=-iA+\rho(f_i)$ and $g_i$ as in REACHIND8, with any residuals (any base, any shift). A site's value is $\kappa A+\rho$, which is linear in $(\kappa,\rho)$.
- **Sum $c_i$.** (N2) says $\kappa(y)-\kappa(w)=2i=\kappa(g_i)-\kappa(f_i)$ and $\rho(y)-\rho(w)=\rho(g_i)-\rho(f_i)$. So $y-w=g_i-f_i$, i.e. $f_i+y=g_i+w$.
- **Length $c_i$.** (N2) says $\kappa(y)+\kappa(w)=-2i$ and $\rho(y)+\rho(w)=\rho(f_i)+\rho(g_i)$. So $y+w=f_i+g_i$.

Here $y\ne w$ are recorded sites outside $\mathrm{rec}(c_i)$. So $\{f_i,y\}\ne\{g_i,w\}$ and $\{y,w\}\ne\{f_i,g_i\}$ are distinct pairs of $I$ with equal sums, and $I$ is not Sidon. $\square$

No hypothesis is used: not (H), not (Z-free). The converse also holds under (H): such an equality among sites of $I$ forces both balances to vanish (REACHIND8 §2, "Where (H) is used"). So **(N2) for $c_i$ fails iff $I$ has no Sidon violation of the two shapes above**, which is weaker than Sidon. A Sidon check at one value of $A$ settles (N2) for every $A$ and every core with those labels, because (N2) does not involve $X$.

**Consequence.** The builders' assertion `len(set(sums)) == len(sums)` makes (N2) vacuous on every row they produce. REACHIND8's Theorem then reads: under (H)+(Z-free), (S1\*) for $Q$ ⇔ (N1), the at most two forbidden core values per $c_i\in Q$ with $c_{2i}\notin Q$. REACHIND8's Corollary becomes unconditional on built rows: if $c_i\in Q\Rightarrow c_{2i}\in Q$ whenever $2i\le K$, then (S1\*) holds on every core.

## 2. Lemma 2: a size condition [paper proof]

Write $\rho=\varphi(\kappa)+\lambda$ with $\varphi(p)=\mathrm{sgn}(p)\,b^{|p|}$:
- $f_j$: $\lambda=t_j$;
- $g_j$ (sum): $\lambda=s_j-t_j$;
- $g_j$ (length): $\lambda=d_j+t_j$.

The sign of $\rho$'s power is always the sign of $\kappa$. Put $p=\kappa(y)$ and $q=\kappa(w)$. Then $|p|,|q|\in[1,K]\setminus\{i\}$, because the only index-$i$ sites are $\mathrm{rec}(c_i)$. (N2) becomes $D=R$, where:
- sum $c_i$: $p-q=2i$, $D=\varphi(p)-\varphi(q)-2b^i$ and $R=s_i-2t_i-\lambda_y+\lambda_w$;
- length $c_i$: $p+q=-2i$, $D=\varphi(p)+\varphi(q)+2b^i$ and $R=d_i+2t_i-\lambda_y-\lambda_w$.

Substituting $(p,q)\mapsto(-q,-p)$ turns the length form into minus the sum form, so it is enough to bound the sum form. Take $p-q=2i$:
- **$p>0>q$.** Then $p+|q|=2i$ with $p\ne i$. By symmetry $p=i+u$ with $1\le u\le i-1$, and $D=b^{i-u}(b^u-1)^2\ge b(b-1)^2$. Equality holds only at $i=2$, $\{p,q\}=\{3,-1\}$.
- **$p,q>0$.** Then $p=q+2i$ and $D=b^q(b^{2i}-1)-2b^i$.
  - If $q>i$: $D\ge b^i(b^{2i+1}-b-2)\ge b(b^3-b-2)>b(b-1)^2$.
  - If $q<i$ (so $i\ge2$): $D\ge b^{2i+1}-b-2b^i\ge b^5-2b^2-b>b(b-1)^2$.
- **$p,q<0$.** Then $|q|=|p|+2i$ and $D=b^{|q|}-b^{|p|}-2b^i$, the previous case with $|p|$ for $q$.
- **$p<0<q$.** Impossible, since $p-q<0$.

So $|D|\ge b(b-1)^2$ always, and for $K\le2$ no admissible $(p,q)$ exists. The label side satisfies $|R|\le 2M+4T$: its label part is $s_i+\lambda_w-\lambda_y\in(-M,2M]$, or $d_i-\lambda_y-\lambda_w\in(-2M,M]$, and the shifts add at most $4T$. Hence $b(b-1)^2>2M+4T$ ⇒ no (N2). $\square$

REACHIND8's remark that (N2) is "not excluded by a size argument" used a cruder bound. With Lemma 2, base 7 already excludes (N2) by size whenever $M\le125$, for example on INDUCED_B ($M=117$), INDUCED5 ($M=13$) and 9 of the 45 sweep cores.

**If the base changes.**
- Lemma 1 needs nothing, so the builders' Sidon assertion must still pass.
- (Z-free) (REACHIND6) only involves pairs of $X\cup P$ ($\kappa=0$), so it is unaffected.
- (H) must be rechecked with the new residual bound $b^K+M+T<B$.
- REACHIND8's (N1) values change by replacing $7^i$ with $b^i$.

The (N1) and $(N_Q)$ statements themselves never use $b=7$. Their proofs only use (H), (Z-free) and the coefficient pattern, so they hold verbatim for any base.

## 3. Exact computation [exact computation]

`reachind_n2.py` uses 48 label lists:
- the two INDUCED_TERM rows (INDUCED_B, INDUCED5);
- all 45 INDUCED_B sweep cores $F(a,b')$, odd $5\le a\le b'\le21$ (`induced_b.realization`, as in `induced_term`'s sweep);
- the sharpness list.

It checks:
1. **Lemma 2's bound.** $\min|D|=b(b-1)^2$ for every $b=2..40$ and $K=3..9$, by enumerating every admissible $(i,p,q)$. For $K\le2$ there is no pattern.
2. **Agreement with REACHIND8.** Its own (N2) formula (any $b$, $t$) equals `reachind8.patterns`' label-only relations at $b=7$, $t=0$ on all 48 lists.
3. **Lemma 1 both ways.** (N2) relations equal the Sidon violations of $I$ through a whole $\mathrm{rec}$ pair, with no case-1/4 relation. This is checked at $A_0=10^{12}$ for $b=2..16$ and three shifts ($0$, $t_i=1$, $t_i=(-1)^ii$): 2,160 cases. Sidon($I$) ⇒ no (N2) is asserted in each.
4. **Base 7.** **No (N2) relation on any of the 47 real lists.** The size condition $252>2M$ holds on 11 of them. On the other 36 (sweep cores with $M$ up to 674) the exclusion comes from Lemma 1, via the exact Sidon check. The least base meeting $b(b-1)^2>2M$ is between 4 and 12.
5. **Base sweep, $b=2..16$, $t=0$.** The only relations on real lists are at $b=3$: one relation each on INDUCED_B and 8 sweep cores. Every base meeting the size condition has 0 (asserted).
6. **Sharpness.** The list $c_1$ = length 126, $c_2$ = sum 127, $c_3$ = sum 1 has the relation $f_2+g_3=g_2+g_1$ ($i=2$, $p=3$, $q=-1$, $D=252$, $R=127-1+126=252$). Unchanged `reachind8.patterns` finds it too. This list is not claimed to come from a core.

## 4. Scope and what stays open

- **[paper proof]** (N2) ⇒ Sidon violation of $I$, for any base, shift, $A$ and core. So (N2) is vacuous on every row of either builder, and $(N_Q)$ = (N1) there.
- **[paper proof]** $b(b-1)^2>2M+4T$ kills (N2) for all label lists with $K\ge3$. $K\le2$ never has (N2).
- **[exact computation]** The 48 lists above, bases 2..16, and the sharpness example at $2M=b(b-1)^2+2$ for $b=7$.
- **[open]**
  - Whether $2M=b(b-1)^2+1$ (e.g. $M=126$ at $b=7$) admits a relation. Lemma 2 leaves this one value; it was not searched.
  - (N1), i.e. which cores avoid the forbidden values, is unchanged and remains core-dependent (REACHIND8).
  - The other REACHIND8 §4 items (reachability of non-down-closed $Q$, INDUCED5 hosts) are not addressed here.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind_n2.py | cmp - reachind_n2.log     # ~1 s, single core
```
It imports `reachind8` (and through it `reachind`, `reachind2`, `reachind4`, `induced_term`), plus `induced_b`, all unchanged. It is deterministic and refuses to run without assertions. Existing scripts and logs are unchanged. The only edit to an existing file is the link in REACHIND8 l.78 and §4.
