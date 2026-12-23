# REACHIND4: (S1\*) on INDUCED_TERM's $7^i$ hosts, general cores and mixed $Q$ (Erdős #530, BOUND P5h, t-198427c65c)

This follows up the [open] line of [REACHIND2.md §5](REACHIND2.md), which concerns (S1\*) for INDUCED_TERM's $7^i$ hosts with general cores and with mixed $Q$ ($\varnothing\ne Q\ne$ all labels). The notation is REACHIND2's §1. The refiner is the accepted `reach_fastrefine.refine`, unchanged. [Script](reachind4.py) · [Log](reachind4.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a) and (b).**
- **(a) [paper proof]** Assume scale separation (H) and that no "(Z) pair" exists (§1). Then every stray four-set containing a whole recorded pair $\mathrm{rec}(c_i)$ also meets $\mathrm{rec}(c_j)$ for some deeper index $j>i$. So (S1\*) holds for **every depth-down-closed $Q$**: if $c_i\in Q$ and $j>i$, then $c_j\in Q$. Both conditions can be checked from the input alone, in $O(|C|)$ work per label. The core $X$ is arbitrary, and so are the label values and the number $K$ of labels. REACHIND2's lemma then applies with only the load hypotheses (G0)–(G3) left to check.
- **[exact computation]** The checks run on REACHIND2's two INDUCED_B rows and on one mixed down-closed row:
  - (H) holds and no (Z) pair exists.
  - Every stray four-set through a whole recorded pair is of type (D).
  - On active INDUCED_B with $c_1$'s pads cut ($Q=\{c_2,c_3,c_4\}$), REACHIND2's `check_row`, unchanged, asserts (S) and the lemma's full conclusion.
- **(b) [exact computation]** Down-closure cannot be dropped. Take active INDUCED_B with $Q=\{c_1\}$ (not down-closed). The rule-4 "Yes" on $\mathrm{rec}(c_1)$ inserts the two edges $\{f_2,77\}$ and $\{40,g_2\}$, which join core sites to the recorded sites of the unqueried label $c_2$. The final table, run fresh on $F\cup U=C$ as in REACHIND, makes the same query and inserts the same two edges. So the final output is **not** a REACHIND-shaped host: two of its edges touch recorded sites.

## 1. Setting and the two conditions

INDUCED_TERM / REACHIND place label $c_i$ ($i=1,\dots,K$) at
- $f_i=-iA-7^i$,
- partner $g_i=s_i-f_i$ for a sum label, or $g_i=f_i+d_i$ for a length label.

The core $X$, the pads $P$ and the label values are small. Every recorded site is $\kappa A+\rho$ with **coefficient** $\kappa$ and **residual** $\rho$:
- $f_i$: $(-i,\,-7^i)$;
- $g_i$ for a sum label: $(+i,\,7^i+s_i)$;
- $g_i$ for a length label: $(-i,\,-7^i+d_i)$.

Sites of $X\cup P$ have coefficient $0$. The dummy is handled by (S2), as in REACHIND2.

- **(H)** $4B<A$, where $B > |\rho|$ for every residual, i.e. $B=\max(|X\cup P|_\infty,\max c)+7^K$.
- **(Z-free)** For each label $c$, the pairs of $X\cup P$ whose sum (or length) equals $c$'s value are exactly the completions of $c$: the $X$-pairs carrying $c$ and the pads of $c$. A **(Z) pair** is any other such pair, for example a pad site plus a core site, or two sites from different pads.

## 2. Classification of the strays through a whole recorded pair [paper proof]

**Lemma.** Assume (H). Let $W=\{y_1,y_2,y_3,y_4\}$, $y_1+y_2=y_3+y_4$, contain $\mathrm{rec}(c_i)$ and be stray. Then either
- **(Z)** $W\setminus\mathrm{rec}(c_i)$ is a (Z) pair, or
- **(D)** $W$ contains a site of $\mathrm{rec}(c_j)$ for some $j>i$, i.e. of a deeper label.

*Proof.* Write the equation as $A\cdot(\text{coefficient balance})=-(\text{residual balance})$. The residual balance has absolute value $<4B<A$. So both balances vanish, and the coefficients of the two sides have equal sums. Only $c_j$'s sites have coefficients $\pm j$. Within one index, the $+j$ site ($g_j$, sum label only) is unique, and so is the pair of $-j$ sites ($f_j$, plus $g_j$ for a length label). Let $a,b$ be the coefficients of the two sites outside $\mathrm{rec}(c_i)$.

- **Sum label, $\mathrm{rec}$ on one side** ($f_i+g_i=y_3+y_4$, so $a+b=0$).
  - $a=b=0$: $\{y_3,y_4\}\subset X\cup P$ has sum $s_i$. It is a completion (normal) or a (Z) pair.
  - $a=-b=j\ne0$: the sites are $g_j$ and $f_j$, so their sum is $s_j\ne s_i$. This is impossible, because the labels are distinct and $I$ is Sidon.
- **Sum label, $\mathrm{rec}$ split** ($f_i+y=g_i+y'$, so $\kappa(y)-\kappa(y')=2i$). The possible pairs $(\kappa(y),\kappa(y'))$ are:
  - $(0,-2i)$ or $(2i,0)$: index $2i$;
  - $(j,j-2i)$ with $0<j<2i$, $j\ne i$: indices $j$ and $2i-j$, one of which is $>i$;
  - $(j,j-2i)$ with $j>2i$: index $j>i$;
  - $(-j,-j-2i)$: index $j+2i$.

  The case $j=i$ would reuse $g_i$ or $f_i$.
- **Length label, $\mathrm{rec}$ on one side** ($f_i+g_i=y_3+y_4$, so $a+b=-2i$). The possible pairs $(a,b)$ are:
  - $(0,-2i)$: index $2i$;
  - $(-j,-(2i-j))$ with $j\ne i$: one index $>i$;
  - $(+j,-(2i+j))$: index $2i+j$.

  The case $j=i$ would need the two $-i$ sites, which are $\mathrm{rec}(c_i)$ itself.
- **Length label, $\mathrm{rec}$ split** ($y-y'=d_i$, so $\kappa(y)=\kappa(y')$).
  - $\kappa=0$: a pair of $X\cup P$ with length $d_i$. This is a completion (an $X$-pair with length $d_i$ carries $c_i$) or a (Z) pair.
  - $\kappa=\pm j\ne0$: both sites have one index $j$. Then $c_j$ is a length label and $\{y,y'\}=\mathrm{rec}(c_j)$ with length $d_j\ne d_i$. This is impossible.

In every non-(Z) case some site has index $>i$, which means a deeper recorded pair: $f_j<f_i$ for $j>i$, by (H). $\square$

**Corollary (S1\*).** Assume (H), (Z-free), and $Q$ depth-down-closed. Then (S1\*) holds. If $W\supseteq\mathrm{rec}(c)$, $c\in Q$, is stray, it is of type (D) and meets a deeper label, and that label is in $Q$ by down-closure. In particular (S1\*) holds for $Q=\varnothing$ and for $Q$ = all labels, on **every** core $X$. That covers REACHIND2's idle and active cases for general cores. $\square$

Since $Q=\{c:D_c\ge\ell^2\}$, down-closure is a condition on the completion counts: $D_{c_i}\ge\ell^2$ must imply $D_{c_j}\ge\ell^2$ for all $j>i$. It holds, for example, when the pads are sized so that $D_{c_i}$ is non-decreasing in $i$.

**The single-deep patterns.** For the cases that meet exactly one deeper site plus one core site $z$, the vanishing residual balance gives:
- **Sum $c_i$:**
  - $z=s_i+2\cdot7^i-7^{2i}$, with $+d_{2i}$ if $c_{2i}$ is a length label and the site is $g_{2i}$; the site is $f_{2i}$ or $g_{2i}$.
  - $z=s_{2i}+7^{2i}-2\cdot7^i-s_i$ if $c_{2i}$ is a sum label; the site is $g_{2i}$.
- **Length $c_i$:** $z=7^{2i}-2\cdot7^i+d_i$, with $-d_{2i}$ if the site is $g_{2i}$ of a length label.

Patterns with two recorded sites and no core site are relations among the $7^j$ and the label values alone. On the rows below none occur.

**What (S1\*) needs beyond down-closure.** If $Q$ is not down-closed, (S1\*) holds iff every type-(D) stray through $\mathrm{rec}(c)$, $c\in Q$, meets some deeper label of $Q$. This is a finite check over the patterns above. Within this classification it reduces to "for each $c_i\in Q$ with a stray, some deeper index in that stray is in $Q$". §3(b) shows a case where it fails.

## 3. Exact computation [exact computation]

`reachind4.py` rebuilds the rows with `reachind.make_row`, unchanged. It enumerates every additive four-set of $C$ through each recorded pair, $O(|C|)$ per pair: one-side sums $a+b=y+w$ and split differences $w=y\pm(b-a)$.

| Row | $A$ | $B$ | (Z) pairs | strays $\supseteq$ a whole $\mathrm{rec}$ | patterns |
|---|---:|---:|---|---:|---|
| published INDUCED_B $F(5,15)$ | 2,769,410,880,800 | 17,413,199,720 | none | 2 | $\mathrm{rec}(c_1)$+$f_2$+77; $\mathrm{rec}(c_1)$+$g_2$+40 |
| active INDUCED_B $F(5,15)$ | 17,402,255,381 | 4,285,507,658 | none | 2 | the same two |

The labels are $c_1$ = sum 112, $c_2$ = sum 117, $c_3$ = length 1, $c_4$ = length 37, so $77=112+14-49$ and $40=117+49-14-112$ (the two formulas above at $i=1$). Note that $40+77=117$: the two core sites form a completion of $c_2$, and $77-40=37$, so that pair carries $c_4$ too.

**(a) A mixed down-closed row.** Take active INDUCED_B and cut $c_1$'s pads to $m_1=\lfloor\ell^2/3\rfloor=225$, keeping the lexicographically first pads. Then $D=[233,677,676,677]$ and $Q=\{c_2,c_3,c_4\}$. REACHIND2's `check_row` (imported, unchanged) asserts:
- (S1\*)–(S4) on all 715,242 four-sets. The 2 strays both meet $\mathrm{rec}(c_2)\subset Q$ and do not survive.
- (G0)–(G3): $P^*=246<676$, $V^*=366<17{,}576$.
- The refiner: 4 steps, $F=\mathrm{rec}(c_2),\mathrm{rec}(c_3),\mathrm{rec}(c_4)$ deepest first, nothing removed, 2,029 edges = $X$-pairs of $Q$ labels ∪ their pads, all `4yes`, end loads 238/266.

**(b) A non-down-closed row.** Take active INDUCED_B and cut the pads of $c_2,c_3,c_4$ to 225 each, so $Q=\{c_1\}$. The cut to $\ell^2/3$, rather than just below $\ell^2$, keeps the $X$-pair $\{40,77\}$, which carries both $c_2$ and $c_4$, below $\ell^2$. Otherwise it would get its own rule-4 "No".
- **Ordinary table ($\ell=26$):** 2 steps. One "Yes" on $\mathrm{rec}(c_1)$ inserts 678 edges: the 676 completions of $c_1$ and the stray edges
  - $\{f_2,77\}=\{-34{,}804{,}510{,}811,\ 77\}$, from $f_2+g_1=f_1+77$;
  - $\{40,g_2\}=\{40,\ 34{,}804{,}510{,}928\}$, from $f_1+g_2=g_1+40$.

  Both are tagged `4yes` by $\mathrm{rec}(c_1)$. Nothing is removed. $f_2$ and $g_2$, still unrecorded in $U$, now have degree 1.
- **Final table ($L=6$), fresh on $F\cup U=C$:** 2 steps, the same query, the same two stray edges, nothing removed.

So the host does **not** survive in the REACHIND shape. Its edges are no longer "$X$-pairs of queried labels ∪ pads": two edges touch recorded sites of an unqueried label, exactly as REACHIND2 §3 warns. This input is a cut-down padded input with $D_{c_1}\ge\ell^2>D_{c_2}$, so it is not one of INDUCED_TERM's published rows. Whether such a mixed input is ever reached from $[1,M]$ is out of scope (P8h).

## 4. Scope and what stays open

- Proved for all cores: (S1\*) under (H) + (Z-free) + down-closed $Q$. For the $7^i$ hosts, REACHIND2's lemma therefore reduces to (Z-free), down-closure of $Q$, and the load bounds (G0)–(G3).
- **[open]** A paper proof of (Z-free) for INDUCED_TERM's pad layouts on general cores. The script checks it on the two rows. It fails exactly when a pad site plus a core site, or two sites of different pads, have a label's sum or length. **Settled in [REACHIND6.md](REACHIND6.md) (P5j):** (Z-free) is proved on paper for both layouts on every core with $\max|x|\le4\max X+2V$ (build) or spacing$\cdot(h+1)>R_X+S+D$ (active), and checked exactly on 2 rows, 89 sweep cores and 6 seeded random cores.
- **[open]** Non-down-closed $Q$: (S1\*) is the finite pattern check of §2, and it can fail, as (b) shows. No condition on $X$ alone excluding all type-(D) strays is given beyond avoiding the single-deep $z$-values of §2 and the label-only relations. **Settled in [REACHIND8.md](REACHIND8.md) (P5l):** under (H)+(Z-free), (S1\*) holds iff the explicit condition $(N_Q)$ holds: at most two forbidden core values per $c_i\in Q$ with $c_{2i}\notin Q$, plus label-only relations. The complete case list includes the two-deep patterns. It is checked exactly on all 16 $Q$ of active INDUCED_B, with `check_row` passing for non-down-closed $Q=\{c_1,c_2\},\{c_2\},\{c_3\}$.
- Not re-checked: INDUCED5 rows. REACHIND2 already found no stray through a whole recorded pair there (0 strays on the active row). Also not re-checked: (T0)–(T5) on outputs.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind4.py | cmp - reachind4.log     # 69 s wall, peak RSS 2.95 GB, single core
```
Standard library, plus NumPy/SciPy via `induced_term` at import. It imports `reach_fastrefine`, `reachind`, `reachind2` and `induced_term` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions. Existing scripts and logs are unchanged.
