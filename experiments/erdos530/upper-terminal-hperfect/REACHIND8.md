# REACHIND8: (S1\*) for non-down-closed $Q$ on INDUCED_TERM's $7^i$ hosts (Erdős #530, BOUND P5l, t-f6a3211349)

This follows up [REACHIND4.md §4](REACHIND4.md), [open] item 2: find a checkable condition on the core and the label values that excludes every type-(D) stray, so that (S1\*) holds for $Q$ that are **not** depth-down-closed. The notation is REACHIND4 §1: label $c_i$ has recorded sites $f_i=-iA-7^i$ and $g_i$. Every recorded site is $\kappa A+\rho$ with coefficient $\kappa$ and residual $\rho$:
- $\rho(f_i)=-7^i$;
- $\rho(g_i)=7^i+s_i$ for a sum label ($\kappa=+i$);
- $\rho(g_i)=-7^i+d_i$ for a length label ($\kappa=-i$).

Core and pad sites ($X\cup P$) have $\kappa=0$ and $\rho$ equal to their unshifted value. [Script](reachind8.py) · [Log](reachind8.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

(The task text asked for "REACHIND6.md". That name was taken by P5j, and REACHIND7 is used by the pending P5k, so this note is REACHIND8.)

**Answer: (a).**
- **[paper proof]** Assume (H) and (Z-free). Then (S1\*) holds for a set $Q$ of queried labels **iff** the explicit condition $(N_Q)$ of §1 holds. $(N_Q)$ lists, for each $c_i\in Q$ with $2i\le K$ and $c_{2i}\notin Q$, at most **two** forbidden values $z$ that $X\cup P$ must avoid. It also lists, for each $c_i\in Q$, a finite set of **label-only relations** among $7^j$, $s_j$ and $d_j$ that must fail. The check takes $O(K^2)$ arithmetic plus $O(K)$ set lookups. §2 gives the complete case list, including the patterns with two deep sites.
- **[exact computation]** On active INDUCED_B:
  - The closed-form patterns realised in $X\cup P$ are **exactly** the strays that `reachind4.classify` finds by brute force.
  - $(N_Q)$ is evaluated on all 16 subsets $Q$. It fails exactly when $c_1\in Q$ and $c_2\notin Q$.
  - On three non-down-closed $Q$ that meet $(N_Q)$, namely $\{c_1,c_2\}$, $\{c_2\}$ and $\{c_3\}$, REACHIND2's `check_row`, unchanged, asserts (S1\*)–(S4), (G0)–(G3) and the refiner's REACHIND-shaped output.
  - On $Q=\{c_1\}$ ($(N_Q)$ fails, REACHIND4 §3(b)), `check_row` refuses with "(S1\*): stray four-set", as predicted.

## 1. The condition $(N_Q)$

Let $K$ be the number of labels. For $c_i\in Q$, call an index $j>i$ **unqueried** if $c_j\notin Q$. All conditions below concern only $c_i\in Q$.

**(N1) Forbidden core values.** These apply only if $2i\le K$ and $c_{2i}\notin Q$. $X\cup P$ must not contain:
- if $c_i$ is a sum label ($s_i$):
  - $z=s_i+2\cdot7^i-7^{2i}$ (deep site $f_{2i}$);
  - additionally, if $c_{2i}$ is a length label: $z=s_i+2\cdot7^i-7^{2i}+d_{2i}$ (deep site $g_{2i}$);
  - additionally, if $c_{2i}$ is a sum label: $z=7^{2i}+s_{2i}-2\cdot7^i-s_i$ (deep site $g_{2i}$);
- if $c_i$ is a length label ($d_i$):
  - $z=7^{2i}-2\cdot7^i+d_i$ (deep site $f_{2i}$);
  - additionally, if $c_{2i}$ is a length label: $z=7^{2i}-2\cdot7^i+d_i-d_{2i}$ (deep site $g_{2i}$).

**(N2) Label-only relations must fail.** For recorded sites $y\ne w$ outside $\mathrm{rec}(c_i)$ such that every index $>i$ among $y,w$ is unqueried:
- if $c_i$ is a sum label: the relation $\kappa(y)-\kappa(w)=2i$ and $\rho(y)-\rho(w)=2\cdot7^i+s_i$ must fail;
- if $c_i$ is a length label: the relation $\kappa(y)+\kappa(w)=-2i$ and $\rho(y)+\rho(w)=d_i-2\cdot7^i$ must fail.

Some remarks:
- If $Q$ is depth-down-closed, $(N_Q)$ is empty. This recovers REACHIND4's corollary.
- (N1) depends on $X$ (and $P$) only through membership of at most two explicit numbers per queried label.
- (N2) depends on the labels only. It never involves $X$.

## 2. Theorem and proof [paper proof]

**Theorem.** Assume (H) $4B<A$ and (Z-free) (REACHIND4 §1; proved for INDUCED_TERM's layouts in [REACHIND6.md](REACHIND6.md)). Then every stray four-set containing a whole $\mathrm{rec}(c_i)$, $c_i\in Q$, meets $\mathrm{rec}(c_j)$ for some $j>i$ with $c_j\in Q$ **iff** $(N_Q)$ holds. That is, (S1\*) holds iff $(N_Q)$ holds.

*Proof.* Let $W\supseteq\mathrm{rec}(c_i)$ be additive and stray, and let $y,w$ be its other two sites.

**Where (H) is used.** Each of the four sites has $|\rho|<B$. So the residual balance of the additive equation has absolute value $<4B<A$. Since it equals $A$ times the coefficient balance, **both balances vanish**. This is the only use of (H).

**Where (Z-free) is used.** If $\kappa(y)=\kappa(w)=0$, then $\{y,w\}\subset X\cup P$ has $c_i$'s sum or length. By (Z-free) it is a completion, so $W$ is not stray. So at least one of $y,w$ is recorded, and REACHIND4 §2 shows that one of them then has index $>i$.

The rest is the complete list of coefficient cases. It refines REACHIND4 §2 by also writing out the residual equation.

1. **Sum $c_i$, $\mathrm{rec}$ on one side:** $f_i+g_i=y+w$.
   - $\kappa(y)+\kappa(w)=0$ with one of them nonzero forces $\{y,w\}=\{f_j,g_j\}$ for a sum label $c_j$, $j\ne i$.
   - The residual balance then gives $s_i=s_j$, which is impossible because the labels are distinct. *No pattern.*
2. **Sum $c_i$, split:** $f_i+y=g_i+w$, so $\kappa(y)-\kappa(w)=2i$ and $\rho(y)-\rho(w)=\rho(g_i)-\rho(f_i)=2\cdot7^i+s_i$.
   - (2a) $y=z$ core, so $\kappa(w)=-2i$ and $w\in\{f_{2i}\}\cup\{g_{2i}$ if length$\}$. Then $z=2\cdot7^i+s_i+\rho(w)$, which is the first two values of (N1).
   - (2b) $w=z$ core, so $\kappa(y)=2i$ and $y=g_{2i}$ of a sum label. Then $z=\rho(g_{2i})-2\cdot7^i-s_i$, the third value of (N1).
   - (2c) Both $y$ and $w$ are recorded. This is the first relation of (N2). By REACHIND4 §2 the indices are $\{j,2i-j\}$ ($0<j<2i$, $j\ne i$), $\{j,j-2i\}$ ($j>2i$) or $\{j+2i\}$. The orientation $g_i+y=f_i+w$ is the same equation with $y\leftrightarrow w$.
3. **Length $c_i$, $\mathrm{rec}$ on one side:** $f_i+g_i=y+w$, so $\kappa(y)+\kappa(w)=-2i$ and $\rho(y)+\rho(w)=-2\cdot7^i+d_i$.
   - (3a) One site is core $z$ and the other has $\kappa=-2i$, so it is $f_{2i}$ or $g_{2i}$ (length). Then $z=d_i-2\cdot7^i-\rho(\cdot)$, the two length values of (N1).
   - (3b) Both are recorded: the second relation of (N2).
4. **Length $c_i$, split:** $\kappa(y)=\kappa(w)$ and $\rho(y)-\rho(w)=d_i$.
   - One core site would force $\kappa=0$ for both, which is the (Z) case and excluded.
   - Two recorded sites with one index $j$ would be $\mathrm{rec}(c_j)$ of a length label, with $d_j=d_i$. That is impossible. *No pattern.*

In cases (2a), (2b) and (3a) the only deep index is $2i$.

**"If".** Suppose $(N_Q)$ holds. Every stray realises a pattern from cases 2–3. If its deep indices were all unqueried, (N1) or (N2) would be violated. So it meets $\mathrm{rec}(c_j)$ with $j>i$ and $c_j\in Q$. Queries run deepest first (REACHIND2 (S4)), so that pair is queried before $\mathrm{rec}(c_i)$, and the stray does not survive.

**"Only if".** A violated (N1) or (N2) item gives four distinct sites of $C$ satisfying the additive equation. The coefficient and residual balances both vanish, so the equation holds exactly. This $W$ contains $\mathrm{rec}(c_i)$, is not a completion (it has a recorded site outside $\mathrm{rec}(c_i)$), and meets no deeper queried pair. So (S1\*) fails, as in REACHIND4 §3(b). $\square$

**Corollary.** The deep index in (N1) is always $2i$. So if $Q\ni c_i$ implies $c_{2i}\in Q$ whenever $2i\le K$, and (N2) holds, then (S1\*) holds on **every** core $X$. In particular this covers every $Q\subseteq\{c_i: 2i>K\}$ when (N2) holds. $\square$

Relations (N2) are not excluded here by a size argument. [open] Whether a base other than 7, or a shift, always kills them is not settled. This is route (b), not attempted. On the row below they are checked exactly, and none holds. **Settled in [REACHIND_N2.md](REACHIND_N2.md) (P5o):** every (N2) relation is a Sidon violation of the recorded set, which both builders assert away, so (N2) is vacuous on every built row; also $b(b-1)^2>2M$ kills it by size.

## 3. Exact computation [exact computation]

`reachind8.py` rebuilds active INDUCED_B with `reachind.make_row` and computes the patterns of §2 by the closed formulas: coefficient and residual balances over all pairs of formula sites, with no four-set search. It checks that these formula sites equal the built row's sites, using `reachind4.coeffs`. It then compares the realised patterns with `reachind4.classify`'s brute-force strays. Finally it cuts pads with `reachind4.cut` and runs `reachind2.check_row`. All of these are imported unchanged.

Row: active INDUCED_B $F(5,15)$, $\ell=26$, $A=17{,}402{,}255{,}381$, $B=4{,}285{,}507{,}658$. The labels are $c_1$ = sum 112, $c_2$ = sum 117, $c_3$ = length 1, $c_4$ = length 37.

- **Patterns by formula.** There are 4, all of type (2a)/(2b):
  - $i=1$: $z=77$ ($f_2$) and $z=40$ ($g_2$);
  - $i=2$: $z=-2186$ ($f_4$) and $z=-2149$ ($g_4$).

  No label-only relation (N2) holds for any $i$. Only $77$ and $40$ lie in $X\cup P$. This matches the brute force exactly: 2 strays, both $\mathrm{rec}(c_1)$ plus an index-2 site.
- **$(N_Q)$ on all 16 subsets.** It fails exactly for $Q\ni c_1$, $Q\not\ni c_2$, i.e. $\{1\},\{1,3\},\{1,4\},\{1,3,4\}$. It holds for the other 12. Of these 12, 7 are not depth-down-closed: $\{2\},\{3\},\{1,2\},\{2,3\},\{2,4\},\{1,2,3\},\{1,2,4\}$.
- **`check_row` rows.** Pads of the labels outside $Q$ are cut to $\lfloor\ell^2/3\rfloor=225$, keeping the lexicographically first pads, as in REACHIND4.

| $Q$ | down-closed | $(N_Q)$ | sites | pads $m$ | $D$ | four-sets | strays (surviving) | $P^*$ / $V^*$ | refiner |
|---|---|---|---:|---|---|---:|---|---|---|
| $\{c_1\}$ | no | fails | 2,717 | — | — | — | — | — | `check_row` refuses: "(S1\*): stray four-set" |
| $\{c_1,c_2\}$ | no | holds | 3,607 | 668, 670, 225, 225 | 676, 677, 232, 228 | 511,612 | 2 (0) | 246 / 592 | 3 steps, F=4, 1,353 edges |
| $\{c_2\}$ | no | holds | 2,721 | 225, 670, 225, 225 | 233, 677, 232, 228 | 310,047 | 2 (0) | 246 / 818 | 2 steps, F=2, 677 edges |
| $\{c_3\}$ | no | holds | 2,719 | 225, 225, 669, 225 | 233, 232, 676, 228 | 309,370 | 2 (2, through $\mathrm{rec}(c_1)\not\subset$ queried) | 474 / 1,046 | 2 steps, F=2, 676 edges |

On the three passing rows, `check_row` asserts that the refiner's edge set is exactly the $X$-pairs of the $Q$ labels together with their pads, all tagged `4yes`, so the output keeps the REACHIND shape. In $\{c_1,c_2\}$ the two strays through $\mathrm{rec}(c_1)$ meet $\mathrm{rec}(c_2)$, which is queried first, so they die. This is §3(b)'s cut "repaired" by putting $c_2$ into $Q$, and it does not need moving 40/77. In $\{c_3\}$ the strays survive, but they contain no whole queried recorded pair, so (S1\*) is unaffected.

## 4. Scope and what stays open

- **[paper proof]** (S1\*) for any $Q$ $\iff$ $(N_Q)$, under (H) and (Z-free), on every core.
- **[exact computation]** One INDUCED_B active row, all 16 $Q$, and 3 non-down-closed $Q$ through `check_row`.
- **[open]**
  - ~~A size or base condition that kills all of (N2) uniformly (route (b)).~~ Done in [REACHIND_N2.md](REACHIND_N2.md).
  - Whether non-down-closed $Q$ are reached from $[M]$ (P8h).
  - INDUCED5 hosts (P5k).
  - The published (non-active) row and the other INDUCED_TERM rows were not rerun here. REACHIND4 found the same two patterns on the published row.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind8.py | cmp - reachind8.log     # 2:01 wall, peak RSS 2.1 GB, single core
```
It imports `reach_fastrefine` (through `reachind2`), `reachind`, `reachind2`, `reachind4` and `induced_term` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions. Existing scripts and logs are unchanged, except for the link in REACHIND4 §4.
