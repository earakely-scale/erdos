# REACHIND6: (Z-free) for INDUCED_TERM's pad layouts on general cores (Erdős #530, BOUND P5j, t-bd10a985a6)

This settles the first [open] line of [REACHIND4.md §4](REACHIND4.md), which asks for a paper proof of (Z-free) for INDUCED_TERM's pad layouts on general cores. (Z-free) is defined in REACHIND4 §1. The notation follows REACHIND4. [Script](reachind6.py) · [Log](reachind6.log)

(Named REACHIND6 because P5i's [REACHIND5.md](REACHIND5.md) took the previous name; the two notes are unrelated.)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a).**
- **[paper proof]** Both pad layouts are (Z-free) on **every** core $X$ under one explicit, input-checkable condition:
  - for `induced_term.build`: **(Hb)** $\max_X|x|\le 4\max X+2V$, where $V$ is the largest label value. This holds automatically when $X\subset\mathbb Z_{\ge0}$, as on every published row;
  - for `reachind.active_layout`: **(Ha)** $\text{spacing}\cdot(h+1)>R_X+S+D$.

  Both follow from a general two-condition lemma (§2): (C1) pads sit far from the core, and (C2) pad centres are spaced more than the residual differences.
- Combined with REACHIND4's corollary, REACHIND2's lemma for the $7^i$ hosts now reduces to depth-down-closure of $Q$ and the loads (G0)–(G3).
- **[exact computation]** `reachind6.py` asserts (C1), (C2) and (Hb)/(Ha), and checks (Z-free) exactly, on:
  - the 2 `it.rows()` cores × 2 layouts;
  - all 89 sweep realizations (45 INDUCED_B, 44 INDUCED5) under build;
  - 6 cores drawn with `random.Random(530)`, two of them with negative sites, × 2 layouts.

  It finds 0 (Z) pairs. A negative control with a core violating (C1)/(Hb) produces exactly one (Z) pair, so (C1) cannot simply be dropped.

## 1. The pad-layout rule (cited code)

Pads are placed by `induced_term.build` (l. 36–69) and by `reachind.active_layout` (l. 37–74). Both are imported unchanged.

For each label $c$ in order:
- the layout appends $\mathrm{need}_c=\max(0,T_4-\#\{\text{single-label }X\text{-pairs of }c\})$ pads;
- pad number $j$ overall gets a **centre** $t=\beta k_j$:
  - a sum label $s$ gets the pad $(s-t,\ t)$;
  - a length label $d$ gets the pad $(t,\ t+d)$.

The two layouts differ only in $\beta$ and $k_j$, where $e_j$ comes from `sidon_et` (Erdős–Turán, $e=2pj'+(j'^2\bmod p)+1$):

| layout | $\beta$ | $k_j$ |
|---|---|---|
| `build` | $B_0=4(\max X+V)+1$ | $e_j\ge1$ |
| `active_layout` | spacing $=149>V$ (asserted there) | $h+e_j$, $h=\max e$ |

The centres are distinct, since each pad takes the next $e_j$. Their least gap $g$ satisfies $g\ge p+1\ge2$: for $j'_1>j'_2$, $e_1-e_2\ge 2p-(p-1)$.

So every site of $X\cup P$ is one of:
- **core:** $x\in X$;
- **P+:** $\beta k+a$, with $a=0$ for a sum pad, $a\in\{0,d\}$ for a length pad $d$;
- **P−:** $-\beta k+s$, the other site of a sum pad $s$.

Each pad has exactly one centre $k$, so the P± sites with centre index $k$ all belong to the same pad.

## 2. The lemma [paper proof]

**Lemma.** Fix the following:
- a finite core $X$;
- pairwise distinct labels, all with values $\ge1$;
- pads as in §1 with distinct centres $k\ge k_{\min}\ge1$ and least gap $g$.

Let $R_X=\max|x|$, let $S$ and $D$ be the largest sum and length values, and let
$$\Delta=\{s-s'-a\}\cup\{\pm d+a_1-a_2\}\cup\{\pm d-s_1+s_2\}\qquad(s,s',s_1,s_2\text{ sums};\ d\text{ a length};\ a,a_1,a_2\in\{0\}\cup\text{lengths}).$$
If
- **(C1)** $\beta k_{\min}>R_X+S+D$, and
- **(C2)** $\beta g>\max|\Delta|$,

then (Z-free) holds. That is, for every label $c$, the pairs of $X\cup P$ with $c$'s sum or length are exactly $c$'s completions: the $X$-pairs carrying $c$ and $c$'s pads.

*Proof.* An $X$-pair with $c$'s value carries $c$ by definition, so it is a completion. Every other pair contains a pad site. We go through the site types, using $0\le a\le D$ and $1\le s\le S$.

*Sum $=s$:*
- **core + P+:** $\beta k=s-x-a\le S+R_X$. This contradicts (C1).
- **core + P−:** $\beta k=x+s'-s<R_X+S$. This contradicts (C1).
- **P+ + P+:** the sum is $\beta(k_1+k_2)+a_1+a_2\ge2\beta k_{\min}>S$. This includes the two sites of one length pad.
- **P− + P−:** $\beta(k_1+k_2)=s_1+s_2-s<2S<2\beta k_{\min}$. The two sites lie in different pads, since a pad has only one P− site.
- **P+ + P−:**
  - If $k_1=k_2$, it is one sum pad $s'$ with $a=0$, and its sum is $s'$. That equals $s$ only for $c$'s own pad, which is a completion.
  - Otherwise $\beta(k_1-k_2)=s-s'-a\in\Delta$, and $|\beta(k_1-k_2)|\ge\beta g$. This contradicts (C2).

*Length $=d$:*
- **core – P+:** $\beta k=x-a\pm d\le R_X+D$. This contradicts (C1).
- **core – P−:** $\beta k=s'-x\pm d\le S+R_X+D$. This contradicts (C1).
- **P+ – P+:**
  - If $k_1=k_2$, it is one length pad $d'$, with length $d'$. That equals $d$ only for $c$'s own pad.
  - Otherwise $\beta(k_1-k_2)=\pm d-a_1+a_2\in\Delta$. This contradicts (C2).
- **P− – P−:** $k_1\ne k_2$, so $\beta(k_2-k_1)=\pm d-s_1+s_2\in\Delta$. This contradicts (C2).
- **P+ – P−:** $\beta(k_1+k_2)=s_2-a_1\pm d\le S+D<2\beta k_{\min}$. This contradicts (C1).

So every pair with $c$'s value is an $X$-pair carrying $c$ or a pad of $c$. Conversely, every completion has $c$'s value. $\square$

**Corollary (build).** If (Hb) $R_X\le4\max X+2V$, then `induced_term.build`'s layout is (Z-free).

*Proof.*
- Here $\beta=B_0=4\max X+4V+1$, $k_{\min}\ge1$ and $g\ge2$.
- (C1): $\beta k_{\min}\ge 4\max X+4V+1>R_X+2V\ge R_X+S+D$.
- (C2): every $\delta\in\Delta$ has $|\delta|\le 2V$. Also $R_X\ge0$ and (Hb) give $4\max X+2V\ge0$, so $\beta\ge 2V+1$ and $\beta g>2V$. $\square$

(Hb) holds whenever $X\ge0$, which covers every INDUCED_B and INDUCED5 realization in the sweep: their minima lie in $\{1,3,5,\dots,19\}$.

**Corollary (active).** If (Ha) $149(h+1)>R_X+S+D$, then `reachind.active_layout`'s layout is (Z-free).

*Proof.* (C1) is (Ha), since $k_{\min}\ge h+1$. (C2): spacing $>V$ is asserted by `active_layout`, and $g\ge2$, so $\beta g>2V\ge\max|\Delta|$. $\square$

Here $h\approx 2p^2$ with $p\ge$ the number of pads, so (Ha) holds by a factor $>8\cdot10^6$ on every active row below.

**Consequence.** Combine this with REACHIND4 §2's corollary:
- (S1\*) holds on every core $X$ meeting (Hb) (resp. (Ha)) and (H), for every depth-down-closed $Q$;
- REACHIND2's lemma for the $7^i$ hosts then needs only down-closure of $Q$ and the loads (G0)–(G3).

## 3. Exact computation [exact computation]

`reachind6.py` builds the pads with the unchanged layout code. For each core it:
- recovers $\beta$ and every centre from the returned pads, asserting the §1 form, distinct centres $\ge1$, and label values $\ge1$;
- computes (C1), (C2) and (Hb), asserting (Hb) ⇒ (C1)∧(C2) for build, and $g\ge2$ ∧ (C2) for active;
- checks (Z-free) exactly. For each label and each site $y\in X\cup P$, it tests the partner $s-y$ or $y+d$, $O(|X\cup P|\cdot K)$, and compares the result with the completions.

| set | cores × layouts | $\lvert X\cup P\rvert$ | (C1), (C2), (Hb)/(Ha) | (Z) pairs |
|---|---|---:|---|---:|
| `it.rows()` INDUCED_B $F(5,15)$, INDUCED5 $F(5,13)$ | 2 × {build, active} | 4,032–6,248 | all hold | 0 |
| sweep realizations, odd $5\le a\le b\le21$ | 89 × build | 4,656–6,258 | all hold | 0 |
| random, seed 530: $\lvert X\rvert\in\{10,12,14,16,12,14\}$, ranges $[0,60]$…$[-30,50]$, 2 sum + 2 length labels from the core's own pairs | 6 × {build, active} | 5,404–6,274 | all hold | 0 |
| negative control: $X=\{0,3,10,25,-207\}$, labels s13, s28, d7, d15 | 1 × build | 6,273 | (C1), (Hb) fail; (C2) holds | **1** |

On INDUCED_B $F(5,15)$ under build:
- $R_X+S+D=261<\beta=897$;
- $g=3215$ and $\max|\Delta|=74$.

Under active:
- $\beta k_{\min}=149\cdot14{,}380{,}891$ and $g=2773$.

In the control, $B_0=213$ and the core site $x=13-B_0-7=-207$ lies at distance 7 = d7 from the P− site $13-B_0=-200$ of s13's first pad ($k=1$). The exact check finds exactly this one (Z) pair, $\{-207,-200\}$, which the script asserts. So when (C1) fails, (Z-free) can fail on a core even with build's own layout. Such a core has $\min X\ll-\max X$, which no INDUCED realization has.

## 4. Scope and what stays open

- **Proved:** (Z-free) for both INDUCED_TERM-style pad layouts on every core meeting (Hb) (resp. (Ha)), for every distinct label set with values $\ge1$. Every published and sweep core meets it.
- **Not covered:** label sets with a sum value $\le0$, which needs a core with negative sites. The lemma's bounds use $s\ge1$. Re-deriving (C1) with $S=\max|s|$ is routine, but it is not done or checked here.
- **[open], unchanged:** non-down-closed $Q$ (REACHIND4 §4 item 2), full-chain reachability (P8h), and the load bounds (G0)–(G3) on general cores. → Addressed in [REACHIND9.md](REACHIND9.md) (P5m): (a) [paper proof] for the build layout (Theorem 1, explicit core/label inequalities); for the active layout an exact reduction to $\pm1$ near-relations among the Erdős–Turán pad indices, whose general bound stays [open].

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind6.py | cmp - reachind6.log     # 1.5 s wall, peak RSS 64 MB, single core
python3 -B reachind4.py | cmp - reachind4.log     # unchanged, still passes
```
Standard library only, plus NumPy/SciPy pulled in at import by `induced_term`. It imports `induced_term`, `reachind`, `induced_b`, `induced5` and `reach_fastrefine` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions. Existing scripts and logs are unchanged.
