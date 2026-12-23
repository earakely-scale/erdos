# REACHIND2: when the ordinary stage preserves a padded input (Erdős #530, BOUND P5f, t-999a81f094)

This follows up the "No general lemma [open]" line of [REACHIND.md §3](REACHIND.md). The refiner is the accepted `reach_fastrefine.refine`, unchanged, at the ordinary table $T=(\ell,\ell,\ell^2,\ell^2,\ell^3)$. [Script](reachind2.py) · [Log](reachind2.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
- **Option (a) [paper proof]** for every padded input that meets the structural hypothesis (S) of §1. The lemma (§3) covers both behaviours at once. Let $Q$ be the set of labels with at least $\ell^2$ completions. The ordinary stage answers one rule-4 "Yes" for each label of $Q$, deepest first. It queries nothing else, removes nothing and returns $F\cup U=C$. The idle case is $Q=\varnothing$ and the active case is $Q$ = all labels. The other hypotheses are explicit load bounds in terms of the pad counts $m_c$, the label count and the core numbers $n,\Delta,R$.
- **Option (c) for INDUCED_TERM's $7^i$ hosts.** For that class, (S) is the one named extra hypothesis, more precisely its part (S1\*). Size bounds do not imply it. §4 gives two kinds of four-set, both found on REACHIND's rows, that a general proof has to handle. **[exact computation]** On all four REACHIND rows, (S) and every load hypothesis hold, and the refiner's output equals the lemma's conclusion.

## 1. Setting and the hypothesis (S)

The input is $C=X\cup P\cup I\cup\{\delta\}$:
- a core $X$ of $n$ sites;
- labels $c_1,\dots,c_K$, each a sum $s$ or a length $d$, pairwise distinct;
- **pads** $P$: disjoint pairs outside $X$, each carrying exactly one label, with $m_c$ pads of label $c$;
- **recorded pairs** $\mathrm{rec}(c)$, one per label, of the form $(f,s-f)$ or $(f,f+d)$, whose union is the Sidon target $I$;
- a dummy $\delta$.

A **completion** of $c$ is an $X$-pair carrying $c$ or a pad of $c$. Write $x_c$ for the number of $X$-pairs carrying $c$, $\mathrm{single}_c$ for those carrying no other label, and $D_c=x_c+m_c$. $G[X]$ is the graph of labelled $X$-pairs, with maximum degree $\Delta$. As in INDUCED_TERM2, $R=r_s+r_d$, where $r_s$ and $r_d$ are the largest multiplicities of a sum and of a positive difference over the pairs of $X$. The **depth** of a recorded pair is its least site; "deeper" means smaller.

A four-set (four distinct sites, $y_1+y_2=y_3+y_4$) is **normal** if it is
- (N1) $\mathrm{rec}(c)\cup q$ with $q$ a completion of $c$,
- (N2) $p\cup q$ with $p$ a pad and $q$ a completion of $p$'s label, or
- (N3) contained in $X$.

Every other four-set is **stray**. A stray four-set **survives $Q$** if it meets no recorded pair of a label in $Q$.

**(S)**
- (S2) $\delta$ lies in no four-set.
- (S4) For each recorded pair, its least site is the least site of $C$ outside the deeper recorded pairs.
- (S1\*) Let a stray four-set contain all of $\mathrm{rec}(c)$ for some $c\in Q$. Then it also contains a site of $\mathrm{rec}(c')$ for some deeper $c'\in Q$.

MOBTERM / INDUCED_TERM / REACHIND hosts put the recorded pairs at depth $-iA_0-7^i$, far below $X\cup P$, and $\delta$ at the top. (S4) and (S2) then follow from the scale separation. (S1\*) is the substantive part.

## 2. Load counts [paper proof]

Count the initial four-sets through each pair and vertex, separating the normal from the stray ones. Let $\sigma(\cdot)$ be the number of stray four-sets through a pair or vertex, and $\ell(e)$ the set of labels an $X$-pair $e$ carries.

| Pair or vertex | Normal four-sets through it | Reason |
|---|---|---|
| $\mathrm{rec}(c)$, or a pad of $c$ | exactly $D_c$ | (N1)/(N2) with the other completions and $\mathrm{rec}(c)$ |
| $X$-pair $e$ | $\le R-2+\sum_{c\in\ell(e)}(m_c+1)$ | (N3): one per other pair with the same sum or difference; (N1)/(N2): $\mathrm{rec}(c)$ and the $m_c$ pads |
| (recorded or pad site, any site outside its own pair) | $\le2$ | the completion through $z$ is $\{z,s-z\}$ or $\{z,z\pm d\}$ |
| two sites of different recorded pairs | $0$ | (N1) holds only one recorded pair |
| a recorded or pad site of $c$ | $D_c$ | as for its pair |
| $z\in X$ | $\le\frac{(n-1)(R-2)}{3}+\sum_{e\ni z,\,e\in G[X]}\sum_{c\in\ell(e)}(m_c+1)$ | each (N3) four-set is counted by its 3 pairs at $z$ |

Two sums cannot both hold, and a sum and a length determine the pair. So no four-set is counted twice in a row. A pair carries at most one sum label and one length label.

## 3. The lemma [paper proof]

Set $Q=\{c:D_c\ge\ell^2\}$. Let $\sigma_P$ and $\sigma_V$ be the largest numbers of stray four-sets that **survive $Q$** through one pair and through one vertex. Define

$$P^*=\sigma_P+\max\Bigl(2,\ \max_{c\notin Q}D_c,\ \max_{e\subset X}\bigl(R-2+\textstyle\sum_{c\in\ell(e)\setminus Q}(m_c+1)\bigr)\Bigr),$$
$$V^*=\sigma_V+\max\Bigl(\max_{c\notin Q}D_c,\ \max_{z\in X}\bigl(\tfrac{(n-1)(R-2)}{3}+\textstyle\sum_{e\ni z}\sum_{c\in\ell(e)\setminus Q}(m_c+1)\bigr)\Bigr).$$

**Lemma.** Assume (S) and the following:
- (G0) $\mathrm{single}_c+m_c\ge\ell^2$ for every $c\in Q$;
- (G1) $\Delta<\ell$;
- (Grec) every pair containing a recorded site, other than $\mathrm{rec}(c)$ for $c\in Q$, has initial load $<\ell^2$ (by §2 that load is $\le2+\sigma$);
- (G2) $P^*<\ell^2$;
- (G3) $V^*<\ell^3$.

Then the ordinary run takes $|Q|+1$ steps. Each of the first $|Q|$ steps is a rule-4 "Yes" on $\mathrm{rec}(c)$, for $c\in Q$ in order of depth, deepest first. The run then stops with:
- $F=\bigcup_{c\in Q}\mathrm{rec}(c)$ in that order;
- $U=C\setminus F$, so nothing is removed and $F\cup U=C$;
- edge set exactly the completions of the labels in $Q$, each tagged `4yes` by the recorded pair of its first-queried label.

The idle case is $Q=\varnothing$: one step, $F=E=\varnothing$. The active case is $Q$ = all labels, where the output is $X$ with $G[X]$ as edges plus the pad edges.

*Proof.* The proof inducts over $Q$ in order of depth. Rule 5 never fires before the last step (shown below), so no triple is ever stored. Hence rules 2 and 3 are never eligible.

Before the query of $c\in Q$, the edges are the completions of the already queried labels. Degrees are at most $\Delta<\ell=T_1$ on $X$, 1 on pads and 0 elsewhere, so rule 1 is ineligible by (G1).

Rule 4 takes the first pair, in lexicographic order, of the initially eligible set that is still eligible. A pair before $\mathrm{rec}(c)$ in that order has its first site
- in a deeper recorded pair of $Q$, already removed, so its load is 0; or
- in a deeper recorded pair outside $Q$, ineligible from the start by (Grec), and loads never rise; or
- equal to the least site of $\mathrm{rec}(c)$, paired with something other than its partner, ineligible by (Grec).

By (S4), no other first site precedes it.

$\mathrm{rec}(c)$ itself was initially eligible: its load is $\ge D_c\ge\ell^2$. It is still eligible. Its (N1) four-sets with the pads of $c$ and the single-label $X$-pairs of $c$ contain no edge and no removed site, so its live load is $\ge\mathrm{single}_c+m_c\ge\ell^2$ by (G0).

Rule 4 has priority over rule 5, and $\mathrm{rec}(c)\subset I$. So the step is a "Yes": it records $\mathrm{rec}(c)$ and inserts the other two sites of each live four-set through it. The live normal ones give exactly the completions of $c$ that are not yet edges. Every stray one is dead by (S1\*), because it contains a site of a deeper, already removed, recorded pair of $Q$. So no edge touches a recorded site.

After the last query of $Q$, the live four-sets are:
- (N3) four-sets without edges;
- (N1)/(N2) four-sets of labels outside $Q$;
- strays that survive $Q$.

(N1)/(N2) four-sets of $Q$ labels are dead: their recorded sites are removed and their pads are edges. With §2 this bounds every live pair load by $P^*<\ell^2$ and every live vertex load by $V^*<\ell^3$. So rules 4 and 5 are ineligible. They stay so, since loads never rise, and the run stops. $\square$

Strays that survive $Q$ only weaken (G2)/(G3) by $\sigma_P,\sigma_V$. A stray four-set containing a whole recorded pair of $Q$ **without** a deeper $Q$-site would do real damage: its "Yes" would join an $X$- or pad site to a recorded site of a shallower or non-$Q$ label. That is why (S1\*) is a hypothesis and not a load term.

## 4. REACHIND's four rows [exact computation]

`reachind2.py` rebuilds each row with `reachind.make_row`, unchanged. It enumerates **all** additive four-sets of $C$ and asserts the following:
- (S2), (S4) and (S1\*);
- every pad carries exactly its own label;
- every initial pair and vertex load equals or obeys its §2 bound after the stray four-sets are subtracted;
- (Grec), (G0)–(G3).

It then runs the refiner at the ordinary table and asserts the lemma's conclusion: steps, query order, $F$, no removal, the exact edge set, all tags `4yes`, and end loads $\le P^*,V^*$.

| Row | $\ell$ | $\lvert C\rvert$ | four-sets | stray (surviving $Q$) | $D_c$ | $Q$ | $P^*$ vs $\ell^2$ | $V^*$ vs $\ell^3$ | measured end loads |
|---|---:|---:|---:|---:|---|---|---|---|---|
| published INDUCED_B $F(5,15)$ | 49 | 6,257 | 1,232,765 | 168 (168) | 784, 785, 784, 785 | $\varnothing$ (idle) | 1,584 < 2,401 | 3,365 < 117,649 | 1,569 / 3,170 |
| published INDUCED5 $F(5,13)$ | 49 | 4,687 | 923,918 | 725 (725) | 784, 784, 784 | $\varnothing$ (idle) | 797 < 2,401 | 2,922 < 117,649 | 785 / 2,359 |
| active INDUCED_B $F(5,15)$ | 26 | 5,393 | 916,807 | 2 (0) | 676, 677, 676, 677 | all 4 | 20 < 676 | 140 < 17,576 | 10 / 30 |
| active INDUCED5 $F(5,13)$ | 26 | 4,039 | 686,511 | 0 | 676, 676, 676 | all 3 | 13 < 676 | 82 < 17,576 | 5 / 13 |

The script finds two kinds of stray four-set.
- **Three recorded sites and one core site** (both INDUCED_B rows, 2 each). An example is $f_2+(112-f_1)=f_1+77$, with $f_i=-iA_0-7^i$. In general it needs $z=s+2\cdot7^i-7^{2i}\in X$; here $i=1$, $s=112$, $z=77$. It contains all of $\mathrm{rec}(\text{sum }112)$ and one site of the deeper $\mathrm{rec}(\text{sum }117)$. So (S1\*) holds here exactly because the deeper label is in $Q$ too. If only sum 112 were in $Q$, its "Yes" would insert the edge $\{f_2,77\}$. These are the four-sets INDUCED_TERM2 warns about for large cores. Base-5 digits rule them out there (its Lemmas 1–2).
- **Three pad sites and one core site** (published rows only: 166 and 725). The published pads use untranslated Erdős–Turán indices, so they admit three-term relations $t_a=t_b+t_c$ (for example $-t_a+t_c=-t_b$ with core site 5). They survive the idle stage but are harmless there: they add at most 2 or 3 to a pair load. The active rows use the translated indices $149(h+e_j)$ with $h+e_j\in[h+1,2h]$. There $t_a=t_b+t_c$ is impossible, since $t_b+t_c\ge2h+2$, and the script finds none.

## 5. Scope and what stays open

- **Where (S) is proved.** For INDUCED_TERM2's hosts (submitted P5d, base-5 recorded digits and MOBTERM_LK-translated pads, under $4(H+\Lambda)<A$), that note's Lemmas 1–4 give (S2), (S4) and (S1\*) with **no** stray four-sets at all. On those hosts the lemma reduces to the load hypotheses (G0)–(G3), with $\sigma_P=\sigma_V=0$. Its Lemmas do not depend on the threshold table. This relies on P5d's lemmas, which are submitted but not yet accepted.
- **[open]** For INDUCED_TERM's $7^i$ hosts, no paper proof of (S1\*) is given for general cores. Stray three-record four-sets exist as soon as some $s+2\cdot7^i-7^{2i}$ (or a similar combination) lies in $X$. (S1\*) then holds only if the labels involved are both in $Q$ or both outside it. The same holds for mixed inputs ($\varnothing\ne Q\ne$ all labels) of the $7^i$ type. → Addressed in [REACHIND4.md](REACHIND4.md) (P5h): (S1\*) holds for every depth-down-closed $Q$ on every core under scale separation and a checkable no-(Z)-pair condition [paper proof]; a non-down-closed $Q$ breaks it on active INDUCED_B [exact computation].
- Not re-checked: (T0)–(T5) on the outputs (REACHIND does this on the same rows) and the final stage. Reachability from $[1,M]$ is out of scope (P8h's kind).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind2.py | cmp - reachind2.log     # 289 s wall, peak RSS 5.35 GB, single core
```
Standard library, plus NumPy/SciPy via `induced_term` → `mobterm` → `ep` at import. It imports `reach_fastrefine`, `reachind` and `induced_term` unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions. `reachind.py`, `induced_term.py` and their logs are unchanged.
