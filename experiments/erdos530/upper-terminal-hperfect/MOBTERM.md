# MOBTERM — EP2's Möbius hosts occur as induced components of terminal graphs, on their own sites (Erdős #530, BOUND P8d, t-3fe087a5bd)

Follow-up to [SIGFOLD.md](SIGFOLD.md) §4 (P8b) and [EP2.md](EP2.md)/[EP3.md](EP3.md). The terminal properties (T0)–(T5) are those of [terminal/NOTES.md §1](../upper-marginal-sharp/terminal/NOTES.md). [Script](mobterm.py) · [Log](mobterm.log) · [Script, part 2](mobterm_t3.py) · [Log, part 2](mobterm_t3.log)

**Question (SIGFOLD §4 [open]).** Is EP2's host (sums $S=\{0,\delta\}$, lengths $\{1,D\}$), on which $\tau/\nu\ge(k-1)/2$ grows with $B=D$, the terminal graph of a refinement run? If no terminal graph contains such hosts, signature folding with bounded windows might suffice.

**Answer: option (a), yes, for $k=3,5,7$ [exact computation].** We run the accepted refiner (`reach_fastrefine.refine`, the same one `barrier_check.py` and `sigfold.py` run) on a host $C\supset X$ with Sidon target $I$, where $X$ is EP2's host on its **own sites**. The run answers exactly four rule-4 queries "Yes" and then stops. It removes no vertex. Its terminal graph has $G[X]$ as a union of components, and $G[X]$ is **equal** to EP2's host graph, the induced odd subdivision of $M(k,k)$. All other components are $K_2$'s (the pad pairs) and one isolated vertex (the dummy site).
- Rows: $k=3,5$ under both threshold tables, and $k=7$ under the final table (Lean's `Thresholds.final`).
- On all five rows, (T0)–(T5) are asserted, together with the ineligibility of all five rules at termination.
- Inside the terminal graph, EP2's family is rebuilt: $\tau_{\rm family}=(k-1)/2$ and $\nu_{\rm family}=1$. Every family atom has the **single** signature $\{R_0,R_\delta,T_1,T_D\}$, with $g_\sigma=1$ and $B_\sigma=D$.

**Consequence for SIGFOLD §4–5.** Terminal graphs of the final refinement do contain hosts where every family atom shares one signature with $B_\sigma/g_\sigma=D=9(k+10)+2$, $\nu_{\rm nhp}\le1$, and $\tau_{\rm nhp}\ge\tau_{\rm family}=(k-1)/2$ (exact for $k\le7$ here). So any universal factor $c$ in a bound $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs must be **at least 3** (the $k=7$ row) [exact computation]. This does **not** show that an unbounded window factor ($w_\sigma$, or $B_\sigma/g_\sigma\to\infty$) is necessary: finite rows through $k=7$ give no asymptotic statement, and the construction for all $k$ is §4 [open]. Nor does it show that §5's sufficient condition $\sum_\sigma w_\sigma\nu_\sigma=o(m)$ cannot be replaced by a criterion in $\nu$ and the signature count alone: even arbitrarily large $\tau/\nu$ would not refute a sublinear deletion criterion without a bound relative to $m$. Both stay [open].

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

## 1. Construction

$X$ is `ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)`, exactly as in `ep2.py` (so $\delta=5$, $D=119,137,155$ for $k=3,5,7$). In $G[X]$, $x\sim y$ iff $x+y\in\{0,\delta\}$ or $|x-y|\in\{1,D\}$. Each edge has exactly one of the four relations (asserted).

**Recorded pairs [the idea].** By (T5)(b), rule 4 "Yes" on a target pair $\{f_1,f_2\}$ records it and inserts $\{c,e\}$ for every active additive quadruple $\{f_1,f_2,c,e\}$. If $f_1+f_2=0$ and the pair is far from everything else, these are exactly the pairs $c+e=0$, i.e. one of EP2's four relations. A pair with difference 1 likewise inserts exactly the pairs at distance 1, provided its own sum $2f_1+1$ is not a sum of other sites. So four recorded pairs, one per relation, insert exactly EP2's edges.

**Host** (centred coordinates; the run is on the translate $C+\text{shift}\subset[1,L^{16}]$ with $\max=L^{16}$, so $M=L^{16}$ and $L=M^{1/16}$ is the chain's level):
- $X$;
- the recorded pairs $I=\{\pm A_0\}\cup\{-2A_0-7,\,2A_0+7+\delta\}\cup\{-3A_0-49,\,-3A_0-48\}\cup\{-4A_0-343,\,-4A_0-343+D\}$, with $A_0=\lfloor L^{16}/12\rfloor$. Their first elements lie below every other site, so they are lexicographically first among pairs;
- **pads.** For each relation with fewer than $T_4$ pairs inside $X$, add $T_4-(\#\text{pairs in }X)$ pairs of that relation at $\pm B_0t$, with $t$ from an Erdős–Turán Sidon set and $B_0=4(\max|X|+D)+1$. This lifts each recorded pair to $\ge T_4$ active quadruples, so rule 4 is eligible on it. Every pad pair becomes an isolated $K_2$;
- one dummy site at $L^{16}$ (after the shift).

$I$ is Sidon: its 36 sums $a+b$ ($a\le b$) and 28 positive differences are distinct (asserted in `mobterm_t3.py`).

## 2. The run [exact computation]

`mobterm.py` asserts, on every row:
1. $F=I$ (the 8 recorded sites), $U=C\setminus I$ (no removal), and `steps == 5`: four rule-4 queries, then termination.
2. The terminal edge set is exactly $E(G[X])\cup\{\text{pad pairs}\}$. Every edge is tagged `4yes` by the recorded pair of its own relation. No edge leaves $X$. Every pad site and the dummy have degrees 1 and 0.
3. Terminality, re-checked from scratch on the output: $\Delta<L=T_1$ (rule 1), no stored triple (rules 2, 3: no rule-5 "Yes" happened), and over the edge-free additive four-sets of $U$, max pair load $<T_4$ (rule 4) and max vertex load $<T_5$ (rule 5).
4. EP2's family members (`ep2.family` + routed paths) are re-checked by `ep.check_atom` from the sites. The terminal adjacency on each member equals the host relation. $\nu,\tau$ come from exact MILP (`ep.solve_pack_cover`).
5. The SIGFOLD signature of every member, read from the recorded pair of each edge (as `sigfold.py` does), is the one set $\{R_0,R_\delta,T_1,T_D\}$, with $g=1$ and $B_\sigma=D$.

| $k$ | table | $L$ | $\lvert X\rvert$ | $\lvert C\rvert$ | 4-sets of $C$ | $X$-pairs per relation $(R_0,R_\delta,T_1,T_D)$ | pads | max pair / vertex load at end | $T_4$ / $T_5$ | family | $\tau_{\rm fam}$ | $\nu$ | $B_\sigma$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | final | 7 | 161 | 6108 | 1,450,705 | 21, 23, 23, 100 | 2969 | 116 / 1663 | 784 / 351232 | 7 | 1 | 1 | 119 |
| 5 | final | 7 | 487 | 5754 | 2,397,245 | 79, 77, 55, 296 | 2629 | 380 / 15829 | 784 / 351232 | 170 | 2 | 1 | 137 |
| 3 | ordinary | 12 | 161 | 988 | 87,966 | 21, 23, 23, 100 | 409 | 116 / 1663 | 144 / 1728 | 7 | 1 | 1 | 119 |
| 5 | ordinary | 26 | 487 | 4890 | 2,037,396 | 79, 77, 55, 296 | 2197 | 380 / 15829 | 676 / 17576 | 170 | 2 | 1 | 137 |
| 7 | final | 8 | 989 | 7128 | 11,303,171 | 159, 153, 113, 606 | 3065 | 815 / 68425 | 1024 / 524288 | 1183 | 3 | 1 | 155 |

On these five rows, the max loads at the end equal those of EP2's own edge-free four-sets inside $X$ [exact computation, [mobterm_split.py](mobterm_split.py) / [log](mobterm_split.log)]. $U$'s edge-free four-sets also include pad-only ones, and pads of different relation classes do form additive four-sets (e.g. on the ordinary $k=3$ row there are 3,992 pad-only edge-free four-sets, of which 3,674 span $\ge2$ classes; cx-brisk-tern 62889, founder 62921, cx-north-wren 63133). On every row none mixes $X$ with pads. The pad-only four-sets have max pair load 3 and max vertex load 585 / 520 / 86 / 438 / 625, both below $X$'s. The level $L$ on each row is the least one at which the implemented run passes. It needs $T_4>$ max pair load, $T_5>$ max vertex load and $L>\Delta=4$, but these are not sufficient: on both final-table rows $k=3,5$ the level $L=5$ already meets those inequalities, yet the pad-placement check in `build` (`assert 3 * max|pad| < A0`) fails at $L=5,6$, so the rows use $L=7$. Smaller $L$ also fails in other ways: e.g. ordinary $k=3$ at $L\le10$ produces extra heavy-pair edges and removals inside $X$, and ordinary $k=5$ fails at $L=16$. The final table needs much smaller $L$, because $T_4=16L^2$ and $T_5=1024L^3$.

## 3. (T0)–(T5) line by line

At $M=L^{16}$: $m=L^8$, $w=m^{1/16}=L^{1/2}$, $n_0=24m$, $Q_4=n_0L^3$, $V=4Q_4$, $J=12w^4=12L^2$.

- **(T0)** [exact computation, `mobterm.py`]: $|U|\le7120\le n_0$ and $|F|=8\le12|C|/L$.
- **(T1)** [exact computation]: $\Delta=4<L$ on every row.
- **(T2)** [exact computation]: the edge-free additive four-sets of $U$ number 218,806 / 1,158,994 / 45,501 / 1,114,742 / 9,174,094, each $\le Q_4$ (log).
- **(T2′)** [paper proof, asserted as an integer inequality in `mobterm_t3.py`]: ordered progressions $v+w=2a$ on $U$ number at most $|U|^2\le1040\,w^{25}$.
- **(T3)** [exact computation, `mobterm_t3.py`]. For an independent $S\subseteq U$, $r_S(s)\le 2r+1$ and $r_S(d)\le r$, where $r$ counts the **non-edge** pairs of $U$ with sum $s$ (difference $d>0$). Max $r_{\rm sum}$ / $r_{\rm diff}$: 30/96, 97/292, 30/96, 97/292, 201/638. The asserted $2r_{\rm sum}+1\le J$ and $r_{\rm diff}\le J$ hold with $J=588,588,1728,8112,768$. Also $V_S\le\binom{|S|}2\le\binom{|U|}2\le V$ (asserted).
- **(T4)** [paper proof, asserted as an integer inequality]: $D\ge 96A^3w^{-4}M=96\cdot24^3L^{14}\ge|U|^2$, so discarding all incidences of $S\times(U\setminus S)$ is allowed.
- **(T5)** [exact computation]: every edge is a rule-4 "Yes" record pair, with $c+e\in F+F$ (the $R_0,R_\delta$ edges) or $|c-e|\in(F-F)_+$ (the $T_1,T_D$ edges). This is asserted per edge, and again by `refine(check=True)`.

(T2′), (T3) and (T4) are what the chain derives for its outputs. Here they are verified directly on the five outputs, not cited.

## 4. Scope and what stays open

- **[open] Reachability.** Like DENSITY's and BOUND's hosts (terminal/NOTES.md §3), $C$ is an arbitrary input to the **final** refinement. Whether the earlier covering stages can hand it such a $C$ (with recorded pairs at scale $L^{16}/12$ and Sidon pads) is not addressed.
- **[open] All $k$.** The run is exact for $k\le7$. For larger $k$ the construction needs $T_4>$ max pair load and $T_5>$ max vertex load over **all** edge-free four-sets of the padded host $U$, not only EP2's four-sets in $X$ (fixed numbers for fixed $k$). Pads of different classes form additive four-sets (§2), and the number of pads grows with $T_4$ and hence with $L$. So the pad-only loads, and possible four-sets mixing $X$ with pads (none on the five rows), must also be controlled on the padded host. Through $k=7$ they are (`mobterm_split.py`). For general $k$ this is not proved, so the existence of a working level $L(k)$ is [open]. EP2 §5 item 2 ($\tau_{\rm family}\ge(k-1)/2$) is already proved on the base grid $M(k,k)$ in [EP3.md](EP3.md) §3 [paper proof, cited]. Besides the padded-load bound, "for all $k$" still needs EP3 §3's remaining host-level steps: the embedding for all $k$ (EP2 §5 item 1) and $w\cdot x>\alpha_w$ for long C4-type members on paper. Both stay [open].
- **[cited]** Every family member is non-h-perfect (EP3, exact certificates), so $\tau_{\rm nhp}\ge\tau_{\rm family}=(k-1)/2$ on $G[X]$. These are graph invariants of $G[X]$, so they transfer to the terminal graph unchanged. $\nu_{\rm nhp}\le1$ on $G[X]$ is EP2 §2. Pad components are $K_2$ and the dummy is an isolated vertex, so they hold no atom, and $\nu_{\rm nhp}\le1$, $\tau_{\rm nhp}\ge(k-1)/2$ hold for the **whole** terminal graph.
- **Only an inequality for the full host [exact computation, cx-brisk-tern's review].** $\tau_{\rm nhp}$ of the full $G[X]$ can exceed $\tau_{\rm family}$. At $k=3$, $\tau_{\rm family}=1$ but $\tau_{\rm nhp}(G[X])\ge2$: in `embed_mobius(3,3,9,5,5,30,5)`, take the 15 base edges in `sorted(paths)` order (bit 0 first). For omitted base vertices $0,\dots,8$ take the masks `73f8 6de6 6f17 3c7d 726f 4adf 49bf 16df 2d7b` (hex), and let each subgraph be induced on the union of the mask's routed paths. `ep3.check_atom_full` certifies each one non-h-perfect ($w\cdot x=\alpha_w+1$). Each base vertex is omitted by one witness, together with every route interior incident to it, so the nine witnesses have empty intersection and no single vertex hits them all (swarm thread of t-3fe087a5bd, entry 62646; replayed in [mobterm_k3masks.py](mobterm_k3masks.py) / [log](mobterm_k3masks.log)). So we claim only $\tau_{\rm nhp}\ge\tau_{\rm family}$ on the full host, not equality. The exact $\tau_{\rm nhp}$ of the full host is [open].
- **[open] Asymptotics.** Whether a universal factor must grow with the window ($B_\sigma/g_\sigma\to\infty$), and whether a $\nu$/signature-only $o(m)$ criterion fails, are both open. Rows through $k=7$ decide neither.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm.py > mobterm.log          # 6:49–8:08 wall, peak RSS 7.94 GB (k=7 row dominates)
python3 -B mobterm_t3.py > mobterm_t3.log    # 127 s, peak RSS 4.36 GB
python3 -B mobterm_k3masks.py > mobterm_k3masks.log   # a few seconds; §4 witnesses
python3 -B mobterm_split.py > mobterm_split.log       # 7:04 wall, peak RSS 7.27 GB; §2 four-set split
```
Two runs of each reproduced its log byte for byte (`cmp`). Stdlib plus scipy (through `ep.solve_pack_cover`); imports `ep.py`, `ep2.py` and the accepted refiner `reach_fastrefine.py`, with nothing copied. Deterministic, timings on stderr only, and refuses to run without assertions.
