# Enumerating positive maximum-weight matching rules on five vertices

**[computation]** On the five-cycle there are 120 labelled rules and 12 classes under automorphisms. On the five-cycle with a chord there are 2,184 labelled rules and 1,092 classes. For each graph the complete set of canonical rule tables equals the output of the independent full-subset search in `antihole/enum_fast.py`. The comparison uses all 32 or 64 entries of every table. [Validation log](logs/enum_star.log)

**[cited: NOTES.md §1]** A rule on the line graph $L(H)$ selects a matching among the retained edges of $H$. For a positive generic weight vector $a$, write $M_a(X)$ for the unique maximum-weight matching of $X\subseteq E(H)$. These rules are inputs to the whole-box odd-set inequality check. [Line-graph reduction](NOTES.md)

## Which comparisons determine a rule

**[proved]** Suppose $M=M_a(X)$ and $N=M_b(X)$ differ. Each component $C$ of their symmetric difference is an alternating path or even cycle. The edges of $M$ outside $C$ avoid every vertex of $C$, so any matching of the retained edges of $C$ can replace $M\cap C$. By uniqueness, $M\cap C$ is the unique winner there for $a$. The same argument gives the opposite alternating matching $N\cap C$ for $b$. Positivity rules out a one-edge component, where the edge always wins. On five vertices this leaves paths of two, three or four edges and four-cycles. Consequently the winners on just these supports determine the entire rule.

**[proved]** Two incident edges reveal their relative weight, so the two-edge paths specify the order at every star. On a three-edge path the middle edge competes with the pair of outer edges. On a path with successive edges $1,2,3,4$, the inclusion-maximal matchings are $13,14,24$, writing $ij$ for the pair of edges. The star comparison of $1$ with $2$ settles $14$ against $24$, and that of $3$ with $4$ settles $13$ against $14$. Whenever two alternatives survive they are $13$ and $24$. A four-cycle has just its two opposite pairs as maximal matchings.

**[computation]** In the five-cycle control, edges $1,0,2$ form a path in that order. Raising the weight of edge 0 from 5 to 9, with the other four weights fixed at $3,4,2,1$, preserves all star orders and changes the winner from edges 1 and 2 to edge 0. The same holds after the binary perturbation below. [Validation log](logs/enum_star.log)

**[proved]** More generally, discard a candidate $T$ on a support if its edges inject into another candidate $S$, each edge mapping to itself or to a heavier incident edge. The difference $a(S)-a(T)$ is the sum of the strict star differences and the weights of any spare edges of $S$. At least one term occurs for distinct matchings. This gives an exact additive certificate for each such discard. After these comparisons, every undecided support has two alternatives, and their union is the support. Each feasible choice of their sign therefore changes the winner on an actual retained set. This identifies the feasible sign lists in a fixed star order with its labelled rules.

## Star orders and integer certificates

**[proved]** Orient incident-edge comparisons from heavier to lighter in $L(H)$. The orientation is acyclic. Its sources form a nonempty matching. Remove all sources together and repeat. Every edge in the next layer was adjacent to a source in the preceding layer, since it had an incoming edge until that layer was removed. Conversely, any ordered partition into nonempty matchings with this adjacency property is realized by giving each layer a successively smaller positive weight. Its successive source sets recover the partition. This characterizes all realizable star orders, including ones admitting several total orders of the edges.

**[proved]** Encode each layer by its edge mask. At each prefix keep the smallest next mask in its orbit under the automorphisms fixing the prefix. Induction gives exactly the lexicographically least layer tuple in every orbit. The stabilizer of a completed tuple acts on its feasible sign lists. Keeping the least full table under this stabilizer gives one representative per rule class. The labelled multiplicity is $|\operatorname{Aut}(H)|$ divided by the size of the table stabilizer.

**[proved]** For each strict comparison let a row of $D$ be the incidence vector of the proposed winner minus that of its competitor. Strict feasibility with $a>0$ is equivalent by scaling to $a\ge1$, $Da\ge1$. The search carries an integer witness down the side it realizes. On the other side it minimizes $z\ge0$ subject to $a\ge1$ and $Da+z\mathbf 1\ge1$. A feasible solution with $z<1$ scales to a strict witness. If the strict system is infeasible, the dual supplies nonzero multipliers $y\ge0$ with $D^T y\le0$. Indeed $z>0$ at the optimum forces $\sum y_i=1$, and the lower bounds on $a$ give $D^T y\le0$. This is a contradiction certificate for $Da>0$ and $a>0$.

**[proved]** Every feasible finite strict system admits a rational point by openness, and clearing denominators gives positive integers $w_i$. Replacing $w_i$ by $2^{|E|}w_i+2^i$ preserves all strict subset-sum comparisons, since the sum of the binary perturbations is less than $2^{|E|}$. Their residues make every subset sum distinct.

**[computation]** HiGHS proposes a point or dual multipliers. The checker verifies a positive integer point against every active row, or verifies the integer multipliers and their componentwise sum. It rechecks each reused certificate on the current rows. At each leaf it maximizes the integer weights over **every matching of every retained set**. It compares the resulting table with the take-or-omit recurrence in `lg_check.rule`, the star order, and every recorded local winner. [Enumerator](enum_star.py)

## Denser graphs and replay

**[computation]** The five-vertex graph names and edge indices follow `lg_check.py`. The table counts every star order. The last column gives the complete rule enumeration for one selected orbit on each graph. [Validation log](logs/enum_star.log)

| Graph | Labelled star orders | Star-order orbits | Undecided comparisons per orbit | Checked orbit ID and rule classes |
| --- | ---: | ---: | ---: | --- |
| H5:m8#2 | 7,968 | 996 | 10–25 | 498 gives 388 classes |
| H5:m8#1 | 9,528 | 2,382 | 7–26 | 1,191 gives 309 classes |
| H5:m9#1 | 66,240 | 5,520 | 16–38 | 2,760 gives 1,004 classes |

**[proved]** An independent labelled count uses inclusion–exclusion on the sources. For each nonempty matching $S\subseteq X$, orientations in which every edge of $S$ is a source correspond bijectively to acyclic orientations on $X\setminus S$, by directing all incident comparisons out of $S$. Thus $F(\varnothing)=1$ and $F(X)=\sum_S(-1)^{|S|-1}F(X\setminus S)$. **[computation]** This recurrence agrees with the sum of the star-orbit sizes on all three dense graphs. [Validation script](validate_enum_star.py)

**[computation]** Run these commands in this directory with Python, NumPy and SciPy. The replay runs `enum_fast.py` in fresh temporary directories. The enumeration command streams one JSON object per class with its orbit ID, positive integer weights, full table and labelled multiplicity. Orbit ranges are zero-based and half-open. From Python, iterate `StarEnumerator(name).rules(orbit_id)`. The method `representative(table)` maps a labelled table into the output convention.

```sh
./run_enum_star.sh > replay.log
cmp replay.log logs/enum_star.log
python3 -IB enum_star.py orbits 'H5:m8#2' 'H5:m8#1' 'H5:m9#1'
python3 -IB enum_star.py enumerate 'H5:m8#2' --orbits 498 499 > orbit498.jsonl
```

**[cited: supplied Erdős #530 papers, abstracts]** Phal–Gemini prove an upper coefficient below one. Bailleul–Riblet prove the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof in the supplied collection of $2/(3\sqrt3)$, also proved by Park. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

## The eight-edge graph H5:m8#1

**[computation]** Let $H$ be $K_5$ with the incident edges $24$ and $34$ removed. The catalog edge order is $01,02,03,04,12,13,14,23$. Retain each edge $e$ independently with probability $\pi_e$. For a rule selecting a matching of the retained edges, let $\gamma_e$ be its probability of selecting $e$ when $e$ is forced present. For every $\pi\in[0,1]^8$, every generic positive maximum-weight rule on $H$ satisfies

$$
\sum_{e\in E(H)} \pi_e(2-\pi_e)\gamma_e^2 \le 2 .
$$

**[computation]** The census certified all **628,330 classes**, representing **2,513,320 labelled rules** in 2,382 star-order orbits. The orbit counts ranged from 15 to 2,824 classes. The total exceeds the constructive lower bound of 152,348 classes in task t-8400782b76, message 43711. The original Bernstein box sufficed for 445,304 classes. The other 183,026 required 209,761 midpoint bisections altogether, with maximum depth 2. [Census and certificate log](logs/m8_1.log) · [Counts, verdicts and timings per orbit](logs/m8_1_orbits.tsv)

**[proved]** The four automorphisms counted here are the full automorphism group of $L(H)$. Edge $01$ is the unique line-graph vertex of degree six, and $23$ is its unique non-neighbour among the other vertices. The two remaining degree-four vertices are $04$ and $14$. The degree-five vertices $02,03,12,13$ form a square. Each of $04,14$ identifies one side, and each vertex on that side has a unique neighbour on the opposite side. The images of $04$ and of one vertex on its side therefore determine the automorphism, giving at most four choices. Swapping $0,1$ and swapping $2,3$ realize all four.

**[computation]** Let $G$ be a finite graph and let $S\subseteq V(G)$ induce a copy of $H$. The displayed inequality with the sum over $E(G[S])$ holds for **every matching rule on $G$**, including every randomized maximum-matching rule. For strictly positive retentions on $H$, the support-function lemma extends the generic-weight certificates to every rule. For a fixed conditional law of the matching on each retained set, $\gamma_e$ is a polynomial in the other retentions, so continuity includes zero coordinates. Lemma L2 restricts any rule on $L(G)$ to the induced edges with the same $\gamma_e$ for each of them. On $L(H)$ itself, nonnegativity together with the star, triangle and full five-vertex inequalities describes the matching polytope. Thus (C) and (C_max) hold on $L(H)$. [Support-function Lemma 1d](../cmax/NOTES.md) · [Line-graph Lemma L2](NOTES.md)

**[proved]** The two missing edges of an eight-edge simple graph on five vertices either share a vertex or form a matching. The second case is the wheel H5:m8#2. Together the two censuses prove the odd-set inequality on every line graph for every five-vertex set inducing exactly eight edges. [Wheel census](#the-eight-edge-graph-h5m82)

**[proved]** Every edge of $H$ has a disjoint edge. The three remaining vertices support three possible edges, at most two of which were removed. A positive maximum-weight matching of the full graph therefore has exactly two edges and attains equality at $\pi\equiv1$. **[computation]** At the weakened bound $19/10$, all 500 control classes failed. The first recorded witness had all eight retentions equal to one and exact value 2. The control exited with status 1. [Negative-control log](logs/m8_1_negative.log)

**[computation]** The pilot sampled ten star-order orbits uniformly, then ten distinct classes uniformly within each. On those 100 classes, the two accepted checkers agreed on every one of the 6,561 root coefficients and certified every class. The measured means were 40.86 ms per class for `lg_check` and 10.47 ms for the reference `girth5` coefficient and certificate loops. Before the census, this sample projected 404,464 classes (estimated standard error 114,635), 0.228 core-hours for enumeration, 4.980 for certification with `lg_check` and 1.246 for certification with `girth5`. [Pilot measurements](logs/m8_1_pilot.log)

**[computation]** The exhaustive run used `StarEnumerator.rules` to enumerate the witnessed classes. For each table it summed the accepted midpoint checker's split groups with integer arrays. Each scaled sum is at most $8\cdot256$ and the first table of every orbit also matched the reference coefficient loop. All subdivisions used the checker's Python-integer arithmetic. Timing each orbit’s rule loop from its first enumeration step through its last certificate gave 1,255.41 worker-CPU seconds for enumeration and key encoding and 1,568.70 for certification, totaling **2,824.11 worker-CPU seconds**. [Enumerator](enum_star.py) · [Midpoint checker](../alpha2/girth5.py) · [Census program](m8_2.py)

**[proved]** Each catalog row lists the orbit ID, successive source layers, unresolved pairs $(A_j,B_j)$ of matchings and sorted class keys. Bit $j$ selects $B_j$ when set and $A_j$ otherwise. The star order fixes the other connected comparisons. To reconstruct a table, discard a matching $M$ on retained set $X$ whenever a local winner on $C\subseteq X$ can replace $M\cap C$ with a strict improvement. Every losing matching admits such a replacement on a component of its symmetric difference with the true winner. This determines all 256 winning masks from each key. [Compressed class list](logs/m8_1_classes.jsonl.gz)

**[computation]** The independent standard-library reader reconstructed all 628,330 tables and recovered their orbit IDs and keys. For a separate sample it drew each base weight uniformly from $1$ through $10^6$, multiplied it by 256 and added the edge’s distinct power of two. It maximized these generic weights over all matchings of every retained set. All 256 winners matched the corresponding catalog entry for every one of 100,000 vectors (seed 530804), spanning 70,281 distinct classes and 2,382 star orbits. The reader detected a corrupted winner on the full retained set. For the nine-edge deletion check, `ClassList(path).lookup(table)` accepts a table in the edge order above and returns its canonical orbit ID and key after comparing every winner. [Independent reader](m8_2_sample.py) · [Membership log and full-table checksum](logs/m8_1_sample.log)

**[computation]** As a regression check on the shared tools, collecting the wheel’s saved checkpoints reproduced its published class archive and orbit table byte for byte. The independent reader also reproduced the wheel’s complete-table audit and 50,000-vector sample log byte for byte. [Wheel verification log](logs/m8_2_sample.log)

Run the following in the `linegraph` directory. The checker writes one atomic checkpoint per orbit and validates completed checkpoints on restart. Distinct filenames let the two graphs share a checkpoint directory. The `--orbits START STOP` option selects a half-open range. Parallel progress lines follow worker completion order. The uncompressed catalog checksum and the per-orbit class and subdivision counts reproduce across runs. The CPU columns record the time of each run. The final negative-control command exits with status 1.

```sh
orbit_dir=$(mktemp -d)
python3 -IB m8_2_pilot.py --graph 'H5:m8#1'
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -IB m8_2.py --graph 'H5:m8#1' run "$orbit_dir" --jobs 4
python3 -IB m8_2.py --graph 'H5:m8#1' collect "$orbit_dir" "$orbit_dir/replay"
python3 -ISB m8_2_sample.py "$orbit_dir/replay/m8_1_classes.jsonl.gz" --audit-catalog --samples 100000 --seed 530804
python3 -IB m8_2.py --graph 'H5:m8#1' negative --classes 500
```

## The eight-edge graph H5:m8#2

**[computation]** This graph is the four-cycle $1,2,4,3,1$ with hub $0$, equivalently $K_5$ with the disjoint edges $14$ and $23$ removed. In catalog order its edges are $01,02,03,04,12,13,24,34$. Each has its own independent retention probability $\pi_e$. For a matching rule $f$, let $\gamma_e$ be the probability that $f$ selects $e$ when $e$ is forced present and the other edges retain their given probabilities. The full odd-set inequality is

$$
\sum_{e\in E(H)}\pi_e(2-\pi_e)\gamma_e^2\le 2 .
$$

**[computation]** The full odd-set inequality holds on $[0,1]^8$ for all **356,406 generic positive maximum-weight rule classes** on the wheel. The 996 star orbits account for **2,851,248 labelled rules**, eight per class. The census exceeds the earlier constructive lower bound of 76,493 classes (t-8400782b76, message 43711). The checker certified 186,833 classes on the original box and 169,573 after subdivision, using 229,025 bisections in total and reaching depth four. [Census and certificate log](logs/m8_2.log) · [Counts, verdicts and CPU time for all 996 orbits](logs/m8_2_orbits.tsv)

**[computation]** Let $G$ be any finite graph and $S$ a vertex set for which $G[S]$ is this wheel. Then the displayed sum over $E(G[S])$ is at most two for **every** rule selecting a matching of the retained edges of $G$, including every maximum-matching rule. On the wheel, the support-function argument extends the generic positive-weight certificates to arbitrary randomized rules at positive retentions. For a fixed rule each $\gamma_e$ is a polynomial in the other retentions, so continuity covers zero coordinates. Lemma L2 then restricts a rule on $L(G)$ to the induced wheel edges with the same $\gamma_e$ there. [Support-function Lemma 1d](../cmax/NOTES.md) · [Line-graph Lemma L2](NOTES.md)

**[proved]** The bound is attained at $\pi\equiv1$ by every deterministic positive-weight rule on this wheel. Each edge has a disjoint edge, so positivity forces the full-set winner to have two edges. Each of those edges contributes one at this corner. At the weakened bound $19/10$, the checker found an exact violation in each of 500 distinct classes and exited with status 1 **[computation]**. [Negative-control log](logs/m8_2_negative.log)

**[computation]** The timing pilot drew ten of the 996 star orbits uniformly without replacement, enumerated them and drew ten distinct classes uniformly from each. On those same 100 classes, the `lg_check.bern_coeffs` and `lg_check.certify` combination took 43.28 ms per class. The `girth5.root_values` and `girth5.certify` combination took 11.36 ms. Both certified all 100 classes, and all 6,561 corresponding root coefficients agreed after conversion between the value and its slack. The orbit sample projected 193,523 classes (with-replacement standard error estimate 25,239), 0.106 core-hours for enumeration and 2.290 or 0.601 core-hours for certification, respectively. [Pilot code](m8_2_pilot.py) · [Measured counts and times](logs/m8_2_pilot.log)

**[computation]** The census passes each full table emitted by `StarEnumerator.rules` to the accepted midpoint checker in `alpha2/girth5.py`. Where the per-orbit table says `batched`, the program sums that checker's unordered split groups with integer arrays. Each scaled coefficient is at most $8\cdot256$, and the first rule of each such orbit also goes through the reference coefficient loop. The checker uses Python integers for all subsequent subdivisions. [Census program](m8_2.py) · [Midpoint checker](../alpha2/girth5.py)

**[computation]** The completed orbit loops used 762.525 worker-CPU seconds for enumeration and key encoding and 1,185.735 for certification, totaling **1,948.260 seconds**. The run resumed from 39 completed orbits using the reference coefficient loop and used batched sums for the other 957. Class counts ranged from 22 to 2,226 per orbit, with median 252. Orbit 347 alone had 2,226 classes, whereas the largest pilot orbit had 288. [Per-orbit measurements](logs/m8_2_orbits.tsv) · [Compressed class list](logs/m8_2_classes.jsonl.gz)

**[proved]** The eight symmetries of the wheel give the full automorphism group of its line graph. The four rim edges have line-graph degree four and induce a cycle. The four spokes have degree five, and each is determined by its pair of rim neighbours. Every automorphism is therefore determined by a symmetry of that cycle, and all eight act on the wheel.

**[proved]** The class list can store local winners exactly. Each row gives the star-orbit ID, its layer masks, the list of unresolved matching pairs $(A_j,B_j)$ and the sorted class keys. Bit $j$ is one when $B_j$ wins on $A_j\cup B_j$ and zero when $A_j$ wins. All other connected alternating comparisons are fixed by the star orders. To recover the winner on a retained set $X$, discard a candidate matching $M$ whenever some local support $C\subseteq X$ permits replacing $M\cap C$ by its distinct local winner with the rest of $M$ still matched. Each replacement strictly increases weight. Conversely, for any losing $M$, a component of its symmetric difference with the true winner permits such a replacement by the alternating-component argument above. This leaves exactly one matching for every $X$. [Independent catalog reader](m8_2_sample.py)

**[computation]** The standard-library reader reconstructed all 356,406 full tables and recovered the original orbit ID and key of each. In a separate membership check it scored all matchings on every retained set for 50,000 independently drawn integer weight vectors (seed 530803, with a binary perturbation to make the weights generic). The sample hit 36,806 distinct classes and all 996 star orbits. Every sampled table matched the catalog on all 256 retained sets. Changing just the full-set winner of the first sample made the membership check fail. [Verification log and full-table checksum](logs/m8_2_sample.log)

For a deletion cross-check, supply the 256 winning masks in catalog edge order to `ClassList(path).lookup(table)` from `m8_2_sample.py`. It canonicalizes the table under the eight symmetries, looks up its key, reconstructs all 256 winners and returns the orbit ID and key on equality.

Run the following commands from the `linegraph` directory. Reusing the checkpoint directory resumes from the completed orbits. The `--orbits START STOP` option selects a half-open range. The census used Python 3.12.3, NumPy 1.26.4 and SciPy 1.11.4. The independent sampler uses the Python standard library.

```sh
wheel_run=$(mktemp -d)
python3 -IB m8_2_pilot.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -IB m8_2.py run "$wheel_run" --jobs 3
python3 -IB m8_2.py collect "$wheel_run" "$wheel_run/replay"
python3 -ISB m8_2_sample.py "$wheel_run/replay/m8_2_classes.jsonl.gz" --audit-catalog --samples 50000
python3 -IB m8_2.py negative --classes 500
```

## The nine-edge graph H5:m9#1 = K₅ − e: a 300-orbit pilot

**[computation]** H5:m9#1 is $K_5$ without the edge $34$; in catalog order its edges are $01,02,03,04,12,13,14,23,24$. The pilot drew 300 of its 5,520 star-order orbits uniformly without replacement using `random.Random(530).sample(range(5520), 300)`. The four later runs cover the other 5,220 orbits. [Pilot runner](pilot_m9.py) · [Replay script](run_pilot_m9.sh) · [Full census](#k5-minus-edge-full-run)

**[computation]** All 913,293 classes in the 300 sampled orbits passed. They represent 10,959,516 labelled rules, twelve per class, so no pilot class is fixed by a non-trivial automorphism. Each class was certified on the whole box $[0,1]^9$ for the full odd-set inequality with $S=V(H)$, $\sum_{e}\pi_e(2-\pi_e)\gamma_e^2\le2$ over all nine edges. Orbits had 152–30,116 classes (median 2,070, mean 3,044). The bisection used 865,699 cuts in total and reached depth 4. No class failed, so the per-orbit table lists no witnesses of failure. [Per-orbit classes, verdicts, cuts, CPU and table digests](logs/m9_1_pilot_orbits.tsv) · [Run log](logs/m9_1_pilot.log)

**[computation]** For every sampled orbit, `enum_star.StarEnumerator('H5:m9#1').rules` lists one witnessed full table per class, with the exact checks described above. The coefficients are those of `girth5.root_values`, computed with NumPy integer sums over the same split pairs. The runner asserts equality with `girth5.root_values` on the first and every 97th class of each orbit, and with `lg_check.bern_coeffs` on the first class. Each orbit file records which certificate checker ran:
- `girth5` (32 orbits, 94,275 classes: the first ones finished): `alpha2/girth5.py`'s exact bisection `certify` on every class, fed the NumPy coefficients. The measure-first probe timed the reference `girth5.root_values` plus `certify` at about 46 ms per class, and `lg_check` at about 190 ms per class (thread message 44246);
- `np_certify` (the other 268 orbits, 819,018 classes): the same bisection, with the same pivot, axis rule and stack order, in NumPy int64 arithmetic. On the first and every 97th class of each orbit, `girth5.certify` also runs and the runner asserts the same cut count and depth. A class with a negative corner coefficient, or one needing depth beyond 20, goes to `girth5.certify`, which reports any violation exactly. No class took that route: there were no failures, and the largest depth recorded is 4.

**[proved]** The int64 arithmetic is exact. Each term $\pi_e(2-\pi_e)\gamma_e^2$ has Bernstein coefficients in $[0,1]$, so the root values lie in $[0,9\cdot512]$ and the root slack has absolute value below $2^{16}$ at both bounds $2$ and $19/10$. The runner asserts this per class. A cut replaces $(a,b,d)$ by $(4a,2(a+b),a+2b+d)$ and $(a+2b+d,2(b+d),4d)$, so it at most quadruples the largest absolute entry. Up to depth 20 all entries stay below $2^{56}$.

**[computation]** Projection to all 5,520 orbits, from the sample mean with the finite-population correction (95 %, normal approximation):

| Quantity | Pilot total | Projected over 5,520 orbits |
| --- | ---: | ---: |
| rule classes | 913,293 | (1.68 ± 0.23)·10⁷ |
| enumeration CPU | 2,209 s | 11.3 ± 1.6 core-h |
| certification CPU, `girth5` checker (13.13 ± 0.84 ms/class on 32 orbits) | 1,238 s (32 orbits) | 61.3 ± 9.2 core-h |
| certification CPU, `np_certify` checker (2.84 ± 0.09 ms/class on 268 orbits) | 2,330 s (268 orbits) | 13.3 ± 1.9 core-h |
| enumeration + `np_certify` on every orbit | not run as such (see below) | **24.6 ± 3.7 core-h** |
| enumeration + `girth5` on every orbit | not run as such | 72.6 ± 10.9 core-h |

The per-checker rows use a ratio estimator: certification CPU per class on the orbits that used that checker, times the projected class total. The pilot itself ran no single checker on all 300 orbits: its CPU was 2,209 s of enumeration on 300 orbits, 1,238 s of `girth5` certification on 32 orbits and 2,330 s of `np_certify` certification on the other 268, 5,777 s in all. The two total rows are therefore projections, not pilot sums.

The totals are estimated from paired per-orbit values. Enumeration CPU and class count have correlation 0.9971 over the 300 orbits, so the enumeration and certification errors are not independent and must not be added in quadrature. The ± of a total row is the 95 % half-width of a paired bootstrap: 20,000 draws with seed 0, each resampling 300 orbits with all their values together, recomputing the checker's CPU per class from the resampled orbits that used it, with the finite-population correction. This gives 24.57 core-h with standard error 1.87 core-h for `np_certify`. The linearized standard error, from $z_i = \text{enum}_i + r\cdot\text{classes}_i$ over all orbits plus the ratio's own error, is 1.74 core-h (± 3.41). The first submission reported ± 2.4. It had combined the errors in quadrature, which made the interval too narrow (review 44600). `pilot_m9.py report` prints the correlation and both estimates. All times are worker CPU seconds (`time.process_time`) on a shared 4-core machine at load average 11–20, so they include contention.

**[computation]** The projection exceeds 43711's figure of 1,755,698 classes about 9.6-fold. That figure is a **constructive lower bound**, not an estimate of the total: it fixed one linear extension per star-order orbit and branched only at thresholds on three- and four-edge retained sets (t-8400782b76, message 43711). The same construction undercounted the complete eight-edge censuses by factors 4.66 (76,493 vs 356,406 on H5:m8#2) and 4.12 (152,348 vs 628,330 on H5:m8#1). [cited: this file, H5:m8#2 section; t-323b6f9a96]

**[computation]** Since the full run projects to more than 20 core-hours even with `np_certify`, it should be split into tasks by orbit range. `pilot_m9.py run DIR --ids ...` runs any explicit orbit list, and the per-orbit files resume after a stop. With `np_certify`, enumeration is now about 46 % of the cost.

**[computation]** The runner resumes. In the logged demo, a 3-orbit run stopped by `--stop-after 1` (exit status 3) and then restarted reproduced the uninterrupted run's orbit files exactly, apart from the CPU fields. At the lowered bound $19/10$, all 302 classes of orbit 2693 fail, each at $\pi\equiv1$ with value $2$, and the run exits with status 1. A restart in the same directory also exits with status 1: `run`'s verdict covers every saved orbit file of the sample, not only the orbits finished by the current process. `run_pilot_m9.sh` checks every step's exit status against the expected one and exits with status 1 on any mismatch. Every rule attains $2$ there, so this control only shows that failures are reported. [Resume demo](logs/m9_1_pilot_resume.log) · [Lowered-bound control](logs/m9_1_pilot_negative.log)

### Deletion check

**[proved]** Deleting edge $e$ of $K_5-e$ leaves a graph isomorphic to H5:m8#1 for six edges and to H5:m8#2 for the three edges $01,02,12$ (`deletion_m9.py maps` prints the relabelling). For a generic positive $a$ on the nine edges, its restriction to the other eight is generic and positive, and for every retained set avoiding $e$ the two rules choose the same matching. So the restriction of every nine-edge class to each deletion is a generic positive maximum-weight rule on the eight-edge graph and must appear in that graph's complete class list.

**[computation]** `deletion_m9.py check` recomputes each class's 512-entry table from its stored integer witness, by integer argmax over all matchings of every retained set. The SHA-256 of an orbit's tables must equal the digest recorded when the orbit was certified. It then restricts each table to the 256 retained sets avoiding each deleted edge, in the target's catalog edge order. It looks each restricted table up in the accepted catalog of its target with `m8_2_sample.ClassList`: canonical form under the target's symmetries, key membership, then reconstruction and comparison of all 256 winners. All table digests matched. All 2,739,879 H5:m8#2 restrictions were found, hitting 219,407 of the wheel catalog's 356,406 classes. All 5,479,758 H5:m8#1 restrictions were found, hitting 347,139 of that catalog's 628,330 classes. There were no misses. The check used 1,272 worker-CPU seconds. Each per-orbit result file records the SHA-256 of the witness file it read and of both catalogs, and a rerun reuses a saved result only when all three match the current inputs. In the logged replay, rerunning the accepted catalogs in the directory just used for the corrupted-catalog control rechecks orbit 2693 and passes. A run with a damaged witness file stops with a digest mismatch. [Deletion log](logs/m9_1_pilot_deletion.log) · [Deletion checker](deletion_m9.py) · [Pilot witnesses, one gzipped line per orbit](logs/m9_1_pilot_witnesses.jsonl.gz)

**[computation]** For a fixed deleted edge, each nine-edge star-order orbit restricts to a single star-order orbit of the target. Different deletions with the same target can reach different target orbits: for the first witness of orbit 2693, deleting edges $01$, $02$ and $12$ reaches the distinct H5:m8#2 orbits 607, 593 and 159. Either way the pilot reaches only part of the eight-edge lists. In the converse direction, every eight-edge class extends to a nine-edge class. Checking that the restrictions of the full run cover both lists is therefore a completeness test for the full run, not for this pilot.

**[computation]** Negative control: `deletion_m9.py corrupt` deletes from a copy of the catalog the single class key hit by the first class of orbit 2693 under its first H5:m8#2 deletion. The check against that copy reports the missing restriction with its witness and deletion, and exits with status 1. [Deletion log](logs/m9_1_pilot_deletion.log)

Run the following from the `linegraph` directory. Each stage prints `rc=` lines to compare with the committed logs. The `pilot` stage replays all 300 orbits (about 1.3 core-hours with `np_certify`) and compares the class counts, verdicts, cuts and table digests with the committed per-orbit table. Rerunning it with the same directory resumes. The `deletion` stage unpacks the committed witnesses, so it doesn't need the pilot.

```sh
pilot_dir=$(mktemp -d)
WORKERS=4 ./run_pilot_m9.sh deletion "$pilot_dir"
./run_pilot_m9.sh resume "$pilot_dir"
./run_pilot_m9.sh negative "$pilot_dir"
OPENBLAS_NUM_THREADS=1 WORKERS=4 ./run_pilot_m9.sh pilot "$pilot_dir"
python3 -B pilot_m9.py run "$pilot_dir/one" --ids 2693 2652 4969   # any explicit orbit list
```

<a id="k5-minus-edge-full-run"></a>

## K₅ − e: the full run

**[computation]** All **15,594,103** generic positive maximum-weight matching rule classes on $K_5-e$ satisfy
$$
\sum_{e\in E(K_5-e)}\pi_e(2-\pi_e)\gamma_e^2\le 2
\qquad(\pi\in[0,1]^9).
$$
The seed-530 pilot covers 300 star-order orbits. The four further runs cover the remaining IDs by residue modulo four. Together they contain every ID from 0 through 5,519 exactly once. Every orbit has as many certificates as classes and zero failures. Their labelled multiplicities sum to 187,129,236. [Merge checker](merge_m9.py) · [Merge and control log](logs/m9_1_merge.log)

**[computation]** The CPU columns give worker-seconds from the accepted orbit tables and deletion logs. Each nine-edge class has six deletions of type H5:m8#1 and three of type H5:m8#2. The last two columns count restrictions with multiplicity.

| Run | Orbits | Classes certified | Enumeration CPU | Certificate CPU | Deletion CPU | H5:m8#1 restrictions | H5:m8#2 restrictions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Pilot](logs/m9_1_pilot_orbits.tsv) | 300 | 913,293 | 2,209.423 | 3,567.759 | 1,272.3 | 5,479,758 | 2,739,879 |
| [Residue 0](logs/m9_1_full_0_orbits.tsv) | 1,309 | 3,717,603 | 8,861.655 | 10,305.529 | 5,478.2 | 22,305,618 | 11,152,809 |
| [Residue 1](logs/m9_1_full_1_orbits.tsv) | 1,307 | 3,617,726 | 8,548.559 | 10,186.942 | 5,204.9 | 21,706,356 | 10,853,178 |
| [Residue 2](logs/m9_1_full_2_orbits.tsv) | 1,300 | 3,644,161 | 8,282.509 | 9,809.155 | 5,258.0 | 21,864,966 | 10,932,483 |
| [Residue 3](logs/m9_1_full_3_orbits.tsv) | 1,304 | 3,701,320 | 9,156.598 | 10,716.714 | 5,451.4 | 22,207,920 | 11,103,960 |
| **Total** | **5,520** | **15,594,103** | **37,058.744** | **44,586.099** | **22,664.8** | **93,564,618** | **46,782,309** |

**[computation]** The 140,346,927 restrictions all matched their target catalog, with zero misses and zero pending checks. The union of the five hit files equals both catalogs key for key, covering **628,330 of 628,330** classes of H5:m8#1 and **356,406 of 356,406** classes of H5:m8#2. The fresh pilot deletion check reconstructed all 913,293 tables, matched every certified orbit digest and produced 347,139 distinct hits in the first catalog and 219,407 in the second. [Pilot hit archive](logs/m9_1_pilot_hits.tsv.gz) · [H5:m8#1 catalog](logs/m8_1_classes.jsonl.gz) · [H5:m8#2 catalog](logs/m8_2_classes.jsonl.gz)

**[computation]** A fresh run of the 300 pilot orbits with their original checkers reproduced all 913,293 classes. Every non-timing TSV field matched, including the cut histograms and table digests. Both the integer-witness archive and the sorted pilot hit archive reproduced byte for byte. [Replay transcript](logs/m9_1_merge.log)

**[computation]** Omitting any one hit file leaves both catalogs complete. Even before adding the pilot, every key occurs in at least two distinct residue parts. Omitting both residues 0 and 2 leaves **1,744 missing H5:m8#1 keys** and still covers every H5:m8#2 key. The first missing class is orbit 453, key 2261. This control exits with status 1. A separate input check rejects an empty residue-0 hit file because its deletion log records 590,761 and 340,672 distinct hits. [Control log and checksum of the full missing-key list](logs/m9_1_merge.log)

**[proved]** Each eight-edge class extends to a nine-edge rule. Take a representative whose eight positive weights have distinct subset sums, as in the integer-witness construction above. Give the new edge a weight greater than their sum. The two families of subset sums, with and without the new edge, are disjoint and internally distinct. On each retained subset of the old edges the original matching still maximizes the extended weights. Passing to a different representative of the nine-edge class merely relabels the deleted edge and its restriction. Looking up all nine deletions therefore reaches both complete catalogs if the census is exhaustive. [Deletion maps and lookup](deletion_m9.py)

**[computation]** Every five-vertex odd-set inequality with $H[S]\ne K_5$ holds for every matching rule on every line graph $L(H)$, including randomized rules. For nine induced edges, $H[S]$ is $K_5-e$. The support-function lemma extends its certified inequality to every rule at positive retentions. For a fixed rule, each $\gamma_e$ is a polynomial in the other retentions, so the inequality also holds on the boundary. Lemma L2 preserves these marginals on restriction to the induced edges. The two eight-edge cases are covered above. When $H[S]$ has at most seven edges, its line graph has at most seven vertices and the seven-vertex theorem applies. [Support-function Lemma 1d](../cmax/NOTES.md) · [Locality Lemma L2](NOTES.md) · [Seven-vertex theorem](../exact7/NOTES.md)

### Reproducing the merge

Run the standard-library merge from the `linegraph` directory. The control command writes the target graph, orbit ID and class key of each missing class to a tab-separated file and exits with status 1.

```sh
python3 -ISB merge_m9.py merge
work=$(mktemp -d)
python3 -ISB merge_m9.py merge --omit-hits 0 2 --list-missing "$work/missing.tsv"
```

**[computation]** The three-orbit replay below reproduced 1,840 certified classes. All of its 1,898 distinct H5:m8#1 hits and 1,003 distinct H5:m8#2 hits occur in the pilot archive. The enumeration uses NumPy and SciPy.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d)
python3 -B pilot_m9.py run "$work/sample" --ids 2201 2643 2221 --workers 2
python3 -B pilot_m9.py export "$work/sample" "$work/sample.tsv" "$work/sample.jsonl.gz"
python3 -B deletion_m9.py check "$work/sample" "$work/sample-del" --workers 2
python3 -ISB merge_m9.py pilot "$work/sample.tsv" "$work/sample" "$work/sample-del"
```

For the full pilot replay, use the checker recorded in each orbit's TSV row. The original run used `girth5` for 32 orbits and `np_certify` for 268. The second enumeration command resumes from the first group's checkpoints. The deletion inputs can be unpacked from either copy of the reproduced witness archive.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d)
ids=$(awk '$2 == "girth5" {print $1}' logs/m9_1_pilot_orbits.tsv)
python3 -B pilot_m9.py run "$work/girth5" --ids $ids --impl girth5 --workers 2
mkdir "$work/pilot"
ln "$work"/girth5/orbit_*.json "$work/pilot/"
python3 -B pilot_m9.py run "$work/pilot" --seed 530 --count 300 --workers 2
python3 -B pilot_m9.py export "$work/pilot" "$work/pilot.tsv" "$work/m9_1_pilot_witnesses.jsonl.gz"
cmp "$work/m9_1_pilot_witnesses.jsonl.gz" logs/m9_1_pilot_witnesses.jsonl.gz
python3 -B pilot_m9.py unpack "$work/m9_1_pilot_witnesses.jsonl.gz" "$work/unpacked"
python3 -B deletion_m9.py check "$work/unpacked" "$work/del" --workers 2
python3 -ISB merge_m9.py pilot "$work/pilot.tsv" "$work/unpacked" "$work/del" \
    --write-hits "$work/m9_1_pilot_hits.tsv.gz"
cmp "$work/m9_1_pilot_hits.tsv.gz" logs/m9_1_pilot_hits.tsv.gz
```
