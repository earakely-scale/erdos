# The rank inequality on the Petersen complement

**[computation]** On the line graph of $K_5$, the rank inequality $x(V)\le 2$ holds throughout $[0,1]^{10}$ for 256 sampled generic maximum-cardinality matching rules with weight tiebreaks and 256 sampled abstract edge-first rules. Every tested rule attains 2 at full retention. Cutting the ten coordinates at $1/2$ gives one fixed grid of 1,024 boxes for both samples. The rank inequality for every maximum-cardinality rule on this graph remains open. [Certificates for individual rules](logs/petersen_sample.log)

| Rule sample | Rules | Certified on the unsplit cube | Leaves per rule | Maximum tree depth | Smallest root slack coefficient |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generic weights | 256 | 0 | 3–13 | 5 | $-1/8$ |
| Abstract edge-first | 256 | 66 | 1–6 | 3 | $-1/8$ |

## What the certificates check

Label the vertices of the Petersen graph $P$ by the ten edges of $K_5$ in lexicographic order from $01$ to $34$. Adjacency in $P$ means disjointness in $K_5$, so $\overline P=L(K_5)$. A generic rule first maximizes matching cardinality on the retained edges $X$, then maximizes the sum of the edge weights $a_e$. An abstract rule orders the 15 two-edge matchings and the ten singleton matchings independently and chooses the first available matching of maximum size. The checker enumerates the maximum matchings independently from their $K_5$ endpoints. It verifies the chosen matching and its tiebreak on all 1,024 retained sets for each sampled rule. [Checker](petersen.py) · [Line-graph reduction, §1](../linegraph/NOTES.md)

Write $\gamma_e$ for the probability of selecting $e$ with $e$ forced present and $\rho_e=\pi_e(2-\pi_e)$. For $S(\pi)=\sum_e\rho_e\gamma_e^2$, the checker imports the two-copy Bernstein coefficients and midpoint subdivision used in the eight- and nine-vertex experiments. The 59,049 root coefficients of $2-S$ have common denominator 1,024. After $d$ cuts the coefficients have common denominator $1{,}024\cdot4^d$. Integer comparisons therefore certify the signs exactly. De Casteljau subdivision preserves nonnegativity, so the per-rule leaves certify all their subboxes on the common grid. For each rule, the smallest slack over its whole cube is zero, attained at $\pi=\mathbf1$. This corner is one of the final Bernstein coefficients. Certifying all generic rules would extend the result to every randomized maximum-matching rule by Lemma L1 of the line-graph reduction. [Coefficient identity and subdivision](girth5.md) · [Nine-vertex extension](girth5_n9.md) · [Lemma L1](../linegraph/NOTES.md)

The two families needed 1,733 and 606 leaves in total. The log records the smallest root slack, the attained slack, the depth and the actual tree separately for every rule. A digit names the split coordinate and is followed by the lower and upper subtrees. A dot ends a branch. The 190 abstract rules requiring a cut and all 256 weighted rules had smallest root coefficient $-1/8$. [Tree and rule-table log](logs/petersen_sample.log)

The eight-vertex control reproduces the published split counts and maximum depths for graphs 85, 97 and 407, with all 600 rules also passing on the published 128 boxes. Lowering the ten-vertex bound to $199/100$ gives $S=2$ at full retention. At $\pi_e=999/1000$ for all ten edges, a direct sum over the 1,024 retained sets gives $S>1.999999$. The log includes the weights and exact rational value. [Eight-vertex replay](logs/petersen_regression.log) · [Negative control](logs/petersen_negative.log)

## Why every generic weighted rule needs a cut

**[computation]** For every generic rule, between three and twelve of the Petersen graph's twelve induced five-cycles have a root coefficient of $17/8$ for $S$. On that face the degree index is 1 on the cycle and 0 elsewhere. This gives an obstruction to an unsplit Bernstein certificate for the entire generic family. [Five-cycle check](logs/petersen_faces.log)

On a five-cycle, record the five singleton comparisons between nonadjacent vertices. Two incident cycle edges have a common weight summand, so their order follows the comparison of their other endpoints. Enumerating vertex and edge orders subject to these comparisons gives 30 singleton patterns. For ten of them the all-single coordinate pattern has coefficient $68/32$. For ten it has $60/32$. For the remaining ten the possible values are $56/32$ and $60/32$. The $68/32$ case occurs exactly when the edge weights have two local maxima around the corresponding Hamilton cycle in $K_5$. The numerator sums the pivot intersection over all 32 complementary splits. Retaining no vertices outside the cycle gives the same coefficient in ten dimensions. [Split identity](girth5.md) · [Pattern enumeration](petersen_enum.py)

Each of the five singleton comparisons on a cycle compares incident $K_5$ edges and can be read from their common star. Across all 4,524 realizable orders on the five stars up to symmetry, the numbers of orders with 3 through 12 obstructing cycles are respectively 540, 506, 796, 554, 620, 570, 568, 248, 112 and 10. A cut outside such a cycle preserves its coefficient on the child containing the zero face. A fixed grid for a given rule must therefore cut a set of coordinates meeting every obstructing cycle. The minimum size of such a set is one for 700 star orders, two for 3,584 and three for 240. This is a necessary condition on the grid. [Face counts](logs/petersen_faces.log)

There is a short independent check on the range 3–12. For $e=uv$, let $d_u(e)$ and $d_v(e)$ count the lighter edges incident to its two endpoints. A Hamilton cycle has a local maximum at $e$ precisely when its two neighbouring edges are lighter. Of the $d_u(e)d_v(e)$ choices, discard the pairs whose other endpoints coincide. For distinct other endpoints $x,y$, the fifth vertex $z$ completes the unique cycle $x,u,v,y,z,x$. Across all $e$, the discarded pairs count each triangle once, at its heaviest edge. Each of the 12 Hamilton cycles has one or two local maxima, so the number with two is

$$\sum_{e=uv} d_u(e)d_v(e)-10-12.$$

Build an edge order from lightest to heaviest. Adding $uv$ contributes the product of the current degrees at $u$ and $v$. Taking the minimum and maximum over the last edge of each of the 1,024 edge sets gives final sums 25 and 34. Subtracting 22 gives the same sharp endpoints. [Degree-product recurrence](logs/petersen_faces.log)

## Counting the generic rules

Two retained incident $K_5$ edges reveal their singleton comparison. Thus every generic rule determines the four-edge order on each of the five stars. The automorphisms of $L(K_5)$ permute the five stars, which are exactly its four-vertex cliques. Each $K_5$ edge is the intersection of two stars, giving $\operatorname{Aut}(P)=S_5$. Fix one star and label its four neighbours by decreasing edge weight. The $10!/4!=151{,}200$ total orders in this frame induce 22,620 distinct tuples of star orders. Renormalizing at each of the five possible roots gives five distinct tuples for every orbit, hence 4,524 classes and 542,880 labelled tuples. An independent inclusion-exclusion count on the possible sources of each acyclic singleton orientation gives the same labelled total. [Enumeration and checks](petersen_enum.py) · [Independent order count](logs/petersen_faces.log)

Within a star order it suffices to decide the winner on each union of two distinct two-edge matchings. If two rules choose different maximum matchings $A,B$ on any retained set, each still chooses its respective winner on $A\cup B$. For singleton winners the comparison was already recorded. There are 105 unions to check for two-edge matchings. On each union discard a matching whose two edges are dominated componentwise, in a suitable pairing, by another matching under the transitive singleton comparisons. The calculation checks that one or two candidates remain on every union. In the two-candidate case the sign of their weight difference determines the winner there. Distinct feasible sign lists now differ on an actual retained set.

The depth-first search assigns these signs by strict margin constraints $r\cdot a\ge1$. Every row sums to zero, so a constant shift and positive scaling put any strictly feasible weights in this form with positive entries. HiGHS runs with presolve disabled for both the primal and dual. Every feasible child carries an integer witness checked against its rows. Multiplying by $2^{10}$ and adding distinct powers of two makes singleton and matching weights generic while preserving every strict sign. For each LP rejection the search checks a nonzero nonnegative combination of rows summing to zero in exact arithmetic. That certificate can be reused when all its signed rows recur in the same star order. An exact simplex fallback is available. [DFS](petersen_enum.py) · [Earlier exact LP enumeration](../antihole/NOTES.md)

An independent small-case check takes every linear extension of the singleton comparisons and orders all 15 matching weights using their expressions in the positive successive weight gaps. It deduplicates the resulting complete 1,024-entry tables. In star orders 4263, 1284 and 711, respectively, 80, 228 and 232 complete matching orders yield exactly 4, 18 and 45 distinct rules, agreeing with the union-based search. All 67 of these classes have whole-cube midpoint certificates, covering each of the three control orders completely. [Full-table check](petersen_crosscheck.py) · [Log](logs/petersen_crosscheck.log)

**Complete class count [computation].** Enumerating all 4,524 star orders gives **3,650,968 generic rule classes** up to symmetry, or **438,116,160 labelled rule tables**. Each generic rule has trivial stabilizer because its singleton star order does. The enumeration took 4,694.1 worker-CPU seconds, or 1.286 ms per class. The first run completed orders 0–4359 before its 43-minute timeout. The continuation completed orders 4360–4523. The combined log verifies that each order occurs exactly once and that every pilot count agrees. [Complete per-order census and checksum](logs/petersen_census.log)

### Measured cost

**[computation]** Group the 4,524 star orders by the number of unresolved comparisons, from 2 to 34. In each group sample five orders uniformly without replacement, or take the whole group if smaller. The DFS enumerated **317,081 classes** in the 152 selected orders in 377.711 CPU-seconds, or 1.191 ms per class. It checked 316,929 new integer LP witnesses and 10,779 Farkas certificates, with 883,636 prunes reusing verified certificates. A uniformly selected class from each of the 152 enumerations also passed the whole-cube midpoint check. Those checks took 21.799 CPU-seconds, or 143.4 ms per tested class. [Stratified measurement](logs/petersen_enum.log)

Weighting each group's mean by its population gives a pilot estimate of 3,438,719 classes with estimated sampling standard error 129,197. The corresponding projected cost is 3,366 CPU-seconds for enumeration and 518,521 CPU-seconds, about **6.0 core-days**, for whole-cube certification with this checker. For the latter estimate each selected order contributes its enumerated class count times the measured cost of its uniformly drawn class. Using the completed census gives an updated projection of **545,801 CPU-seconds, or 6.32 core-days**. In each group this multiplies its actual class count by the class-count-weighted mean certificate time from the pilot. Machine load and variation among classes affect these estimates. [Pilot measurements](logs/petersen_enum.log) · [Census-weighted projection](logs/petersen_census.log)

## An integer square certificate

**[proved]** Let $B_0(t)=(1-t)^2$, $B_1(t)=2t(1-t)$ and $B_2(t)=t^2$. Write the slack $b-S$ in the tensor product of these bases. Suppose a coefficient is $-d<0$ at an index with digit 1 on axis $i$. If the two coefficients with that digit changed to 0 and 2 are each at least $d$, subtract

$$
d(1-2\pi_i)^2 \prod_{j\ne i} B_{\alpha_j}(\pi_j).
$$

This polynomial is nonnegative on the cube. Its three coefficients on the chosen line are $d,-d,d$, because $B_0-B_1+B_2=(1-2t)^2$. Subtraction sets the middle coefficient to zero and leaves both endpoints nonnegative. Each successful step removes one negative coefficient. If all are removed, the original slack is a sum of the displayed nonnegative polynomials and a residual with nonnegative Bernstein coefficients.

The checker constructs the root tensor from the two-copy identity. For a retained set $X$, let $P_X=\{v:v\in f(X\cup\{v\})\}$ and $I(X)=\sum_{v\in X}3^v$. Group unordered pairs $X\le Y$ of bitmasks by $I(X)+I(Y)$. Within each group take the integer sum of $\lvert P_X\cap P_Y\cap(X\cup Y)\rvert$ and multiply by 1,024 divided by the group size. This gives 1,024 times the corresponding coefficient of $S$. For a group with a digit 1, each unordered pair has two orientations contributing equally. A group with no digit 1 is a single diagonal pair. Every group size is therefore a power of two dividing 1,024. [Two-copy coefficient formula](../cmax/NOTES.md) · [Accepted root tensor](girth5.py)

The largest possible scaled coefficient is $10\cdot1{,}024$, which also bounds each partial sum. The vectorized sums and products use signed 32-bit integers. For $b=p/q$, the subtraction pass works at common denominator $1{,}024q$. It uses signed 64-bit integers when the initial slack fits its checked bound and switches to Python integers for larger rational inputs. It scans the negative coefficients in increasing ternary-index order and tries the ten axes in edge order. If a coefficient cannot be removed, the accepted midpoint and adaptive subdivision routines receive the original tensor. An unresolved box at their depth cap stops the check. A negative corner at full retention is checked directly from the rule. [Checker and replay driver](petersen_fast.py) · [Subdivision fallback](petersen.py)

### Validation and census projection

**[computation]** The checkers agreed on all 3,449 tables and all 203,660,001 root coefficients. The first 2,937 tables exhaust ten star orders. For each of $k=2,5,8,11,14,17,19,21,24,27$ unresolved comparisons, the validation took the order with the fewest classes, breaking ties by order ID. The DFS uses the accepted strict comparison rows and exact feasibility checks. Each witness induces the required star order and each table passes the integer maximum-matching tiebreak check on all 1,024 retained sets. Within each order the full tables are distinct and their count agrees with the accepted census. The two seeded rule samples also reproduce both SHA-256 digests from the original experiment. [Agreement log](logs/petersen_fast_agreement.log) · [Sign search and exact checks](petersen_enum.py) · [Accepted sample digests](logs/petersen_sample.log)

| Timed tables | Count | Accepted checker (CPU-ms/table) | New checker (CPU-ms/table) | Speedup |
| --- | ---: | ---: | ---: | ---: |
| Ten complete star orders | 2,937 | 131.252 | 3.516 | 37.33× |
| Sampled generic weights | 256 | 151.339 | 3.576 | 42.33× |
| Sampled abstract edge-first rules | 256 | 122.051 | 3.474 | 35.14× |
| All validation tables | 3,449 | 132.060 | 3.517 | **37.55×** |

Both timers started with the same rule table and included root construction and the whole-cube check. The comparison of the two tensors took place after timing. On this AMD EPYC 7R13, 66 tables passed at the root and 3,383 used square subtraction. The tighter bound $199/100$ failed with $S=2$ at full retention, and the directly evaluated interior value at $\pi_e=999/1000$ also reproduced the original rational witness. [Timings](logs/petersen_fast_agreement.log) · [Negative control](logs/petersen_fast_negative.log)

**Full-census estimate [computation].** Let $N_k$ be the actual number of classes with $k$ unresolved comparisons. From each of the 32 groups, draw $\min(8,N_k)$ class ranks uniformly without replacement using seed 530, then locate each rank by star order and DFS leaf. All 252 sampled tables agreed with the accepted checker on every coefficient and verdict. Multiplying each group's mean certification time by $N_k$ and summing gives **12,792 CPU-seconds (3.55 core-hours)** for certifying all 3,650,968 classes. Constructing and independently checking their rule tables is projected at 3,148 CPU-seconds. Adding the 4,694 worker-CPU seconds from the accepted complete enumeration gives **5.73 core-hours** overall. This estimate excludes startup, digesting the tables and writing the logs. The full rank check still requires replaying the census. [Per-group measurements and projection](logs/petersen_fast_projection.log) · [Enumeration timings](logs/petersen_census.log)

One production part covers star-order IDs $[0,4524)$. For runs of about 43 CPU-minutes each, use consecutive endpoints 0, 213, 494, 897, 1310, 1853, 2584, 3335 and 4524. These boundaries use each order's class count, its group's two estimated costs per class and its recorded enumeration time. [Per-order census](logs/petersen_census.log) · [Group costs](logs/petersen_fast_projection.log)

### Full census [computation]

**[computation]** `petersen_fast.py orders` certified all **3,650,968 generic rule classes** in the 4,524 star orders of the accepted census. For each class it checked $2-S\ge0$ on the whole cube $[0,1]^{10}$. Every class passed by square subtraction: none passed at the root unaided, and none needed midpoint or adaptive subdivision. No violation or failed assertion occurred. The run took 33,480.8 process-CPU seconds (23,453.5 s certifying, 4,746.4 s DFS, 5,280.8 s for rule tables) on 4 shared cores at host load ~10–17, i.e. 9.17 ms per class. The projection above assumed 5.65 ms. [Full log](logs/petersen_full.log) · [Per-order census](logs/petersen_census.log)

**Claim.** Every relabelling by $\operatorname{Aut}(L(K_5))=S_5$ permutes the ten coordinates of the cube and preserves $S$. So all **438,116,160 labelled generic rules** satisfy $x(V)\le2$ on $[0,1]^{10}$: these are the maximum-cardinality matching rules with a generic weight tiebreak. Lemma L1 of the line-graph reduction (the odd set $V(K_5)$, $b=2$) extends this to **every maximum-cardinality matching rule on $L(K_5)$, randomized included**, at every $\pi\in(0,1]^{10}$. For a fixed rule $S$ is a polynomial in $\pi$, so the bound holds on all of $[0,1]^{10}$. This settles, for maximum-cardinality rules, the question left open in the first paragraph of this note. [Lemma L1](../linegraph/NOTES.md)

**Still open.** Rules that are not maximum-cardinality, e.g. positive maximum-weight rules on $K_5$, are not covered. Lemma L2 transfers an odd-set inequality from $L(H[S])$ to a larger $L(H)$ only when it holds for every rule on $L(H[S])$, since restriction does not preserve maximality. So this census does not give the $|S|=5$ inequality for maximum rules when $H[S]=K_5$ sits inside a larger $H$. That needs the census of every rule, or every positive maximum-weight rule, on $L(K_5)$. [Lemma L2](../linegraph/NOTES.md)

**Run.** The eight ranges below ran as four parallel workers, each doing two ranges in sequence: (0–213, 213–494), (494–897, 897–1310), (1310–1853, 1853–2584), (2584–3335, 3335–4524). Each turn stopped them under `timeout` (`## rc=124`). The next turn resumed each range at its first missing order under a new `## run first stop`. The log lists the ranges in order. Within each range it gives the first run and then its resumes. It holds 32 `## run` blocks: the 8 first runs and 24 resumes, with 8 `## rc=0` and 24 `## rc=124`.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for r in "0 213" "213 494" "494 897" "897 1310" "1310 1853" "1853 2584" "2584 3335" "3335 4524"; do
  echo "## run $r"; python3 -IBu petersen_fast.py orders $r; echo "## rc=$?"
done >> logs/petersen_full.log
```

**Log check.** Run this from this directory. It asserts the following. There is exactly one `order=i` line for each $i\in[0,4524)$. Each line's `k` and `classes` equal that order's row of the census, and its four method counts sum to its classes. The classes total 3,650,968. Every `## rc=` is 0 or is followed by the resume of the same range. Every other line is a `## run` marker, a `CERTIFIED orders=…` trailer or a comment, so a `VIOLATION` line or a traceback fails the check.

```sh
python3 -I - <<'EOF'
import re
census = {int(l.split()[0]): tuple(map(int, l.split()[1:3]))
          for l in open('logs/petersen_census.log') if l[:1].isdigit()}
ORDER = re.compile(r'order=(\d+) k=(\d+) classes=(\d+) root=(\d+) squares=(\d+) midpoints=(\d+) adaptive=(\d+) ')
seen, total, run, pending = set(), [0] * 5, None, None
for line in open('logs/petersen_full.log').read().splitlines():
    if line.startswith('## run '):
        a, b = map(int, line.split()[2:])
        assert run is None and pending in (None, (a, b)), line  # a nonzero rc is followed by its resume
        run, nxt, pending = (a, b), a, None
    elif line.startswith('## rc='):
        assert run is not None and (line == '## rc=0') == (nxt == run[1]), line
        pending, run = (None if line == '## rc=0' else (nxt, run[1])), None
    elif line.startswith('order='):
        m = ORDER.match(line)
        i, k, c, *methods = map(int, m.groups())
        assert run is not None and i == nxt and i not in seen and (k, c) == census[i], line
        assert sum(methods) == c, line
        seen.add(i); nxt = i + 1
        total = [t + x for t, x in zip(total, [c] + methods)]
    else:  # anything else, e.g. a VIOLATION line or a traceback, fails here
        assert line.startswith(('CERTIFIED orders=', '# ')) or not line.strip(), line
assert run is None and pending is None and seen == set(range(4524)) and total[0] == 3650968
print('OK classes=%d root=%d squares=%d midpoints=%d adaptive=%d' % tuple(total))
EOF
```

Expected output: `OK classes=3650968 root=0 squares=3650968 midpoints=0 adaptive=0`.

**Replay.** `python3 -IBu petersen_fast.py orders i i+1` recomputes one order. Apart from the CPU fields, its `order=` line must equal the log's: `k`, `classes`, the four method counts and the SHA-256 of the order's rule tables. Order 0 is the largest, with 13,993 classes, and takes about 2 CPU-minutes.

## Replay

From this directory, the certificate and face commands use the Python standard library. The recorded runs used Python 3.12.3, with NumPy 1.26.4 and SciPy 1.11.4 for the LP proposals.

```sh
python3 -IBu petersen.py sample
python3 -IBu petersen.py regression
python3 -IBu petersen.py sample --rules 1 --bound 199/100  # expected exit 1
python3 -IBu petersen_enum.py --faces
python3 -ISBu petersen_crosscheck.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -IBu petersen_enum.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -IBu petersen_enum.py --census --jobs 2
python3 -ISBu petersen_enum.py --total logs/petersen_census.log
```

To compare the two checkers, reproduce the cost projection, and replay the negative control on the same rule, run these commands from this directory. The last check expects the counterexample exit status of 1.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -IBu petersen_fast.py validate
python3 -IBu petersen_fast.py project
python3 -IBu petersen_fast.py negative
test "$?" -eq 1
```

`python3 -IBu petersen_fast.py orders 4263 4264` is a short replay of the four classes of star order 4263. The two arguments give a half-open interval of the accepted census IDs. Each completed order emits its class count, certificate methods, CPU times and SHA-256 of the concatenated tables in DFS order. A stopped run can resume at the first order missing from its log.

The experiment addresses one matching-polytope inequality in the swarm's approach to Erdős #530. The problem-level estimates have separate proofs. [Phal–Gemini upper bound](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October 2026 sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
