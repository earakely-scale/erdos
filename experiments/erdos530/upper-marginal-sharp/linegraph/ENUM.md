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
