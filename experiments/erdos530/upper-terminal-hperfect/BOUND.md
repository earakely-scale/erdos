# Linear deletion cost for the last refinement of Erdős #530

**[Paper proof]** For infinitely many interval lengths $M$, write $m=\sqrt M$ and $L=\lceil m^{1/8}\rceil$. There is an explicit $C\subseteq[1,M]$ with $|C|<2m$ and a Sidon target $I\subset C$ of size $(1/80+o(1))m$ whose lexicographic five-rule refinement has at least
\[
 t=m/160+O(1)
\]
isolated five-wheels. The same $C,I,L$ work for the ordinary and final threshold tables. All ten edges of each wheel are **heavy pairs** inserted by rule 4 on a No answer. The number of vertices needed to make the output h-perfect is $t+O(m^{5/8})$. In particular, even a deletion budget of $m/200$ eventually fails on these inputs.

**[Paper proof]** The preceding covering reduction leaves only $O(m^{7/8})$ distinct sum or positive-difference labels with at least $8L^2$ distinct-site pairs inside any interval of width $O(m)$. The construction requires linearly many such differences in one interval and therefore cannot occur there, even as a subset. The general deletion question for the full sequence of reductions stays **[open]**. The obstruction answers the linear-density-host question for the last refinement on arbitrary size-bounded inputs, the setting in which the earlier record-pair construction gave $\Theta(m^{19/24}(\log m)^{-1/3})$ wheels. [DENSITY2](../upper-marginal-sharp/terminal/DENSITY2.md) · [Covering reductions, §1](../upper-slope/NOTES.md)

## 1. Making a wheel from differences

**[Paper proof]** An additive four-set consists of four distinct integers with an equality of two pair sums. Use the rule order of the canonical refinement and the least eligible query within each rule. Rule 4 adds a graph edge when its pair belongs to at least $T_4$ active four-sets and the pair is not contained in $I$. Here $T_4=L^2$ or $16L^2$. In both tables rule 1 queries vertices of degree at least $L$. Rules 2 and 3 require a stored triple, and storing a triple requires a rule-5 Yes. [Rule table, §1](../upper-canonical-deletion/NOTES.md) · [Both tables and lexicographic implementation](../upper-marginal-sharp/terminal/reach_fastrefine.py)

Take a sufficiently large odd prime $p$. Put $m=8p$, $M=64p^2$ and $T=16L^2$. For $0\le i<p$ use the sites
\[
 x_i=1+(20p+1)i+10(i^2\bmod p).
\]
They increase strictly and form a Sidon set, including doubles. Indeed, in an equality $x_i+x_j=x_k+x_l$ the remainder contribution has absolute value at most $20(p-1)<20p+1$. Thus $i+j=k+l$, and $i^2+j^2\equiv k^2+l^2\pmod p$. Since $p$ is odd, $ij\equiv kl\pmod p$. The unordered pairs of roots of the same quadratic over the field coincide, and all indices are representatives in $[0,p)$. This is the Erdős–Turán ruler argument with a coefficient chosen to control residues modulo 10. [Quadratic positions](../upper-marginal-sharp/terminal/DENSITY2.md)

Use six core sites per block. For each $j\ge0$ with $20j+9<p$, take the indices $20j+a$ for
\[
 a\in\{0,1,3,5,7,9\}.
\]
The first slot is the hub. The remaining slots are the rim in cyclic order. There are $t=\lfloor(p+10)/20\rfloor$ blocks. Take the sites with $a=1,5$ in each block as $I$. This is a Sidon set of $2t$ sites by the ruler argument.

The four helper residues are $R=\{0,1,3,8\}$ modulo 10. Their differences are **all residues except 4 and 6**. Since $x_i\equiv1+i\pmod{10}$, every hub-to-rim difference occurs in $R-R$. On the rim the five consecutive pairs have difference $\pm2$ and the other five have difference $\pm4$. In particular the two target sites are nonadjacent.

## 2. A common set of witnesses

**[Paper proof]** Put
\[
 s=\left\lfloor\sqrt{20p/T}\right\rfloor,\quad b=Ts,\qquad
 A=[0,b-1]\ \cup\ \{ks:b\le ks\le20p\}.
\]
Brackets denote integer intervals. For large $p$, $s\ge1$ and $b\le p$, since $T=\Theta(p^{1/4})$. With $K=42p^2$, the helper sites and the input are
\[
 H=\{K+10z+r:z\in A,\ r\in R\},\qquad C=H\cup\{\text{core sites}\}.
\]
The helper cardinality is $O(Ts+p/s)=O(\sqrt{pT})=O(m^{5/8})$. Hence $|C|=6t+O(m^{5/8})<2m$ eventually. Every core site is at most $20p^2$ and all helpers lie in $[K,K+200p+8]\subset[1,M]$.

Within one block the largest difference is at most $9(20p+1)+10(p-1)=190p-1$. Between different blocks the least difference is at least $11(20p+1)-10(p-1)=210p+21$, greater than the entire helper span. For any within-block difference $d>0$ with $d\bmod10\in R-R$, choose $r,r'\in R$ with $d\equiv r'-r\pmod{10}$. Then $q=(d-r'+r)/10$ satisfies $0\le q\le19p$. For the lower bound use $d>0$ and $r'-r\le8$, so the multiple of 10 in the numerator is greater than $-10$. The interval $[0,b-1]$ contains exactly $T$ values $z\equiv-q\pmod s$. Each has $z+q\le20p$. The multiple $z+q$ lies in $A$ by the definition of the two parts of $A$. These give $T$ distinct helper pairs
\[
 (K+10z+r,\ K+10(z+q)+r')
\]
of difference $d$. For a forbidden residue there are zero pairs.

**All mixed four-sets.** Twice the core maximum is below $K$, and the largest sum of a core site and a helper is below $2K$. The ranges of core-core, core-helper and helper-helper sums are disjoint. Thus any mixed four-set compares two mixed sums. Equivalently it consists of a core pair and a helper pair of the same positive difference. No four-set is wholly in the core, by Sidonicity. The initial loads follow directly.

- A wheel edge has initial load at least $T$. Every other core pair has load zero.
- Given a core site and one helper, the complementary core site must be one of the other five in its block. Each such choice gives at most two complementary helpers (one on either side). The mixed pair has load at most 10.

## 3. The actual transcript and the deletion cost

**[Paper proof]** Initially rules 1–3 are ineligible. Throughout the core queries the only graph edges are wheel edges, of maximum degree at most $5<L$. All mixed-pair loads are at most $10<L^2$ and loads never increase. If an unqueried wheel edge remains, every four-set witnessing it is still active. Its only core pair is that very edge, both helper sites are untouched, and no mixed edge or stored triple exists. The edge is eligible for rule 4, and every core-core pair precedes every helper-helper pair in lexicographic order. The eligible core query gets a No because $I$ contains no wheel edge. This proves the induction until all $10t$ edges have been added, in both tables.

At that point every original four-set meeting the core contains a wheel edge. Core vertices have zero active load, degree at most 5, and no stored triple. The remaining queries act entirely on helpers. They all receive No, since $I$ lies in the core. No edge ever joins a helper to a wheel or two different wheels. The final record is empty. This uses an allowed fixed tie order for all $p$ and gives actual final-refinement outputs. [Origin of heavy pairs, (T5)](../upper-marginal-sharp/terminal/NOTES.md)

For a five-wheel put $x=1/5$ at the hub and $x=2/5$ on the rim. Clique sums are at most 1, and the rim sums to 2. These cover the odd-hole inequalities because a cycle of length greater than three through the hub has a chord. Any stable set has weight at most 2 with hub weight 2 and rim weights 1, but the point has weight $12/5$. Hence this induced wheel is non-h-perfect. At least one vertex in each wheel must be deleted, since h-perfection is hereditary for induced subgraphs. An edge-deletion repair likewise has to remove an internal edge of each wheel. Conversely deleting all remaining helpers and the $t$ hubs leaves a disjoint union of five-cycles, which are h-perfect. Consequently, writing $d_h$ for the minimum vertex deletion cost,
\[
 t\le d_h(G)\le t+|H|,\qquad d_h(G)/m\longrightarrow 1/160 .
\]
This disproves the proposed $o(m)$ deletion bound on unrestricted final inputs. The accepted absorption theorem has a weaker sufficient hypothesis on graphs from the full chain. At retention $q$, its bound with a uniform budget $\varepsilon m$ is $1/\sqrt{2-q}+\varepsilon\sqrt q$ under the target-density hypothesis of Theorem 1. A fixed $\varepsilon$, or even $\varepsilon(q)\sqrt q\to0$, suffices along $q\downarrow0$. A positive constant deletion density is compatible with that route to $1/\sqrt2$. [Conditional deletion theorem, §2](../upper-marginal-sharp/terminal/CONDITIONAL.md)

The obstruction concerns deletion. The sharp random-sample theorem gives the stronger 0.63818 upper bound for #530 without deleting vertices to reach h-perfect graphs. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../upper-flat-components/NOTES.md#7-context-and-scope).

For every sufficiently large ambient $M$, Bertrand's postulate gives a prime $p$ with $\lfloor m/16\rfloor<p\le2\lfloor m/16\rfloor$. Use $L$ and $T$ from the actual ambient $m=\sqrt M$. Now $8p\le m<16p$, so the same estimates apply, all sites still lie in $[1,M]$, and $t\ge m/320-1$. The ratio $1/160$ above is along the specified prime subsequence. [Mathlib's Bertrand theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html#Nat.exists_prime_lt_and_le_two_mul)

## 4. A restriction from the preceding reduction

**[Paper proof]** In the preceding ordinary five-rule reduction let $l=\lceil m^{1/4}\rceil$, with output $F_1\cup U_1$. Here $F_1$ is contained in a Sidon target, the graph degree on $U_1$ is below $l$, and each live vertex is incident to fewer than $l^3$ active four-sets and fewer than $l^2$ stored triples. These are the terminal conditions of rules 1, 5 and 3 respectively. [Preceding reduction](../upper-slope/NOTES.md)

Let $H'\subseteq F_1\cup U_1$ lie in any interval of width $W=O(m)$. Write $h=|H'|$, $f=|H'\cap F_1|$, and $u=h-f$. Then $\binom f2\le W$ because all positive record differences are distinct.

First, $h=O(m^{5/8})$. Let $B=\binom u2$ and let $Q$ count additive four-sets among the $u$ live sites of $H'$. Counting distinct-site pairs by their sum, Cauchy–Schwarz gives
\[
 B^2/(2W+1)\le B+2Q .
\]
Two distinct pairs of equal sum are automatically disjoint. The active four-sets number at most $ul^3/4$. At most $ul^2/3$ stored triples lie among these sites, and each completes in at most three ways. A four-set that has neither a stored triple nor a graph edge is active. There are at most $ul/2$ graph edges here and each belongs to at most $3u$ such four-sets (choose a third site and one of three completions). Thus
\[
 Q_{\rm ef}\le ul^3/4+ul^2,\qquad
 Q\le ul^3/4+ul^2+3u^2l/2 ,
 \tag{1}
\]
where $Q_{\rm ef}$ counts edge-free four-sets. For $u\ge2$, $B\ge u^2/4$, so $u^4=O((W+1)(ul^3+u^2l))$. Splitting according to the larger term gives $u=O((W+1)^{1/3}l+\sqrt{(W+1)l})=O(m^{5/8})$. Adding $f=O(\sqrt m)$ gives the assertion.

Second, count positive gaps **and** sums of distinct-site unordered pairs. Write $J=8L^2$ and let $D$ count the tagged labels (gap or sum) represented by at least $J$ pairs in $H'$. We have $J\ge8l$ because $L^2$ is an integer at least $m^{1/4}$. Discard all pairs that meet $F_1$ or are graph edges. At most $fh+ul/2$ pairs are discarded. Each contributes once to a gap and once to a sum. Hence at most $8(fh+ul/2)/J$ rich labels lose at least $J/4$ pairs.

At every other rich label there are $k\ge3J/4\ge6l$ remaining live nonedges. In either type of class, a vertex belongs to at most two pairs. A fixed pair $P$ meets at most two others (none for a sum). Its endpoints have at most $2(l-1)$ neighbors in total. Consequently at least $k-1-2-4(l-1)\ge k/3$ partners are disjoint from $P$ and have no cross edge. Each unordered choice of two partners gives an edge-free four-set. A four-set $w<x<y<z$ with $w+z=x+y$ is counted in at most three ways, for the gaps $x-w$ and $y-w$ and the sum $w+z$. Each rich label under consideration supplies at least $k^2/6\ge3J^2/32$ incidences. It follows that
\[
 D\le \frac{8(fh+ul/2)}J+\frac{32Q_{\rm ef}}{J^2}
   =O(m^{7/8}). \tag{2}
\]
The dominant terms $fh/J$ and $ul^3/J^2$ are both $O(m^{7/8})$.

For a core pair $a<b$, an additive four-set completed by two points of $H'$ uses either a helper pair of gap $b-a$ or one of sum $a+b$. With at least $16L^2=2J$ such completions, one label is rich. Distinct unordered pairs in a Sidon core have distinct positive differences and distinct sums, so charging each eligible core pair to one such tagged label is injective. Thus one interval of width $O(m)$ in a genuine preceding output supports at most $O(m^{7/8})$ such pairs. In §2 the same interval supports all $10t=\Theta(m)$ edges. Equation (2) applies to every preceding tie order. The full-chain question includes helpers at other locations, record edges and cores with repeated labels. Spreading the wheels over $[1,m^2]$ gives $\Omega(m^{19/24})$ heavy-pair wheels after two refinements in a row, the first one ordinary and idle [paper proof; $\ge m^{19/24}/200$ with the final second table]. [CHAIN2](CHAIN2.md)

There is also a direct finite exclusion for the particular cloud. It contains an arithmetic progression of length $b$ and step 10. If the preceding output contained the progression, at most $f_* =\lfloor(1+\sqrt{1+8(b-1)})/2\rfloor$ sites could be recorded. Select $v=b-f_*$ live sites. Normalize the progression to $[0,b-1]$ and put $P=\binom v2$. The same sum count and (1) would imply
\[
 2\bigl(P^2-(2b-1)P\bigr)
 \le (2b-1)\bigl(bl^3+4bl^2+6b^2l\bigr).
 \tag{3}
\]
The checker finds the strict reverse inequality on both prime rows below.

## 5. Exact checks

**[Exact computation]** Replay from this directory with Python 3 and its standard library.

```sh
python3 -IB bound_heavy.py > /tmp/bound_heavy.log
cmp /tmp/bound_heavy.log bound_heavy.log
```

The two finite fixtures each have two explicit Sidon blocks with the residue pattern of §1. The checker counts helper partners by membership and replays the five rules to termination, asserting that every query gets a No. It compares the entire ordinary output with the repository's unmodified refiner. For the larger final fixture the checker uses integer bitsets. It removes the closed neighborhoods of $a,b$ from the live set and counts pairs in the remainder of gap $|a-b|$ or sum $a+b$. It subtracts graph edges of the matching gap or sum. The two cases cannot overlap after $a,b$ are excluded. The sum count discards a possible diagonal by integer division by two. Pair eligibility only decreases, so a lexicographic scan with immediate rule-1 deletions implements rule 4. At the end, summing the remaining pair loads at a vertex counts each incident active four-set three times. [Sweep lemma](../upper-marginal-sharp/terminal/SWEEP.md) · [Independent wheel certificate](../terminal-census/census.py)

| Full fixture | Input sites | Surviving sites | Wheel edges | Least initial wheel-edge load | Certified core wheels |
|---|---:|---:|---:|---:|---:|
| ordinary, $L=6$ | 212 | 54 | 20 | 44 | 2 |
| final, $L=6$ | 2,372 | 559 | 20 | 584 | 2 |

Removing helper residue 8 eliminates exactly the spoke of difference 5 modulo 10 on each ordinary-fixture wheel. The larger prime rows use the construction in §§1–2 at its specified chain level. They check **every core pair within each block**, every gap between successive blocks, the separation of pair sums, and the common cutoff for both tables. For counting differences of $A$, the code partitions pairs between the prefix and the progression tail and checks this formula against direct enumeration on four smaller clouds. For eight blocks spread across each prime row, the checker also compares every load with a shift and population count on the actual helper-index bitset. Together these calculations check the core phase. Section 3 proves that the helper-only tail preserves it.

| $p$ | $M$ | $L$ | $T_4$ ordinary / final | Wheels | Minimum load on a wheel edge | Helper progression excluded by (3) |
|---:|---:|---:|---:|---:|---:|---:|
| 50,021 | 160,134,428,224 | 6 | 36 / 576 | 2,501 | 576 | 23,616 |
| 250,007 | 4,000,224,003,136 | 7 | 49 / 784 | 12,500 | 784 | 61,936 |

A separate control exercises the charging calculation in (2) on 160 sites with a Sidon record and a matching. It finds 401 rich labels and charges 42 of them to discarded pairs. It enumerates the surviving sum and gap pairs, constructs every counted four-set directly, and checks both the per-class lower bound and the three-incidence cap. A full run took 11.03 seconds wall time and 107,020 KiB peak RSS on this machine. [Checker](bound_heavy.py) · [Exact output](bound_heavy.log)

**[Literature context]** The repository's Lean-checked limsup bound is $\sqrt{2/3}$. Phal and Gemini proved a strict improvement over 1. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The October sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied sources, followed by Park's independent proof. The results above concern the deletion argument and give no new coefficient for $\ell(N)$. [Repository bounds](../ROADMAP.md) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
