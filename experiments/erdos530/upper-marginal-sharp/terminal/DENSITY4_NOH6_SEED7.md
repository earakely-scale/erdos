# A shared helper distance accounts for all 40 failures at seed 7

**[Exact computation]** In the stretched ordinary layout with $L=6$, $k=8$, $h=3$ and $P=9216$, pools 1 and 3 each contain twenty disjoint region pairs at distance 3,360. Each of the forty pairs has initial load $19+20=39$. An unmarked pair must have load strictly below $T=36$. Moving pool 3's helpers inward separates the two distances. The forty loads become 19, all ten seeds pass the full initial test, and the largest occupied site $M$ stays the same for each seed. Pool and record numbers start at zero. [Original layouts](DENSITY4_NOH6_REGION.md), [replay log](density4_noh6_seed7.log)

## The forty pairs [exact computation]

Each entry $x$ in the table denotes the pair $(x,x+3360)$. Larger endpoints are printed explicitly in the replay log. Each column selects one side of the record. In pool 1 every pair joins a mark to a helper. In pool 3 every pair joins two helpers. None is a designated pair of marks.

| Record | Pool 1, left | Pool 1, right | Pool 3, left | Pool 3, right |
|---:|---:|---:|---:|---:|
| 0 | 46569471486 | 46569474857 | 151856904676 | 151856924205 |
| 1 | 46569664666 | 46569668031 | 151857182872 | 151857202397 |
| 2 | 46569799892 | 46569803278 | 151857739264 | 151857758766 |
| 3 | 46569877164 | 46569880531 | 151858481120 | 151858500651 |
| 4 | 46569973754 | 46569977163 | 151859269342 | 151859288965 |
| 5 | 46570321478 | 46570324907 | 151859501172 | 151859520827 |
| 6 | 46570804428 | 46570807846 | 151860382126 | 151860401740 |
| 7 | 46571036244 | 46571039657 | 151860706688 | 151860726265 |
| 8 | 46571074880 | 46571078267 | 151860753054 | 151860772617 |
| 9 | 46571094198 | 46571097578 | 151860892152 | 151860911672 |

**Load formula [proved on paper].** Fix a pair $x<y$ in pool $j$. In the host with $x,y$ removed, count pairs $u<v$ satisfying either $v-u=y-x$ or $u+v=x+y$. Each such pair gives a four-set with an equal-sum partition. Conversely, putting $x,y$ on the same side of a partition gives the sum condition and putting them on opposite sides gives the difference condition. Both conditions at once would force $(u,v)=(x,y)$, already removed. Thus the two counts add. As the block spacing exceeds twice the maximum local width and the block indices are Sidon with doubles, a completion outside pool $j$ must use two sites in one other pool and satisfy the difference condition. This gives the within-pool and cross-pool split for region pairs as well as wheel pairs. [SPLIT, The exact load](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper)

At seed 7 the REGION stretch is $g=2$. For the three helpers the offsets are $B=(0,11,24,34)$, including the mark at $0$. In pool $j$ a record with marks $u<v$ has left sites $u-s_j b$ and right sites $v+s_j b$ for $b\in B$, where $s_j=g(S_j+1)$. Pool 1 has $S_1=69$ and pool 3 has $S_3=167$. The distance coincidence is

$$
140(24-0)=3360=336(34-24).
$$

**[Proved on paper from these parameters]** Each representation gives one pair on each side of each of ten records. These twenty pairs are mutually disjoint within each pool because the records and their two sides have disjoint supports. For any one of the forty pairs, the nineteen other pairs in its own pool and all twenty in the other pool are valid difference completions. This already gives 39. In general, a distance shared by $m$ same-side families from distinct pools gives each member pair at least $20m-1$ completions in this ten-record construction. Thus at $T=36$ any such overlap between two pools forces the initial test to fail. A common further stretch multiplies both distances by the same factor and preserves the coincidence. [WR, Lemma B1](DENSITY4_WR.md#3-the-regionregion-term)

**[Exact computation]** For every listed pair these 39 completions exhaust the load. The replay enumerates partners independently from the host by both equations and compares the resulting set and count with `BlockRefiner.by_pair`. Here rr means two region sites (marks or helpers), wr means one wheel and one region site, and ww means two wheel sites.

| Queried type | Pairs | Own rr, difference | Cross rr, difference | All wr | All ww | Sum completions | Load | Excess over $T$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Pool 1, mark–helper | 20 | 19 | 20 | 0 | 0 | 0 | 39 | 3 |
| Pool 3, helper–helper | 20 | 19 | 20 | 0 | 0 | 0 | 39 | 3 |

## Moving helpers inward [proved on paper]

Let $C$ be the set of positive differences between elements of $B$. In increasing pool order choose the largest integer $s'_j\le s_j$ satisfying

$$
s'_j>S_j,\qquad s'_j\min C>S_*:=\max_i S_i,\qquad
s'_j C\ \cap\ \bigcup_{i<j}s'_i C=\varnothing.
$$

If no candidate exists, the rule reports failure. For every admissible choice, place the helpers at $u-s'_j b$ and $v+s'_j b$ for $b>0$. All marks, wheel sites and block shifts retain their coordinates. Disjoint scaled difference sets also underlie the prime-step construction. The inward search here uses the already stretched records and requires no new record placement. [STEPS, The rule](DENSITY4_STEPS.md#1-the-rule)

1. A same-side pair in one record has distance in $s'_j C$. The disjointness test therefore excludes **every cross-pool completion by another same-side pair of a single record** at that distance. In seed 7 this removes the full twenty-pair term, in both directions.
2. The new helpers stay inside the old record interval. Every adjacent gap on one side is at least $s'_j\min C>S_*$. The central gap between marks remains $v-u$. Between consecutive records, the gaps can only increase. Thus the only region pairs at distance at most $S_*$ are still the two marks of each record. The mark target stays Sidon, and the matched helper pairs retain their prescribed sum $u+v$. [REGION, Same-position loads](DENSITY4_NOH6_REGION.md#same-position-loads-proved-on-paper)
3. The last wheel site in each pool still attains its old local maximum. All sites remain in their old block intervals. Hence each width used for placement (the maximum coordinate relative to its block shift) and the occupied endpoint $M$ keep their old values. The positions and $P$ are unchanged as well.

The disjointness proof excludes one source of difference completions. The replay below checks all other sources, all pair types, and existence of the chosen steps on these ten layouts.

## Ten-seed replay [exact computation]

For seed 7 the rule changes only pool 3, from step 336 to 335. Its twenty helper–helper pairs move to distance $335(34-24)=3350$. Pool 1's twenty mark–helper pairs remain at 3360. For all forty transported pairs the measured load is now 19 own-pool region difference completions and zero in every other category.

The table counts all unmarked pairs failing through a distance shared by two same-side record families. The full original initial test found no other failures. After the change, the full test checks that every designated mark pair has load exactly 36 and every other pair has load below 36. Where the steps already satisfy the rule, the checker verifies equality of the entire reconstructed host and reuses its initial test.

| Seed | Failing pairs before | Failing pairs after | Occupied $M$ both times |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 254960096747 |
| 2 | 0 | 0 | 318666129656 |
| 3 | 0 | 0 | 295575575917 |
| 4 | 0 | 0 | 304262830823 |
| 5 | 0 | 0 | 335485400190 |
| 6 | 0 | 0 | 318705526156 |
| 7 | 40 | 0 | 322949017276 |
| 8 | 0 | 0 | 314471999958 |
| 9 | 0 | 0 | 297137728168 |
| 10 | 0 | 0 | 322124634827 |

The checker imports REGION's layout construction and SPLIT's region-distance counter. Only seed 7 changes under the rule. The nine other seeds have no shared same-side family distance. Run the replay from this directory with assertions enabled. [Checker](density4_noh6_seed7.py), [expected output](density4_noh6_seed7.log)

```sh
python3 -IB density4_noh6_seed7.py > replay.log
cmp replay.log density4_noh6_seed7.log
```

The measured replay took 260.85 seconds and peaked at 153,736 KiB RSS. Its 51 output lines matched the saved log byte for byte.

## Scope [open]

The computation checks initial loads on ten finite layouts. Whether arbitrarily large terminal graphs can carry linearly many isolated non-h-perfect atoms (BOUND P6) remains open.

For the broader Sidon-subset problem, Phal–Gemini give an asymptotic upper coefficient strictly below 1. Bailleul–Riblet prove the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the available references is the October 2026 sidon-palomar report. Park also proves that coefficient. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
