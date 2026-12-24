# No Bose–Chowla image at q = 388961 holds 5 marks: aggregate of the seven pair scans (P9ap)

**Outcome. All seven pair scans at $q=388961$ are complete, and each has max 4 marks [exact computation]. Every image with $\ge4$ (hence every image with $\ge5$) marks contains one of the seven scanned pairs [paper proof, and checked by script]. So no Bose–Chowla image $cB+v$ ($c$ a unit mod $N$) at $q=388961$ holds $\ge5$ of the 8 marks [exact computation].** Over all pairs there are 18 distinct 4-mark $(c,v)$. They form exactly 9 distinct images, each found as a Frobenius pair $(c,v),(qc,v+N/2)$ [paper proof + exact computation]. The random-mark model predicts 6.3 images (Poisson tail $P(\ge9)=0.19$) [heuristic]. Deletion repair to 5 marks fails on all 9 (REACHDENSE7/9/11/12). So the Bose route of [REACHDENSE3](REACHDENSE3.md) is **closed at this $q$**, and it would need other primes of the row. No new scans were run here.

Files: [aggregate14.py](aggregate14.py), [aggregate14.log](aggregate14.log). Inputs are the raw scanner logs already in this folder: `bosescan.log` for $(1,3)$ ([REACHDENSE5](REACHDENSE5.md)), `bosescan_23*.log` ([REACHDENSE7](REACHDENSE7.md) §3, [REACHDENSE8](REACHDENSE8.md)), `bosescan_67*.log` ([REACHDENSE9](REACHDENSE9.md)), `bosescan_04_*.log` ([REACHDENSE10](REACHDENSE10.md)), `bosescan_05_*.log` ([REACHDENSE11](REACHDENSE11.md)), `bosescan_12_*.log` ([REACHDENSE12](REACHDENSE12.md)), `bosescan_45_*.log` ([REACHDENSE13](REACHDENSE13.md)), and the image hashes `images*.log`. Notation follows REACHDENSE5/7: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b\bmod N:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`.

## 1. The cover [paper proof; exact computation]

`aggregate14.py` recomputes $\gcd(y_b-y_a,N)$ for all 28 pairs. The unit pairs are exactly $(1,3),(2,3),(6,7)$, and the four chosen non-unit pairs have $g=14,98,84,252$ for $(0,4),(0,5),(1,2),(4,5)$.

**Lemma.** Every set of $\ge4$ marks contains one of the seven pairs $P=\{(1,3),(2,3),(1,2),(0,4),(0,5),(4,5),(6,7)\}$.

*Proof.* Read $P$ as the edges of a graph on the indices $0..7$. It is the disjoint union of the triangles $\{1,2,3\}$ and $\{0,4,5\}$ and the edge $\{6,7\}$. A set of indices that contains no pair of $P$ is independent in this graph, so it takes at most one vertex from each of these three parts. Hence it has at most 3 elements. $\square$

The script checks the same thing exhaustively: all 70 four-subsets contain a pair of $P$, and the largest mark set without one has 3 marks. Now let $cB+v$ be an image with $\ge5$ marks. By the lemma it holds both marks of some $(a,b)\in P$. The scan of $(a,b)$ visits **every** unit $(c,v)$ whose image holds $y_a$ and $y_b$, each exactly once. For unit pairs this is REACHDENSE5 §2; for non-unit pairs it is the $(s,s',\ell)$ parametrisation of REACHDENSE7 §2, validated by brute force there. The scan counts the marks exactly whenever there are $\ge4$ (REACHDENSE5 §3: the early exit only truncates 3-mark counts). So such an image would show up as a chunk with max $\ge5$.

## 2. The seven scans [exact computation]

For each pair, the script reads every raw chunk log and checks the following:
- every file has the same $q$, $N$ and $|B|$/hash header, and non-unit logs give the right $(a,b)$, $d$, $g$ and lift count;
- each WITNESS line belongs to the next chunk line of its file, and the number of WITNESS lines equals that chunk's "$\ge4$ marks" count;
- a chunk occurs twice only if the two lines are identical (a rerun);
- the chunk intervals tile $[0,q)$ exactly, with no gap and no overlap;
- the pair counts sum to $q(q-1)$ for unit pairs, or to the header's same-residue total for non-unit pairs;
- every max is $\le4$.

WITNESS lines printed after a file's last chunk line come from a chunk that was cut off. They are not counted, and the script asserts that each was found again by a completed chunk.

| pair | $g$ | chunk logs | rows | ordered pairs | 3 marks* | 4-mark $(c,v)$ | images | max |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| (1,3) | 1 | 1 | $[0,q)$ | 151290270560 | 351170 | 0 | 0 | 3 |
| (2,3) | 1 | 9 | $[0,q)$ | 151290270560 | 351920 | 6 | 3 | 4 |
| (6,7) | 1 | 9 | $[0,q)$ | 151290270560 | 353206 | 6 | 3 | 4 |
| (0,4) | 14 | 20 | $[0,q)$ | 10806086720 | 350510 | 2 | 1 | 4 |
| (0,5) | 98 | 20 | $[0,q)$ | 1543393280 | 342184 | 4 | 2 | 4 |
| (1,2) | 84 | 95 | $[0,q)$ | 1800884800 | 348082 | 2 | 1 | 4 |
| (4,5) | 252 | 95 | $[0,q)$ | 600165280 | 349524 | 4 | 2 | 4 |

\*Partial counts (early exit, REACHDENSE5 §3). Non-unit "ordered pairs" are same-residue pairs, each tried with $g$ lifts. These totals agree with `combine*.log`. The per-chunk recount from $B$ is done there (`combine04/05/12/45.py`) and is not repeated here, because aggregate14 needs no $B$ dump.

## 3. Distinct images [paper proof + exact computation]

**Frobenius pairing.** Since $t^2=t+19$, the conjugate is $t^q=1-t$. For $b\in B$, write $t^b=t+\alpha$. Then $t^{qb}=1-t+\alpha=-(t-1-\alpha)=t^{N/2}\,t^{b'}$ with $b'\in B$, because $t$ is primitive and so $t^{N/2}=-1$. The map $\alpha\mapsto-1-\alpha$ is a bijection, so $qB=B+N/2$. Since a unit $c$ is odd, $cN/2\equiv N/2$, and
$$(qc)B+(v+N/2)=c(B+N/2)+v+N/2=cB+v\pmod N.$$
Also $qc\not\equiv c$. So every image arises from at least the two $(c,v)$ of a pair $\{(c,v),(qc,v+N/2)\}$, and a complete scan of a pair inside the image reports both.

The 18 distinct $(c,v)$ over the seven scans split into 9 such pairs, and **both members of every pair were found**. The residue-set hashes in `images*.log` were computed from the full $B$ by `images23.py`/`images67.py`. They group the same 18 $(c,v)$ into the same 9 classes, so these are 9 **distinct** images [exact computation]. Every image was also reported, with both $(c,v)$, by **every** scanned pair it contains. For example, $\{0,2,3,4\}$ was found by $(2,3)$ and by $(0,4)$, and both $\{2,3,4,5\}$ images by $(2,3)$ and by $(4,5)$. This cross-pair consistency is a check that independent scans agree.

| marks | image hash | $(c,v)$ pair | found by | deletion repair to 5 |
|---|---|---|---|---|
| 0 1 6 7 | f17cad1c88105d3b | (16776851393, 26100155733), (72168256033, 101745485493) | (6,7) | fails, REACHDENSE7 #4 |
| 0 2 3 4 | 99fe2cdc1dac7fe1 | (24584372473, 4733980929), (35966508953, 80379310689) | (2,3),(0,4) | fails, REACHDENSE7 #6 |
| 0 3 5 6 | 174b4f45a8f0e4f3 | (48869017019, 40155972358), (134557293979, 115801302118) | (0,5) | fails, REACHDENSE11 |
| 0 3 5 6 | 24cec5b5c803ebb5 | (58911964219, 40155972358), (124514346779, 115801302118) | (0,5) | fails, REACHDENSE11 |
| 1 2 5 7 | 77fa5dfe2394ff84 | (36192295189, 63248520137), (98041991669, 138893849897) | (1,2) | fails, REACHDENSE12 |
| 2 3 4 5 | f7ca5e4401006378 | (11121356023, 32968167590), (71223066263, 108613497350) | (2,3),(4,5) | fails, REACHDENSE7 #1 |
| 2 3 4 5 | 175626a6c4971862 | (138469713937, 47994339049), (146194848497, 123639668809) | (2,3),(4,5) | fails, REACHDENSE7 #2/#3 |
| 2 5 6 7 | 02b1e23c49c76880 | (924726107, 28213288494), (64493625787, 103858618254) | (6,7) | fails, REACHDENSE7 #5 |
| 3 4 6 7 | a7c69eab55437236 | (63144248711, 84110235742), (124456402471, 8464905982) | (6,7) | fails, REACHDENSE9 |

This count, 9 images, matches the per-pair notes: 5 images in REACHDENSE7, 0 new in REACHDENSE8 and REACHDENSE10, 1 new in REACHDENSE9 and REACHDENSE12, 2 new in REACHDENSE11, and 0 new in REACHDENSE13. In every repair run the disjoint-conflict packing (a lower bound on deletions) is $\ge70494$, and the deletion slack is $23380=0.051m$. So no deletion-only repair of any of the 9 images reaches 5 marks at size $\ge\lceil4m/5\rceil$ [exact computation, in the cited logs].

## 4. Against the random-mark model [heuristic]

This extends REACHDENSE5 §4 to all 8 marks. A unit $(c,v)$ holds a given set of $j$ marks with probability $\approx(q/N)^j$. There are $N\varphi(N)$ pairs $(c,v)$, $\varphi(N)/N=0.180525$ and $q^2/N=1.000000$. The expected numbers are then:
- 4-mark $(c,v)$ through a fixed scanned pair: $15\cdot0.1805=2.708$. Observed per pair: 0, 6, 6, 2, 4, 2, 4.
- 4-mark $(c,v)$ over all 8 marks: $70\cdot0.1805=12.64$, which is **6.32 images**. Observed: 18, which is **9 images**. A Poisson(6.32) count is $\ge9$ with probability 0.187, so this is consistent with the model.
- One fixed 4-subset: expected 0.090 images. $\{y_2,y_3,y_4,y_5\}$ holds 2, which has Poisson probability 0.0038. These marks are close to an arithmetic progression (REACHDENSE7 §4). This looks like the one structured excess. It is not tested further.
- 5-mark $(c,v)$ at this $q$: $56\cdot0.1805\cdot q^5/N^3\approx2.6\times10^{-5}$. Observed: 0. This is as expected.

REACHDENSE3 §3's "about 9 Bose images with 4 marks per $q$" is a row-level estimate. At this $q$ the exact $\varphi(N)/N$ gives 6.3, and the observed 9 lies between the two.

## 5. What it means for the Bose route of REACHDENSE3, and what stays open

- **Closed at this $q$** [exact computation]. Bose images at $q=388961$ give at most 4 marks. For each of the 9 four-mark images, adding any fifth mark forces $\ge70494$ ($0.154m$) deletions, while the slack is only $23380$ ($0.051m$). So images plus deletion cannot produce a 5-mark dense Sidon target at this prime. REACHDENSE3 §4's "finding a 4-mark Bose image" is answered (9 images), and its "5 marks" question is answered negatively for this $q$.
- **Other $q$** [heuristic]. A full 7-pair scan costs about 70 core-hours per prime: about 105 core-minutes for each unit pair and about 10 core-hours for each non-unit pair (REACHDENSE7 §6). The model gives $\approx2.6\times10^{-5}$ five-mark $(c,v)$ per $q$, so about 0.13 over the whole row (REACHDENSE3 §3). Exhausting the row is out of reach (about $5\times10^5$ core-hours), and a single further $q$ is very unlikely to help. A sharper search would choose $q$ for which the marks have structure, such as the near-AP $\{y_2,..,y_5\}$ above. Whether that helps is untested.
- **Singer** (REACHDENSE3 §4 item 3) has density $q\ge0.99m$, so it has slack for deletion repair, but it needs $\mathbb F_{q^3}$ logs. It was not attempted, and it is out of scope here.
- **[open] (sharp).** Is there an admissible prime $q\ne388961$ of the active row ($\ell=26$) whose Bose family has an image $cB+v$ holding $\ge5$ of the 8 marks, or a 4-mark Bose image whose repair by re-lifting (not deletion) reaches 5 marks at size $\ge\lceil4m/5\rceil$ while avoiding $X$? At $q=388961$ both answers are no: there is no 5-mark image, and deletion fails on all 9 four-mark images. Re-lifting of Bose images is unmeasured. [Update (P9ar): [REACHDENSE15](REACHDENSE15.md): re-lifting **does** reach 5 marks: image $\{0,2,3,4\}$ plus $y_1=120$ gives a Sidon $S\subseteq[1,M]$ avoiding $X$ with $|S|=366251\ge\lceil4m/5\rceil$, checked directly in $\mathbb Z$; 24 of the 36 (image, fifth mark) cases are impossible.]

## Reproduce (from this folder)

```sh
python3 -I aggregate14.py | cmp - aggregate14.log     # < 1 s; reads the logs only, no B dump, no Lean
```
