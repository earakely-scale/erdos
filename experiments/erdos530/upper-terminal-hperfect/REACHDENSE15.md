# Re-lifting repair of the 4-mark Bose images at q = 388961: a 5-mark dense Sidon target (P9ar, part 2)

**Outcome: part (2) of [REACHDENSE14](REACHDENSE14.md) §5 [open], answered positively for one image.** The 4-mark image #2 below (marks $y_0,y_2,y_3,y_4$) plus the fifth mark $y_1=120$ has a lift-or-delete repair $S\subseteq[1,M]$ that is Sidon in $\mathbb Z$, holds the five marks $1,120,17402255676,17402255677,34804511099$, avoids all 161 core sites of $X$, and has $|S|=366251\ge\lceil4m/5\rceil=365581$ [exact computation, witness checked directly in $\mathbb Z$, §3]. Deletion alone cannot do this (REACHDENSE7/14: packing $\ge70494$ against slack 23380). Re-lifting is what makes it work: 56,161 residues take their upper lift $r+N$, and 22,711 are deleted. For 24 of the 36 (image, fifth mark) cases, re-lifting **provably** cannot reach 5 marks [exact computation, §2]. The other 11 cases (fifth mark $y_0$ or $y_1$) are not decided here [open]. Part (1) (other $q$) was not attempted.

Files: [relift15.py](relift15.py) / [relift15.log](relift15.log) (all 36 cases, lower bounds), [relift15_search.py](relift15_search.py) / [relift15_search.log](relift15_search.log) (the lift search that found the witness and writes it), [relift15_check.c](relift15_check.c) / [relift15_check.log](relift15_check.log) (direct check in $\mathbb Z$). Imported unchanged: `reachmob.py` (row data: marks, $X$, $m$, $M$). The field arithmetic is the one of `bose_repair.py`, copied, since that file has no importable conflict routine. Notation as in REACHDENSE5/7/14: $q=388961$, $N=q^2-1=151290659520$, $M=26^8=208827064576$, $m=26^4$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`.

## 1. The lift-or-delete model [paper proof]

Let $I=cB+v\bmod N$ be one of the 9 four-mark images, with residues $r\in[1,N]$ ($0\mapsto N$). Since $M-N=57536405056=0.380N$, a residue $r\le M-N$ has two lifts in $[1,M]$, $r$ and $r+N$ ("double"; about 38% of each image). The rest are single. A *lift-or-delete repair* keeps a subset of residues, gives each kept residue **one** lift, and adds the fifth mark $y$ (a mark $<N$ not in the image). The 4 image marks keep their own lift.

- *The kept lifts are Sidon in $\mathbb Z$.* If $a+b=c+d$ in $\mathbb Z$, then the residues satisfy the same equation mod $N$. Since the image is Sidon mod $N$ (REACHDENSE2 Lemma 2), $\{a,b\}\equiv\{c,d\}$, and since each residue has one lift, $\{a,b\}=\{c,d\}$.
- *So the only conflicts involve $y$*: $y+s=s_1+s_2$ ($s_1=s_2$ allowed) or $2y=s_1+s_2$. Each reduces to a conflict mod $N$, so it is one of the $\approx q/2$ mod-$N$ conflicts that `relift15.py` lists with the field arithmetic of `bose_repair.py` (cross-checked against a direct mod-$N$ search on 40 sampled $s$ per run). With $\varepsilon\in\{0,1\}$ the lift choice and $t_0=(y+r_s-r_{s_1}-r_{s_2})/N$, the conflict holds in $\mathbb Z$ iff $\varepsilon_{s_1}+\varepsilon_{s_2}-\varepsilon_s=t_0$; for $2y=s_1+s_2$, iff $\varepsilon_{s_1}+\varepsilon_{s_2}=(2y-r_{s_1}-r_{s_2})/N$.
- *Core sites.* No image meets $X$ in its identity lift (hits 0, as in REACHDENSE7). A double residue whose upper lift lies in $X$ is treated as single. In fact there are none (the log prints "upper lift in X 0").
- *Size.* $|S|=q-\#\text{deleted}+1$, so the deletion slack is $q+1-\lceil4m/5\rceil=23381$. (REACHDENSE7 prints 23380, one less; using 23381 only weakens the impossibility claims below, and the witness has 22711 deletions, below both.)

## 2. Lower bounds: 24 of 36 cases impossible [paper proof + exact computation]

These are the two levels of REACHDENSE4 §1. Call an element *free* if it is double and not a mark.
- Level 1: a conflict with no free element that holds at $\varepsilon=0$ loses one of its non-mark elements in every repair.
- Level 2: for a free $k$, take a conflict $T_0$ whose only free element is $k$ and that holds at $\varepsilon_k=0$, and a conflict $T_1$ of the same kind that holds at $\varepsilon_k=1$. Then every repair deletes an element of $T_0\cup T_1$.

A family of pairwise disjoint such sets (greedy, smallest first) is a lower bound on the number of deletions. From `relift15.log` (all 9 images × 4 fifth marks, about 25 s per image):

| fifth mark | runs | packing / slack | verdict |
|---|---:|---|---|
| $y_2$ or $y_3$ | 7 | 1.06–1.08 | impossible |
| $y_4$ | 5 | 1.29–1.31 | impossible |
| $y_5$, $y_6$, $y_7$ | 12 | 1.44–1.61 | impossible |
| $y_0=1$ or $y_1=120$ | 12 | 0.705–0.72 | **undecided** by these bounds |

So image #1 (marks 0 1 6 7) cannot be repaired to 5 marks at all, and for the other 8 images only $y_0$ or $y_1$ can be the fifth mark. For small $y$ the conflicts split evenly between $t_0=0$ and $t_0=-1$ (about 97,000 each), and only about 5,500 are forced. That is why the bound is weak there.

## 3. The witness [exact computation]

`relift15_search.py Bfile 1 1 20 1000000 out.txt` takes image #2 ($c=24584372473$, $v=4733980929$; marks $y_0,y_2,y_3,y_4$) and $y=y_1=120$. It starts from the identity lift and makes improving flips of free elements until none is left (36,224 conflicts still hold). Then it runs a seeded WalkSAT walk of $10^6$ steps (pick a holding conflict, flip its best free element, with noise 0.2), which ends with 23,933 holding conflicts. A greedy hitting set then deletes 22,711 residues. The resulting $S$ has $366251$ integers, max $208826621319\le M$, and sha256 `3ac727f6db826b856c25dc89f2a81f73dda36e811f7ba924c9c4692809300f1e` of the file with one integer per line. This is a heuristic search; its output is checked as follows.

`relift15_check.c` checks $S$ directly, without the field arithmetic:
- every element is in $[1,M]$, the list is strictly increasing, and no element is a core site of $X$;
- the five marks are in $S$;
- the residues mod $N$ of $S$ are pairwise distinct (the hypothesis of §1's Sidon argument for $S\setminus\{y\}$; every residue other than $y$ is in the image by construction);
- **$y$ lies in no Sidon conflict in $\mathbb Z$**: over every pair $a,b\in S$ it tests whether $c=y+a-b\in S$ (excluding the trivial cases), and whether $2y=b+c$ with $b\ne c$. That is about $|S|^2/2\approx6.7\times10^{10}$ hash lookups.

Result ([relift15_check.log](relift15_check.log), 8 min wall on 4 threads at load ≈ 10): `|S|=366251 |X|=161 y=120: y-conflicts in Z 0 -> OK (y Sidon-free with S)`. As a test of the checker, the sets $\{1,3,120,122\}$ ($120+3=1+122$) and $\{1,120,239\}$ ($2\cdot120=1+239$) are reported as FAIL, and $\{1,3,120\}$ as OK.

Together with §1, $S$ is a Sidon set in $[1,M]$ of size $366251\ge\lceil4m/5\rceil$ that holds 5 of the 8 marks and avoids $X$. That is one mark more than any Bose or Ruzsa target so far (REACHDENSE7 and 14: 4 marks).

## 4. What stays open [open]

- The other 11 cases with fifth mark $y_0$ or $y_1$ were not searched. The search costs about 45 s per case, and the direct check about 8 min.
- **6 marks.** Can a repaired 5-mark target take a sixth mark? From §2, a sixth mark from $y_2..y_7$ on a 4-mark image already fails by level 1+2 in every case tested, so a 6-mark target would need one of the two images that hold $y_0$ and $y_1$ (#1, marks 0 1 6 7, which is impossible for every 5th mark) or a joint repair for $y_0$ and $y_1$ together on an image that holds neither. Neither is tested.
- Part (1) of the task (another admissible $q$) was not attempted.

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c && ./bosescan 388961 1 3 0 0 <marks> Bfile   # dump B (as REACHDENSE13)
python3 -B relift15.py Bfile | cmp - relift15.log                                       # about 4 min
python3 -B relift15_search.py Bfile 1 1 20 1000000 wit.txt | cmp - relift15_search.log # ~1 min; writes wit.txt
sha256sum wit.txt     # 3ac727f6db826b856c25dc89f2a81f73dda36e811f7ba924c9c4692809300f1e
python3 -B -c "import sys; sys.path.insert(0,'.'); import reachmob; X=reachmob.make_row(3,True)[2]; print(*sorted(X), sep='\n')" > X.txt
gcc -O2 -fopenmp -std=c99 -o relift15_check relift15_check.c
./relift15_check wit.txt 120 X.txt 151290659520 208827064576 1 120 17402255676 17402255677 34804511099 | cmp - relift15_check.log
```
Nothing in Lean is touched.
