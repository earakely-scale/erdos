# Erdős #530, the other side: is there an N-set whose largest Sidon subset is below √N? (task t-323ddaa05b)

Write s(A) for the size of a largest Sidon subset of a finite A ⊂ ℝ, and ℓ(N) = min_{|A|=N} s(A).
The interval gives ℓ(N) ≤ s([1,N]) = (1+o(1))√N. #530 would have a negative answer if some family
had s(A) ≤ (1−δ)√|A| for infinitely many sizes.

**Status: computation only. This note proves no new theorem.** Everything below is an exact
finite computation at small N. It cannot detect asymptotic behaviour, and it claims none.

## Method (what is exact)

* Every finite A ⊂ ℝ is Freiman-2-isomorphic to a set of integers, and s is invariant under
  Freiman 2-isomorphism. So working with integer sets loses nothing. In particular
  {a + bα : 0≤a<P, 0≤b<Q} with α irrational is encoded as {a + 2P·b}. Sums (a+a')+(b+b')·2P
  determine (a+a', b+b') because 0 ≤ a+a' ≤ 2P−2 < 2P.
* A subset S ⊂ ℤ is Sidon iff all its positive differences are distinct.
  `sidon_max.c` is an exhaustive Russian-doll branch and bound that uses this test.
  R[i] is the maximum over the suffix A[i..]. Since R[i] ∈ {R[i+1], R[i+1]+1}, the solver only
  needs to decide whether a Sidon set of size R[i+1]+1 that contains A[i] exists. It prunes with
  s+R[t] < target and with the count of the remaining compatible candidates.
  The output is the exact maximum together with a witness.
* `run_families.py` re-checks every witness: all pairwise sums are distinct. For intervals,
  `summarize.py` asserts that s([1,N]) equals the largest m with optimal Golomb length
  G(m) ≤ N−1 (OEIS A003022). This is an independent check of the solver on the hardest family.
* `ilp_check.py` re-solves instances as 0/1 ILPs (scipy HiGHS), with one constraint for each
  additive quadruple, under a 60 s limit per instance. Log: `ilp.log`. Under the 8-minute run
  limit it solved 48 instances: all 23 at N=16, all 22 at N=25, and 3 at N=36. **It agreed with
  the search on all 48.** At N=36 the interval and two-intervals instances hit the 60 s limit,
  and the run was cut there.
* Reproduce: `gcc -O2 -o sidon_max sidon_max.c && python3 run_families.py results.jsonl 16 25 36 49 64 81 --timeout 60 && python3 summarize.py results.jsonl && python3 ilp_check.py results.jsonl 36 && python3 sumsets.py sumsets.jsonl --timeout 30 --maxN 81`.

## Families (N = |A|; seed 530)

* the interval [1,N];
* two intervals of lengths ⌊N/2⌋ and ⌈N/2⌉ with gaps N/4, N/2, 2N and 10N;
* three intervals of length N/3 separated by gaps of the same length;
* an AP with difference 1 followed by an AP with difference 2;
* the first N elements of 2ℕ ∪ 3ℕ;
* the generalised APs P×Q (most nearly square) and 2×N/2;
* the squares {1²,…,N²};
* three random N-subsets of [1, cN] for each c ∈ {1.25, 1.5, 2, 4}.

## Results (`python3 summarize.py results.jsonl`; raw data in `results.jsonl`, log in `run.log`)

| N  | s([1,N]) | s/√N  | smallest s among other families | attained by |
|----|----------|-------|------------------|-------------|
| 16 | 5  | 1.250 | 6  | many (two/three intervals, grids, dense random) |
| 25 | 6  | 1.200 | 7  | two intervals, 2ℕ∪3ℕ, dense random |
| 36 | 8  | 1.333 | 8  | two intervals gap 9, random density 0.8 (**tie** with interval) |
| 49 | 9  | 1.286 | 10 | two/three intervals, AP1+AP2, 2ℕ∪3ℕ, dense random |
| 64 | 10 | 1.250 | 11 | two intervals, AP1+AP2, 2×32 grid, dense random |
| 81 | 11 | 1.222 | 12 | two intervals (all gaps), AP1+AP2, random density 0.8. Grid 9×9 and squares timed out (60 s), and the 15-min run limit cut the random families with density ≤ 2/3 |

Instances that timed out (squares at N=49 and 64, one random density-1/4 set at N=64, and those
listed for N=81) are left out of the column of minima. They are not proved to exceed the interval.

Observations. These are supported by computation and nothing more, and concern only the
instances solved exactly:

1. **No exactly solved instance beats the interval.** Among the instances solved exactly
   (timeouts are excluded and say nothing), s(A) ≥ s([1,N]) at every N tested. Equality
   occurs only at N = 36. Every exactly computed ratio s/√N is ≥ 1.2. At these sizes s([1,N])
   itself is well above √N (ratios 1.20–1.33 in the table), so the meaningful comparison here
   is with s([1,N]) at equal N, not with √N. No claim is made about the order of
   s([1,N]) − √N or about how large N must be before any ratio could fall below 1.
2. The runner-up is consistently "two intervals" (any gap) or a dense random set
   (density ≥ 2/3). These are one element above the interval. Sparser sets (density 1/2,
   1/4) and grids are larger. Squares are far larger (12, 16, 20 for N = 16, 25, 36) and the
   search times out at N ≥ 49 because squares have few additive coincidences.
3. For two intervals, the gap barely matters (N = 25, 49, 64, 81; at N = 36 gap N/4 gives 8 and the other gaps give 9). That fits Riblet's
   asymptotic constant for unions of two intervals being an asymptotic statement that small N
   cannot see. I have not checked his paper, so no comparison is claimed.

## Sumset family (`sumsets.py`, data `sumsets.jsonl`, log `sumsets.log`)

A sumset S has no prescribed size, so each S is compared with the interval of the same size:
deficit = s(S) − s([1,|S|]), with s([1,|S|]) taken from optimal Golomb lengths (A003022) as in
`summarize.py`. Families (seed 530, only 16 ≤ |S| ≤ 81 kept): A+A with A a random k-subset of
[0, ck) for c ∈ {1.5, 2, 4, 8}, k = 4..13; A+B with A, B independent random k-subsets of
[0, 2k), k = 4..11; A+A with A = [0,k) ∪ {3k}; A+A with A the first k Mian–Chowla terms;
{i²+j² : 0 ≤ i ≤ j < k}. Witnesses are re-checked as Sidon sets by `run_families.solve`.

Reproduce: `python3 sumsets.py sumsets.jsonl --timeout 30 --maxN 81` (about 4 min).

Result: 109 sets with |S| from 16 to 81; 107 solved exactly; 2 timed out at 30 s
(A+A random c=8 k=13, |S|=77; A+A Mian–Chowla k=11, |S|=66) and are excluded.
Deficits of the solved sets: 0 (32 sets), 1 (27), 2 (29), 3 (5), 4 (14). **No solved sumset
has negative deficit.** All 32 ties are dense sumsets (A+A with c ∈ {1.5, 2}, or A+B), which
are intervals or intervals with at most 7 holes. Sparser sumsets (c = 4, 8, Mian–Chowla, sums
of two squares) are 1–4 above the interval. So at these sizes sumsets behave like the other
families: the densest, most interval-like sets come closest to the interval and none goes
below it.

Where the sumset experiment stops: the sizes are capped at |S| ≤ 81 by the same exponential
search cost as above, and k ≤ 13 keeps |A+A| in that range. Larger or more structured sumsets
(A+A+A, A+B with A, B generalised APs, sumsets of large Sidon sets) were not run.

## Where this stops

* Exact search is exponential: the interval takes 8 s at N = 81 and > 100 s at N = 100, on a
  loaded 2-core machine. All exact results above are for N ≤ 81. They show no trend below 1,
  and none could be expected to appear at these sizes, since even s([1,N]) has ratio ≥ 1.2
  here. How large N would have to be to detect a family with s(A) ≤ (1−δ)√N is not
  established by anything in this note.
* Next steps that could still say something: (a) compare families at equal N by the deficit
  s(A) − s([1,N]) for N up to ~100 with a faster solver (bitset candidate sets, symmetry
  breaking under reflection x ↦ max+min−x); (b) heuristic search (greedy and local search)
  at large N. A Sidon subset found that way is only a **lower bound** on s(A) for that one
  set. It cannot certify an upper bound on ℓ(N), and it cannot certify that a candidate has
  small s(A) or a negative deficit; for that an exact upper bound on s(A) is needed (complete
  search, or an LP/ILP dual bound).
