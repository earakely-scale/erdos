# Erdős #530: Sidon subsets of dense sets in Z_m (the extraction step)

Task t-e21e83f893. Status labels: **[proved]** means a complete proof on paper
in this file, **[computed]** means exact computation rerun offline here,
**[unverified]** means recalled from memory without a source check. No network
was available in this sandbox, so every literature statement is unverified.

## Setup

A set S ⊆ Z_m is *Sidon* (Mathlib `IsSidon`) if a+b = c+d in S forces
{a,b} = {c,d}. Equivalently, the residues a−b over ordered pairs a ≠ b in S
are pairwise distinct. This also rules out 2a = 2b, i.e. b − a = m/2.
For D ⊆ Z_m write F(D) for the size of a largest Sidon subset of D, and

  g(δ) = liminf_{m→∞, m ∈ 𝓜} min_{D ⊆ Z_m, |D| ≥ δm} F(D)/√m,

where 𝓜 is the set of Singer moduli q²+q+1 (q a prime power) and Ruzsa moduli
p(p−1) (p prime). Restricting to 𝓜 matters: for a general m, Z_m is not known
to contain a Sidon set of size (1−o(1))√m. Taking an integer Sidon set inside
[0, m/2) gives only √(m/2). The 0.385 proof uses moduli from 𝓜 anyway: by the
prime number theorem p(p−1) ~ cN can be arranged for every c. g is
nondecreasing in δ, because a larger δ shrinks the set of admissible D.

**Transfer to #530 [proved in the 0.385 note, restated].** With L = liminf ℓ(N)/√N
and m = cN, the compression gives a D with density at least
δ(c) = 1/(2c) − 1/(8c²) + o(1). So for every c > 0,

  L ≥ √c · g(δ(c))   (needs g(δ) at that exact density; g is monotone)   (T)

* If g(δ) ≥ (1+κ)δ for all δ near 4/9, then (T) at c = 3/4 gives
  L ≥ (1+κ)·2/(3√3), and c = 3/4 stays the optimum.
* If g(δ) ≥ a√δ, then (T) gives L ≥ a·√(c·δ(c)) = a·√(1/2 − 1/(8c)) for every c,
  which tends to a/√2. Compare Theorem 3 below: a ≤ 1.

## Results

### Theorem 1 [proved]. g(δ) ≥ δ.
Let S ⊆ Z_m be Sidon with |S| = s. Then Σ_t |D ∩ (S+t)| = |D|·s, so some
translate gives |D ∩ (S+t)| ≥ δs. A subset of a Sidon set is Sidon, and so is
a translate. For m ∈ 𝓜 there is a Sidon S ⊆ Z_m with s = (1+o(1))√m:
Singer gives q+1 in Z_{q²+q+1}, Ruzsa gives p−1 in Z_{p(p−1)}. (The Lean library
has the Ruzsa set as `ruzsa_sidon`, and the averaging is inside
`exists_sidon_subset_of_cyclic`.) ∎

### Theorem 2 [proved]. Translates of one perfect difference set gain only O(1).
Let S ⊆ Z_m be a Singer set (m = q²+q+1, |S| = q+1, each nonzero difference
occurs exactly once). Set X(t) = |D ∩ (S+t)| with t uniform. Then
E X = δ(q+1) and

  Var X = q·δ(1−δ).

*Proof.* X(t) = Σ_x 1_D(x)1_S(x−t), so with Fourier coefficients
f̂(ξ) = Σ_x f(x)e(−xξ/m), Parseval gives
E X² − (E X)² = m^{−2} Σ_{ξ≠0} |D̂(ξ)|²|Ŝ(ξ)|². For a perfect difference set,
|Ŝ(ξ)|² = |S| − 1 = q for every ξ ≠ 0, since 1_S * 1_{−S} = q·1_0 + 1.
Also Σ_{ξ≠0}|D̂(ξ)|² = m|D| − |D|² = m²δ(1−δ). ∎

Consequences:
(a) For 0 < δ < 1 we have Var X > 0. So X is not constant, and the best
translate is strictly above the average. But the gain is small:
max X − E X ≥ E|X − EX|/2 ≥ Var X/(2·max|X − EX|) ≥ δ(1−δ)q/(2(q+1)) = Ω(1).
That is an additive O(1) gain, not a gain of order √m.
(b) For a uniformly random D of density δ, Hoeffding gives
P(|D ∩ T| ≥ (δ+ε)|T|) ≤ e^{−2ε²|T|} for each fixed T. A union bound over any
family 𝓕 of Sidon sets of size ≈ √m with log|𝓕| = o(√m) then shows that, with
high probability, no member of 𝓕 meets D in more than (δ+o(1))√m points.
Example: all affine images x ↦ ux+t (u a unit) of m^{O(1)} fixed Sidon sets,
a family of size m^{O(1)}. Hoeffding's bound also holds for the
hypergeometric case |D| = δm exactly. **So beating δ by a constant factor, even only for random D,
needs a family of e^{Ω(√m)} Sidon sets of size Θ(√m) that are not affine
images of one algebraic set.** This makes the question about the entropy of
near-maximal Sidon sets, which is exactly what is unknown (see Literature).

### Theorem 3 [proved]. g(δ) ≤ √δ for every δ ∈ (0,1].
*Proof.* Let r | m, let H ≤ Z_m have index r (|H| = m/r), and let D be a
union of j cosets of H, so δ = j/r. Let T ⊆ D be Sidon and put t_i = |T ∩ C_i|
over the j cosets. Differences of two elements in the same coset lie in
H∖{0}, and all ordered differences of T are distinct. Hence
Σ t_i(t_i−1) ≤ m/r − 1. By Cauchy–Schwarz, |T|² ≤ j·Σt_i² ≤ j(m/r + |T|),
so |T| ≤ (j + √(j² + 4jm/r))/2 = √(δm) + O(j). Take m → ∞ through the Ruzsa
moduli p(p−1) with p ≡ 1 (mod r). By Dirichlet there are infinitely many,
and r divides each of them. So g(j/r) ≤ √(j/r). For general δ pick rationals j/r ↓ δ and use
monotonicity. ∎

So **δ ≤ g(δ) ≤ √δ**. At δ = 4/9 this is 0.444 ≤ g ≤ 0.667, and by (T) the
extraction step could at best lift the constant from 2/(3√3) ≈ 0.385 to
about 1/√2 ≈ 0.707. That ceiling is above 0.385, so Theorem 3 does **not**
close the route.

### Lemma 4 [proved]. Half windows: g(δ) ≥ L·√(δ/2). It gives nothing new.
Let w = ⌊(m+1)/2⌋. Some rotation window W = [t, t+w) holds at least δw
elements of D. Shift them into [0, w) as integers. A Sidon subset (over ℤ) of
that set is Sidon in Z_m, because all pair sums lie in [0, 2w−2] ⊂ [0, m).
Monotonicity of ℓ (Lean: `ell_mono`, task t-14ab8fec83) gives
F(D) ≥ ℓ(⌈δw⌉). Combined with (T): L ≥ √c·L·√(δ(c)/2) = L·√(1/4 − 1/(16c)) < L/2,
so the inequality is vacuous. Any gain has to come from Z_m-Sidon sets that
are not integer Sidon sets of a half window.

### Where the theory stops
* I could not prove g(δ) > δ for any δ ∈ (0,1). Theorem 2 shows the proof
  has to use exponentially many non-affine Sidon sets. The natural first
  moment for random D (expected number of Sidon c√m-sets inside D) does not
  decide it: subsets of a Singer set alone give e^{H(c)√m} Sidon sets of size
  c√m (H = binary entropy in nats), and H(δ) > δ log(1/δ), so the first
  moment cannot exclude c > δ. A second-moment or container count would be
  needed.
* I could not show g(δ) = δ. The subgroup family gives only √δ. A family
  matching δ would need D whose largest Sidon subset is no bigger than its
  trace on a translated Singer set. The numerics below find nothing of the
  kind at m ≤ 133: every D tested has F(D) ≥ 1.3·δ√m.
* Note g(1) = 1 (Singer sets, and |S| ≤ √m + 1 always), so at δ = 1 we have
  g = δ = √δ, and the endpoint gives no information.

## Numerics [computed]

`maxsidon.c` is an exact branch and bound: the complete search tree, pruned
only by the valid bounds "size + remaining candidates" and "2k·|S| + k(k−1)
new differences must fit among the unused residues". Optimality certificate:
the search is exhaustive, so a rerun reproduces the value, and the node count
is logged. There is no external ILP/SAT solver in this sandbox (no pip, no
network), so there is no independent certificate. Cross-check:
`$TMPDIR/bf.py`-style brute force over all subsets on 150 random instances
with m ≤ 22 agreed every time (script reproduced in `check_small.py`).
`run.py` rechecks every reported optimal set (Sidon in Z_m and ⊆ D).

Families (`families.py`, fixed seeds), density ≈ 4/9 unless noted:
`interval` [0, 4m/9); `residues9` residues {0,1,3,7} mod 9 (9 | m);
`residues6` 0 mod 3 or 1 mod 6 (density 1/2, 6 | m); `random0..2` uniform
random; `phase_interval*` and `phase_sidon*` are the random-phase images of
[0,N) and of the first N Mian–Chowla terms, with N = round(4m/3), i.e. the
actual D of the 0.385 proof (their density varies with the phase).

Results: `results_small.csv` (m ∈ {31,36,54,57,63,73,81,91,99}) and
`results_large.csv` (m ∈ {111,117,126,133}, 75 s per instance, about 16 min in total; a
timeout row is marked TIMEOUT). Summary of F(D)/(δ√m):

Output of `python3 summarize.py results_small.csv results_large.csv`.
"residues" merges residues9 and residues6. A timeout means no exact value is
claimed for that instance.

| family | solved | timeouts | F/(δ√m) | F/√(δm) |
|---|---|---|---|---|
| interval | 13 | 0 | 1.81–2.00 | 1.20–1.34 |
| random | 39 | 0 | 1.96–2.42 | 1.30–1.60 |
| phase_interval | 22 | 4 | 1.31–3.35 | 1.08–1.51 |
| phase_sidon | 26 | 0 | 1.59–2.24 | 1.21–1.54 |
| residues | 10 | 0 | 1.60–1.88 | 1.11–1.25 |

The 4 timeouts (75 s) are dense random-phase images of intervals: m=111
(δ=0.88), 117 (0.69), 126 (0.65), 133 (0.59). Over all solved instances with
δ ≥ 0.4, the minimum of F/(δ√m) is 1.31. At exactly δ = 4/9 the minimum is
1.66 (residues9, m = 117, F = 8).

F(D)/√(δm) lies in 1.08–1.60 on every solved instance. **Closest to δ√m:** the dense
random-phase images of intervals (ratio ≈ 1.31–1.59 at density 0.63–0.68),
then unions of residue classes and intervals. All of these are structured
sets, consistent with Theorem 3's extremal family. Random D are the
*farthest* from δ√m at these sizes: they contain Sidon sets of size about
0.9–1.0·√m, nearly as large as the largest Sidon set in all of Z_m.

Worst-D local search (`minimize.py`: swap moves from the interval, the
residue-class union and a random start; each evaluation exact; this gives
only an upper bound on min F): see `minimize_small.txt` (m = 18, 27, 36, 45,
|D| = 4m/9) and `minimize_singer.txt` (m = 31, 57). For m = 18 the minimiser
is 8 elements of the subgroup 2Z_18, F = 3, which is exactly Theorem 3's
family (ratio F/(δ√m) = 1.59). The other minimisers found: m = 27, 36, 45 give
F = 5, 5, 6 (ratios 2.17, 1.88, 2.01). For the Singer moduli, m = 31 gives
|D| = 14 with F = 5 (1.99), and m = 57 gives |D| = 25 with F = 6 (1.81). At
m = 57 the minimiser is a cyclic interval of 25 consecutive residues. No
search got below 1.59·δ√m.

**Caveat on scale.** At m ≤ 133 we have √m ≤ 11.5. Additive constants (for
example F ≥ 3 always, and |S| ≤ √m + 1) shift these ratios by 10–30%, so the
table cannot separate g(4/9) = 0.444 from g(4/9) = 0.667. It does show that
no tested family gets near the averaging bound.

## Literature [unverified, from memory; no network in this sandbox]
* Singer (1938) and Bose (1942): Sidon sets of size q+1 in Z_{q²+q+1} and
  q in Z_{q²−1}. Ruzsa (1993): p−1 in Z_{p(p−1)}.
* Kohayakawa–Lee–Rödl–Samotij, "The number of Sidon sets and the maximum size
  of Sidon sets contained in a sparse random set of integers" (Random Struct.
  Alg. 2015). As I recall, the largest Sidon subset of the p-random subset
  [n]_p is Θ(n^{1/3}(log n)^{1/3}) in a middle range of p and Θ(√(pn)) for
  p ≫ n^{−1/3}·polylog. Constants are not determined, so for constant p it
  says only F = Θ(√n). That fits δ ≤ g ≤ √δ but does not pin down g. They and
  Saxton–Thomason (hypergraph containers, 2015) show the number of Sidon sets
  in [n] is 2^{Θ(√n)}, which answers a Cameron–Erdős question. The sharp
  constant in that exponent is open as far as I know, and Theorem 2(b) shows
  this is exactly the quantity the random-D question needs.
* I do not recall a paper on the worst-case Sidon subset of a dense set in
  [n] or Z_m, i.e. on g itself. A reviewer with network access should search
  "Sidon subsets of dense sets", "Sidon sets in sets of positive density"
  and "B_2 subsets of dense sets".

## Files and how to rerun
```
gcc -O2 -o maxsidon maxsidon.c
python3 check_small.py ./maxsidon                         # brute-force cross-check
python3 families.py 31 36 54 57 63 73 81 91 99 > inst_small.txt
python3 run.py ./maxsidon 60 < inst_small.txt > results_small.csv     # ~45 s
python3 families.py 111 117 126 133 > inst_large.txt
python3 run.py ./maxsidon 75 < inst_large.txt > results_large.csv     # ~16 min
for m in 18 27 36 45; do python3 minimize.py ./maxsidon $m $((4*m/9)) 300 1; done
```
