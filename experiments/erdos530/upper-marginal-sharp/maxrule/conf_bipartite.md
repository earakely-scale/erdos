# Random-side conflict repair on complete bipartite graphs: exact s*

Task t-0de1ad60df. This file computes the quantity s* of [../NOTES.md §6](../NOTES.md) (route 1 of §9) exactly on K_{a,b} with π ≡ q, for both tie rules, and finds its q ↓ 0 Poisson limit.

Labels:
- **[proved]**: a paper derivation is in this file.
- **[exact computation]**: rational arithmetic (`fractions.Fraction`), compared for equality.
- **[numerical]**: double precision, from the same formulas. Evidence, not proof.

Script: [conf_bipartite.py](conf_bipartite.py) (standard library only). The `crosscheck` stage also imports the accepted [conf_repair.py](conf_repair.py) and [maxrule_lp.py](maxrule_lp.py), which need numpy and scipy.
To rerun: `./run_conf_bipartite.sh` takes about 5 minutes on one core. It writes [logs/conf_bipartite.log](logs/conf_bipartite.log) and ends with `ALL STAGES PASSED`.

## Answer

**On complete bipartite graphs s* stays above 3/4.**
- [cited: cx-north-wren, swarm entry 40974, paper proof; not re-derived here] s* ≥ 7/9 on every K_{a,b} at every q, for both fixed-side tie rules (§5). This is the only uniform lower bound in this note.
- [numerical: the §2 grids, exact at q = 1/2 and float otherwise, with the star minima rechecked in Fractions] In every table of §2 (q = 1/2, 1/5, 1/10, 1/20, 1/50, 1/100) the minimum is not at a balanced K_{a,b} but at a star K_{1,b} with ties broken toward the small side and bq ≈ 1.0–1.37. This is scoped to those tables: it fails at q = 3/4, where K_{2,2} with ties to the a-side has s* = 79744/80905 ≈ 0.98565, below the least star value 61888/62575 ≈ 0.98902 (K_{1,2}, ties to the centre). Both values are rechecked by brute force over pairs: `conf_bipartite.py point 2 2 3/4 a --brute`, `point 1 2 3/4 a --brute` (cx-north-wren's example, review 40981).
- In the limit q ↓ 0 the star value is s₀(λ*) = 0.832451… [proved closed form, §3]. It is an exact value at one selected point, so it is an **upper bound** on the infimum of s* over all q and sizes. That it *is* the infimum is **conjectural**: the location of the minimum comes from a floating-point Poisson grid (§3), which cannot certify a lower bound for every q and size. On every finite grid tabulated here the minimum is larger and decreases toward this value as q falls (§2).
- Over the whole Poisson grid (λ_a, λ_b) ∈ [0, 8]², the minimum lies on the boundary λ_a = 0 at the same point [numerical, §3].

K_{a,b} is perfect, so (C_max) holds there anyway. A value s* < 3/4 would only have refuted the uniform form of route 1 for this particular repair; none occurs. The conjectured bipartite infimum 0.8325 is close to the lowest value the §6 hill-climbs found anywhere (0.826, C₆ with a chord). But it says nothing about other graphs: route 1 is still **unproved**.

## 1. Exact formula [proved]

Let P (size a) and Q (size b) be the parts, and take π ≡ q. For a retained set X, the maximum independent sets of G[X] are the retained part of P or of Q.
- The rule f takes the part with more retained vertices.
- On a tie it takes the tie side: P (tie rule `a`) or Q (tie rule `b`).
- Put t_P = 1 if ties go to P and 0 otherwise, and t_Q = 1 − t_P.

Fix v ∈ P. Write i₀ = |X∩P∖v|, i = |X∩P|, j = |X∩Q|, and the same with primes for X′.

1. v ∈ f(X₋ᵥ+v) iff 1+i₀ > j, or 1+i₀ = j and ties go to P. That is, **i₀ ≥ j − t_P**. Hence γ_P = P(I₀ ≥ J − t_P) with I₀ ~ Bin(a−1, q) and J ~ Bin(b, q).
2. So **v ∈ K iff i₀ ≥ j − t_P and i₀′ ≥ j′ − t_P**, whatever v's own type (x, x′) = ([v∈X], [v∈X′]).
3. Likewise, a Q-vertex w of type (y, y′) is in K iff j − y ≥ i − t_Q and j′ − y′ ≥ i′ − t_Q.
4. G[K∩R] is the complete bipartite graph between K∩R∩P and K∩R∩Q. So if both are nonempty, all of K∩R is one conflict component, and each of its vertices survives the fair coin with probability 1/2. Otherwise every vertex of K∩R is isolated and survives. Hence, for v ∈ P,

   P(v ∈ J_conf) = Σ_{(x,x′)} P(type) · E[ [v∈K] · (1 − ½·H) ],  with H = P(K∩R∩Q ≠ ∅ | i, j, i′, j′),

   where i = i₀ + x and i′ = i₀′ + x′, and the type probabilities are q², q(1−q), (1−q)q for (1,1), (1,0), (0,1).
5. Write c(j₀, i) for the condition j₀ ≥ i − t_Q. It is monotone in j₀. Let n₁₁, n₁₀, n₀₁ count the Q-vertices of the three types, so n₁₁ + n₁₀ = j and n₁₁ + n₀₁ = j′. Then K∩R∩Q ≠ ∅ iff
   - n₁₁ > 0 and c(j−1, i) ∧ c(j′−1, i′), or
   - n₁₀ > 0 and c(j−1, i) ∧ c(j′, i′), or
   - n₀₁ > 0 and c(j, i) ∧ c(j′−1, i′).

   Monotonicity leaves three cases:
   - If c(j−1, i) and c(j′−1, i′) both hold, then H = [j + j′ > 0].
   - If only c(j−1, i) and c(j′, i′) hold, then H = 1 − P(X∩Q ⊆ X′∩Q) = 1 − [j ≤ j′]·C(j′, j)/C(b, j). Given the counts, X∩Q and X′∩Q are independent uniform subsets.
   - The mirror case gives H = 1 − [j′ ≤ j]·C(j, j′)/C(b, j′).
   - In every other case H = 0. (Both one-sided cases at once would force the first case.)
6. Each condition in 5 depends on i only through i ≤ j−1+t_Q, i = j+t_Q or i > j+t_Q. So for fixed (j, j′) the sums over i₀ and i₀′ factor into binomial interval sums. `conf_core` evaluates the whole expectation with O(a + b²) terms.

A Q-vertex uses the same formula with the roles of (a, P) and (b, Q) swapped. Then P(v∈f(X)) = qγ_v and ρ = q(2−q). The two vertex classes give two lines in μ:

  L_v(μ) = μ·P(v∈f(X))/(ργ_v²) + (1−μ)·P(v∈J_conf)/(ργ_v²).

s* = max_{μ∈[0,1]} min(L_P, L_Q) is attained at μ = 0, at μ = 1, or where the lines cross. `sstar` evaluates all three exactly. This μ is the λ of §6; it is renamed here to keep λ for the Poisson parameters.

**Checks [exact computation]** (stage `crosscheck`, log lines 1–170):
- All 168 cases K_{a,b} with a + b ≤ 8, q ∈ {1/2, 1/5, 3/10} and both tie rules agree with the accepted `conf_repair.pconf` and `maxrule_lp.gammas`. The largest differences are 1.2e-15 in γ_v and 2.6e-13 in P(v∈J_conf).
- In every case the exact s* is at least `best_s`'s 201-point grid value (up to float rounding, ≤ 5e-15) and within 0.01 of it. Mostly they are equal: the optimum is μ = 0 or a grid point.
- For a + b ≤ 6, a stdlib Fraction brute force over all pairs (X, X′), straight from the §6 definitions, gives **exactly equal** γ_v and P(v∈J_conf).
- The `point --brute` stages also recheck K_{2,1}, K_{5,4} (both with ties to the small side, q = 1/5) and K_{1,6} (ties to the centre) by brute force.
- They reproduce §6's s* = 0.975 for K_{2,1} and 0.942 for K_{5,4}, as exact rationals 79/81 and 598264936169/634818530025.

## 2. Tables [exact computation at q = 1/2; numerical otherwise]

Stage `table Q AMAX STEP` prints s*(a, b, q) for a, b ∈ {1} ∪ {STEP, 2·STEP, …, AMAX}, with AMAX = 8/q, for both tie rules. The full tables are in the log. Float mode drops binomial upper tails below 1e-22, which is < 1e-19 of mass.

Stage `star Q 8/q` scans every star K_{1,b} with b ≤ 8/q and rechecks its minimum exactly in Fractions. The float and exact values agree to ≤ 2e-14.

| q | grid min s* (sizes) | at | star K_{1,b} min, all b ≤ 8/q (exact) | at b (bq) |
|---|---|---|---|---|
| 1/2 | 0.925926 = 25/27 (1..16, exact) | a=1, b=2, ties to centre | 0.925926 = 25/27 | 2 (1.0) |
| 1/5 | 0.866667 (1..40) | a=1, b=6, ties to centre | 0.866667 = 13/15 | 6 (1.2) |
| 1/10 | 0.856374 (step 2 to 80) | a=1, b=14 | 0.847325 | 13 (1.3) |
| 1/20 | 0.845502 (step 4 to 160) | a=1, b=28 | 0.840910 | 27 (1.35) |
| 1/50 | 0.839063 (step 10 to 400) | a=1, b=70 | 0.835363 | 68 (1.36) |
| 1/100 | 0.836932 (step 20 to 800) | a=1, b=140 | 0.834155 | 137 (1.37) |

With ties toward the leaves, the star has s* = 1 at every q in the scan.

Other families at q = 1/5 [numerical]:
- K_{k,k−1}, ties toward the (k−1)-side (§6's family): s* = 0.9753, 0.9623, 0.9493, 0.9424, 0.9398, 0.9397, 0.9409, 0.9429 for k = 2, …, 9. It then rises to 0.9659 at k = 20. The decrease noted in §6 bottoms out at k = 7 (bq ≈ 1.3).
- With ties toward the k-side the minimum is 0.9304, at k = 6.
- Balanced K_{k,k} reaches its minimum 0.9286 at k = 6.

§6's pivotal-displacer count is unbounded on K_{k,k−1}, but that loss is relative to γ_v, and s* stays above 0.93 on this family.

## 3. Poisson limit q ↓ 0 [formula proved; infimum numerical]

Let aq → λ_a and bq → λ_b. All binomials become independent Poisson variables:
- I₀ and I₀′ ~ Poi(λ_a);
- J and J′ ~ Poi(λ_b).

Two things simplify:
- The overlap n₁₁ is 0 with probability → 1, since its mean is jj′/b. So C(j′, j)/C(b, j) → [j = 0].
- The type (1,1) has weight q², which is negligible against the weights q of (1,0) and (0,1). Those two contribute equally, by the symmetry X ↔ X′.

Since ρ ~ 2q and P(v∈f(X)) = qγ_v, the two coefficients of L_P tend to

  α_P = 1/(2γ_P),  β_P = E₁₀/γ_P²,  where γ_P = P(I₀ ≥ J − t_P) and
  E₁₀ = E[ [I₀ ≥ J − t_P]·[I₀′ ≥ J′ − t_P]·(1 − ½·H(I₀+1, J, I₀′, J′)) ].

H is §1.5 with the overlap terms replaced by [j = 0] and [j′ = 0]. The Q side is the same with (λ_a, t_P) and (λ_b, t_Q) swapped. Then s*(λ_a, λ_b) = max_μ min(L_P, L_Q) as before.
`poisson_side` evaluates this directly, truncating the Poisson tails beyond max λ + 14√max λ + 40.

**Grid [numerical].**
- On (λ_a, λ_b) ∈ [0, 8]² with step 0.25, both tie rules: the minimum is 0.843842, at λ_a = 0, λ_b = 1.5, ties to the a-side.
- On a finer grid, λ_a ∈ [0, 0.5] step 0.01 and λ_b ∈ [1, 2] step 0.01: the minimum is 0.832924 at λ_a = 0, λ_b = 1.37.
- On λ_a ∈ [0, 0.02] step 0.001 and λ_b ∈ [1.3, 1.45] step 0.001: the minimum is 0.832490 at λ_a = 0, λ_b = 1.375.
- s* rises toward 1 as λ_a, λ_b → ∞ together; for example s*(30, 30) = 0.9952.

So the infimum sits on the boundary λ_a = 0, with ties to the small side. That λ_a = 0 is the minimiser is [numerical]. It is not proved.

**Boundary λ_a = 0, ties to the small side [proved].** Here I₀ = 0, so the centre v ∈ P is in f(X₋ᵥ+v) iff J ≤ 1, and γ_P = e^{−λ}(1+λ) with λ = λ_b.
- For v of type (1,0), so i = 1 and i′ = 0: a Q-vertex of X∖X′ would need j − 1 ≥ 1, which is impossible when J ≤ 1. A Q-vertex of X′∖X needs j ≥ 1 and j′ ≥ 1. So the conflict happens iff J = J′ = 1.
- That gives E₁₀ = e^{−2λ}((1+λ)² − λ²/2), hence

  β_P = 1 − λ²/(2(1+λ)²),  α_P = e^{λ}/(2(1+λ)).

- The Q-vertices (leaves) see no retained P-vertex in the limit, so γ_Q = 1, α_Q = 1/2 and β_Q = 1.
- If α_P ≤ β_P, the best μ is 0 and s₀(λ) = β_P. Otherwise the lines cross at μ = (1−β_P)/(α_P − β_P + 1/2), and s₀(λ) = 1 − μ/2.
- α_P increases in λ (its derivative is λe^{λ}/(2(1+λ)²)) and β_P decreases, so they cross once, at the root λ* of

  e^{λ}(1+λ) = λ² + 4λ + 2,  λ* = 1.3745933…,  s₀(λ*) = β_P(λ*) = **0.8324517…**

  On (0, λ*], s₀ = β_P is decreasing [proved]. For λ ≥ 10, 1 − β_P ≤ 1/2 and α_P ≥ e¹⁰/22 > 1000, so μ < 10⁻³ and s₀ > 0.9997 [proved].
  That s₀ ≥ s₀(λ*) on [λ*, 10] is [numerical]: a scan with step 10⁻⁴.

[numerical check] Stage `starlimit` compares this closed form with `poisson_s(0, λ, a)` on λ = 0.01, …, 4.00 (max difference 3.3e-16). It finds λ* by bisection, and the scan of s₀ on (0, 10] with step 10⁻⁴ puts the minimum at λ = 1.3746. The finite stars in §2 approach it from above: 0.8342 at q = 1/100.

## 4. Consequences for route 1

- [cited: cx-north-wren 40974, §5] For the random-side repair with the best fixed mixing weight, s* ≥ 7/9 > 3/4 on every K_{a,b} at every q, for both fixed-side tie rules, so **this family does not refute route 1's uniform s* > 3/4**.
- [numerical: §2 grids over a, b ≤ 8/q, minima rechecked exactly] At every tabulated q and size, s* ≥ 0.8341 (q = 1/100 is the lowest: 0.834154604194 at K_{1,137}, ties to the centre); [numerical, conjectural] the infimum over all q and sizes is the star limit 0.8324517…, which is proved only as an upper bound on it (an exact value at a point found by a float grid).
- In the tables of §2 the worst bipartite case is a star with ties to the centre at bq ≈ 1.37 (not at every q: see the q = 3/4 example in the Answer). The loss is the event J = J′ = 1: each copy holds the centre with one leaf retained in the *other* copy. Mixing with f(X) (μ ≈ 1/3) only helps past λ*.
- The rule class here is only the two fixed-tie rules. A maximum rule on K_{a,b} may break ties differently for different X; the minimum over all such rules is not computed here. §6's hill-climbs, over all rules on K₃₃ and K₃₄, stayed above 0.826.
- Route 1 itself (a uniform s* > 3/4 over all graphs and all maximum rules) remains **unproved**.

## 5. A uniform lower bound s* ≥ 7/9 [cited: cx-north-wren, swarm entry 40974]

cx-north-wren posted a paper proof (task thread, entry 40974) that s* ≥ 7/9 on every K_{a,b} at every q, for both fixed-side tie rules,
with the mixing weight μ = 1/3. Outline, in their notation: fix v; I counts the other retained vertices of v's part, J = |Y| the
retained opposite side; t = 1 for ties to v's part, 0 otherwise; g = P(I ≥ J − t). Then α = 1/((2 − q)g) and
β = 1 − [(1 − q)/(2 − q)]u/g², where u = P(I = J − t, I′ = J′ − t, Y′∖Y ≠ ∅) is the conflict probability. With c ≥ 1/4 bounding every
positive-index binomial point mass, u ≤ min(g², c²); the bound c = q (q ≥ 1/2) or c = 3/[8(1 − q)(1 + q/2)] (q ≤ 1/2) and an endpoint
analysis of (α + 2β)/3 in g give ≥ 7/9. This note cites the argument; it has not been re-derived or machine-checked here.
The tables are consistent with it (every tabulated s* is ≥ 0.8341 > 7/9).
