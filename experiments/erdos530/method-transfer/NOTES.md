# Which other open Erdős problems could the #530 machinery settle?

Task t-bd4cdd406a. This is a survey with no new theorems. Each statement below is labelled:

* **[paper]**: a short argument given here in full;
* **[computed]**: a constant checked by [check.py](check.py) (standard library only, about 1 s, prints `ALL PASS`);
* **[recalled]**: literature recalled from memory and not re-read offline. A reviewer should verify these.

**Sources for the problem statements.** erdosproblems.com is unreachable from our sandbox. Each problem statement
below is therefore copied from the Formal Conjectures file pinned in `lake-manifest.json`
(`google-deepmind/formal-conjectures` at `d0fda09`, `FormalConjectures/ErdosProblems/<n>.lean`). Each of those
files cites `https://www.erdosproblems.com/<n>`, and that page is the one to check the statement against.

## Bottom line

No open problem on the site is likely to be **settled** by containers, random thinning and squared marginals.
The method makes three demands that together single out #530. An upper construction must be allowed, so the
problem must take a minimum over hosts. The answer must be sublinear in N. And the conflicts must become pairwise
after seeding. Of the min–max problems scanned, only the B_h analogue of #530 meets all three, and that analogue
has no page of its own. Ranked by the chance of a new bound:

| Rank | Problem | Known | What the method could give | Main obstacle |
|---:|---|---|---|---|
| 1 | B_h analogue of [**#530**](https://www.erdosproblems.com/530), with interval constant from [**#241**](https://www.erdosproblems.com/241) | 0.3585 ≤ ℓ₃(N)/N^{1/3} ≤ 1.5155 | an upper constant for ℓ_h below the interval bound; floor 0.6866 (h = 3) | conflicts stay hyperedges after seeding; the naive transfer is provably false |
| 2 | [**#772**](https://www.erdosproblems.com/772), H_k(n) | ≍ n^{2/3} (solved) | constants and k-dependence only | random admissible hosts give only n^{5/6} (k = 4); must thin Erdős's structured host |
| 3 | [**#789**](https://www.erdosproblems.com/789), h(n) | √(n log log n / log n) ≪ h(n) ≪ √n | at most Straus's constant | the open gap is the lower bound; relations have unbounded rank |
| 4 | [**#757**](https://www.erdosproblems.com/757), Gyárfás–Lehel | 1/2 < sup c < 3/5 | nothing: thinning provably cannot lower a linear ratio | linear regime (Fact A) |

Problems screened out, with reasons, are listed in §6.

## 0. The machinery and what it needs

The √(2/3) proof ([upper-push](../upper-push/NOTES.md), Lean S0–S5) has four parts:

1. **Containers** (Phal–Gemini; [upper-sidon-deletion](../upper-sidon-deletion/NOTES.md)). Every Sidon set of size
   about k√M in [M] lies in one of exp(o(√M)) pairs, each with an o(√M) record and a terminal graph on O(√M) sites.
2. **Random thinning.** The host is a Bernoulli(q) subset of [1, ⌊N/q⌋]. Bounded differences and a union bound
   over the containers finish the argument.
3. **Squared marginals** (Lemma 1 there). For any independent set chosen from G_q,
   Σ w_v p_v² ≤ d(q) α_w(G), where d(q) = q(2+q³)/3 ~ 2q/3. This is a **graph** statement: it rests on the
   vertex-cover witness of size at most 2τ.
4. **Distance packing and the weighted sliding window** (Lemma 2). After a seed S is fixed, a vertex's weight counts
   distances into A₀. Cross incidences have multiplicity at most two because S is Sidon. So (Σ p_v)² ≤ d(q)·M·(1+o(1)).

From these, a problem "every N-set A has a P-subset of size f(N)" is a candidate only if:

* **(P1) min–max form.** Hosts are free, or at least closed under taking subsets, so that a thinned host is still admissible.
* **(P2) sublinear answer.** See Fact A.
* **(P3) pairwise conflicts after seeding.** Lemma 1 needs a graph.
* **(P4) an L²-type packing with a fractional (weighted) version.** This is what turns marginals into a bound.

**Fact A [paper]: thinning cannot lower a linear ratio.** Let I be a maximum independent set of G. Then I ∩ V_q is
independent in G_q, so E α(G_q) ≥ q α(G) while E|V_q| = q|V|. Bounded differences make both concentrate. A thinned
host therefore never has a smaller Sidon/P-ratio α/|V| than the host it came from. When α ≍ √|V| the same bound
gives only α(G_q) ≳ √q·(α(G)/√|V|)·√|V_q|, which is no obstruction. This is why #530's √N regime gains and a
linear regime cannot.

**Fact B [paper, computed]: floor for thinned intervals.** For a B_h template T mod v with |T| ~ v^{1/h} (Singer
for h = 2, Bose–Chowla in general), sections of T are B_h. Reduction mod v preserves equalities of h-sums, and a
section has one site per residue. With v ~ M/L, the translate average of [upper-hosts, Prop. 3](../upper-hosts/NOTES.md)
shows that a Bernoulli(q) subset of [M] has, with high probability, a B_h subset of size at least (F_h(q) − o(1))·N^{1/h}, where
F_h(q) = max_L (1−(1−q)^L)/(Lq)^{1/h}. The q → 0 limits are

| h | F_h(0) = sup_x (1−e^{−x})/x^{1/h} | lower constant c_h ([bh](../bh/NOTES.md)) |
|---:|---:|---:|
| 2 | 0.638173 | 0.384900 |
| 3 | 0.686628 | 0.358512 |
| 4 | 0.730646 | 0.359946 |
| 5 | 0.764770 | 0.366447 |

F_h(q) decreases to F_h(0) as q → 0. check.py verifies F_h(q) > F_h(0) at q = k/1000 for h ≤ 5. So no upper bound
obtained by Bernoulli thinning of an interval can go below F_h(0). For h = 2 the method sits at √(2/3) ≈ 0.8165,
between 0.6382 and 1. check.py also reproduces the h = 2 rows F_2(1/2) = 3/4 and F_2(1/100) = 0.639777 of upper-hosts.

## 1. B_h analogue of #530 (interval constant from #241)

**Problem.** Let ℓ_h(N) be the least, over N-element sets of reals, of the largest B_h subset (h-fold sums with
repetition distinguish multisets). The site's **#530** asks for ℓ₂ only. The B_h version is the natural
generalisation, but it has no page of its own. The interval benchmark is **#241**. FC states it as: "Let f(N) be
the maximum size of A ⊆ {1,…,N} such that the sums a+b+c with a,b,c ∈ A are all distinct (aside from the trivial
coincidences). Is it true that f(N) ~ N^{1/3}?" FC's `generalization` variant covers B_r for all r ≥ 2 and is
"known only for r = 2".

**Known.** The swarm proved ℓ_h(N) ≥ (c_h − o(1))N^{1/h}, with c₃ = 0.358512 ([bh](../bh/NOTES.md)). From above,
ℓ₃(N) ≤ f₃(N). Green [Gr01] gives (7/2)^{1/3} = 1.518294. Combined with White's μ₂² ≥ 0.574636066 [Wh24], Green's
argument gives (2/μ₂²)^{1/3} = 1.515464 (both as quoted in FC #241) [computed]. To our knowledge no upper bound for
ℓ₃ beats the interval [recalled].

**What the method would give.** It would give an upper constant for ℓ_h that is strictly below the B_h interval
bound, the analogue of 1 → √(2/3) for h = 2. A thinned interval cannot certify anything below F₃(0) = 0.6866 (Fact B),
so the room for h = 3 is (0.6866, 1.5155). No credible single number is available, because the h = 2 constant came
from the exact interplay of Lemma 1 with the difference packing. That interplay has no analogue yet (see the next
paragraph).

**Main obstacle [paper, computed]: (P3) and (P4) fail as stated.** After seeding, a Sidon conflict involves one
outsider and seed differences, which gives a graph. A B_h conflict x₁+…+x_h = y₁+…+y_h can keep two or more free
outsiders, so it stays a hyperedge. Lemma 1's 2τ witness has no linear analogue for rank ≥ 3: τ-critical r-graphs can
have far more than rτ vertices [recalled]. The naive transfer is in fact **false**. Integrating the threshold
inequality (4) of upper-push against h(h−1)u^{h−2} gives Σ w p^h ≤ (2/(h+1)) q^{h−1} α_w as q → 0. For h = 2 this is
d(q)/q → 2/3, and check.py verifies 2/(h+1) exactly for h ≤ 8. Feed this into an h-fold sum count with AM–GM:
Π s ≤ (1/h)Σ s^h. The result would be E α ≤ C_h q^{(h−2)/h} N^{1/h}, with C_h = (2h·h!/(h+1))^{1/h}. For h ≥ 3 that
tends to 0 and falls below the floor F_h(q). check.py finds 0.6552 < 0.6903 at q = 2⁻⁵ for h = 3. The constant C_h is generous: for h = 2
the chain gives √(8/3) ≈ 1.633, twice √(2/3), because it does not use the difference packing. What fails for h ≥ 3
is the factor q^{(h−2)/h}, not the constant. So for h ≥ 3 the
weights must count (h−1)-tuples drawn from the container. Then α_w is no longer bounded by a packing count, because
cross terms with two or more outsiders are uncontrolled. A B_h container lemma with a rank-reduction step is the
missing piece. Counting B_h sets with containers is known (Dellamonica–Kohayakawa–Lee–Rödl–Samotij) [recalled], but
the terminal-graph step is not.

## 2. #772: Sidon subsets of sets with bounded representation function

**Problem (FC #772).** "Let k ≥ 1 and H_k(n) be the maximal r such that if A ⊂ ℕ has |A| = n and
‖1_A∗1_A‖_∞ ≤ k then A contains a Sidon set of size at least r. Is it true that H_k(n)/n^{1/2} → ∞?" Part ii asks for
H_k(n) > n^{1/2+c}. FC marks both parts **solved**: H_k(n) ≫_k n^{2/3} (Alon–Erdős [AlEr85]) and
H_k(n) ≪ n^{2/3} for k ≥ 4 with an absolute constant (Erdős [Er84d]). Nothing about the order is open. The constants
and their dependence on k are not asked on the page.

**Fit.** (P1) holds, since the class is closed under subsets. (P2) holds: the regime is n^{2/3}. (P3) holds: the
conflicts are Sidon conflicts, pairwise after seeding.

**What random hosts give [paper, computed].** Intervals are not admissible, because 1_A∗1_A is of order |A| there. So take a
sparse random host R ⊂ [M] with p = M^{−a} and delete one point from each sum with more than k ordered
representations. For r = ⌊k/2⌋+1, such sums number about M(Mp²)^r, and the deletions are o(N) = o(pM) once
a > r/(2r−1). In the KLRS plateau M^{−2/3} ≪ p ≪ M^{−1/3}, the largest Sidon subset of R is M^{1/3+o(1)}
[recalled: Kohayakawa–Lee–Rödl–Samotij, RSA 2015]. In terms of N = M^{1−a}, this is n^{(2r−1)/(3(r−1))+ε} for every
ε > 0. That is n^{5/6} for k = 4, n^{3/4} for k = 8, and it tends to n^{2/3} only as k → ∞ [computed]. Random
admissible hosts therefore lose to Erdős's structured host for every fixed k.

**Obstacle.** Any gain must come from thinning Erdős's construction itself. It is then a constant factor on a
problem whose order is already settled. We could not reconstruct that construction offline, so we give no constant.

## 3. #789: subsets whose subset-sum coincidences preserve cardinality

**Problem (FC #789).** "Let h(n) be maximal such that if A ⊆ ℤ with |A| = n then there is B ⊆ A with |B| ≥ h(n)
such that if a₁+⋯+a_r = b₁+⋯+b_s with a_i, b_i ∈ B then r = s. Estimate h(n)." Known: h(n) ≪ √n (Straus [Str66]) and
h(n) ≫ √(n log log n / log n) (Korsky [Ko26], improving (n log n)^{1/3} of Erdős and Choi).

**Fit.** (P1) and (P2) hold: this is a √n-scale min–max problem. (P3) and (P4) fail. The relations have unbounded
rank r + s, so no container lemma applies. Within an interval (X, X+Y], only relations with r ≥ X/Y can hold, which is
the opposite of the bounded-rank Sidon situation.

**What the method could give.** At most a better constant in Straus's upper bound. The open part, whether
h(n) ≍ √n, is the log factor in the **lower** bound, and an upper construction cannot touch it.

## 4. #757: Sidon subsets of Gyárfás–Lehel sets

**Problem (FC #757).** c is admissible if every finite A ⊂ ℝ in which every four-element subset determines at least
five distinct positive differences has a Sidon subset of size at least c|A|. Determine the supremum of the admissible c.
Known: 1/2 < sup < 3/5 [GyLe95].

**Fit.** (P1) holds: the difference condition is inherited by subsets. (P3) holds. (P2) fails: the answer is linear.

**What the method gives [paper]: nothing.** By Fact A, a thinned admissible host has Sidon ratio at least that of
the host. So no thinning of the 3/5 construction, or of any other host, can lower 3/5. Lemma 1 with unit weights and
Cauchy–Schwarz gives only E α(G_q) ≤ √(|V| d(q) α(G)) ≈ qn·√(2c/(3q)), which exceeds qn for small q. Progress here
needs a structural host, not a random one.

## 5. Notes on ranking

Rank 1 is the only candidate that meets (P1)–(P2) with Sidon-like arithmetic and an interval benchmark. It also has
both a nontrivial floor (Fact B) and a target (#241's 1.5155). Its blocker is precise: a rank-reduction (terminal
graph) step for B_h containers together with a weighted h-fold packing with controlled cross terms. If those hold,
the result would be the first upper bound for ℓ_h below the interval bound.

## 6. Screened out

| Problem (FC statement) | Why the machinery does not apply |
|---|---|
| **#787** g(n): every n-set of reals has B with b₁+b₂ ∉ A for distinct b_i; (log n)^{1+c} ≪ g(n) ≪ exp(O(√log n)) (Sanders, Beker; Ruzsa) | polylog regime. The forbidden relation involves the host A itself, so thinning the host also deletes constraints |
| **#790** l(n): sum-free in the sense a₁ ≠ a₂+⋯+a_r (distinct); √(n log n / log log n) ≪ l(n) ≪ n/log n (CKS) | unbounded rank. Thinned intervals are useless: B ⊆ (M/2, M] has no solutions, so the ratio is linear. Hard hosts are multiplicative |
| **#963** f(n): largest dissociated subset of any n reals; log scale, asks whether f(n) ≥ ⌊log₂ n⌋ | logarithmic regime with an additive question. Thinning enlarges the range and adds log₂(1/q) |
| **#773 / #1206**: largest Sidon subset of {1², …, N²} / {1³, …, N³} | fixed deterministic host, so P1 fails. Containers bound random hosts; by KLRS a random set of the squares' density has Sidon subsets N^{2/3+o(1)} [recalled], which suggests "no" to #773's N^{1−o(1)}. Squares are not random, though (many a²+b² = c²+d²), and making this rigorous needs a supersaturation count for the specific host |
| **#840** quasi-Sidon (2/√3 ≤ c ≤ 1.863…, Pikhurko); **#864** A ⊆ [N] with at most one n having more than one representation n = a+b (a ≤ b): is \|A\| ≤ (1+o(1))(2/√3)√N? | maxima in [N], not min–max, so no thinning. The packing engine is difference-based, while these allow many repeated differences (quasi-Sidon) or are sum-based |
| **#792** f(n): largest sum-free subset of any n integers. f(n) = n/3 + o(n) is known (upper side by Eberhard–Green–Manners, structured hosts); the open part is the order of the excess f(n) − n/3 | linear regime (P2 fails). By Fact A a thinned host keeps the leading ratio 1/3. The open question is a lower-order term, far finer than the constant-factor precision of squared marginals |
| **#1088** distinct-distance subsets in ℝ^d | regime d → ∞ with n fixed, so none of the parts apply |

## Reproduce

```
python3 check.py      # ALL PASS (26 checks); about 1 s; standard library only
```
