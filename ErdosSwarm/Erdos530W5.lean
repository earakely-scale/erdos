import ErdosSwarm.Erdos530S1

/-!
# The five-wheel is a sharp example for TWO_LENGTHS in Erdős #530

`experiments/erdos530/upper-marginal-sharp/terminal/TWO_LENGTHS.md` proves that a graph on
integer sites whose edges use at most two lengths is h-perfect, and names the five-wheel
`W₅` as the sharp example with three lengths. Here `W₅` has vertex set `Fin 6`, hub `2`
and rim cycle `0 – 1 – 4 – 5 – 3 – 0`.

We check that
* on the sites `0, …, 5` every edge of `W₅` has length one, two or three;
* on the sites `(5, 4, 3, 2, 6, 1)` every edge of `W₅` comes from one of two recorded pairs,
  that is its sum is `7` or `9` or its difference is `1` or `2` (the realization `M3` in
  `terminal/realize.log`, relabelled);
* the point with every coordinate `1/3` satisfies every clique inequality and every
  odd-hole inequality, with `IsHole` taken from `ErdosSwarm.Erdos530S1`;
* the wheel inequality, with weight two at the hub and one on the rim, bounds every
  independent set by two, while the point has weight `7/3`. So the point lies outside the
  convex hull of the independent-set indicators, and `W₅` is not h-perfect.
-/

namespace ErdosSwarm.Erdos530W5

open ErdosSwarm.Erdos530S1

/-- The position of each vertex on the rim cycle `0 – 1 – 4 – 5 – 3`. The hub `2` gets an
unused value, since its adjacency does not read the rim position. -/
private def rimPos : Fin 6 → Fin 5 := ![0, 1, 0, 4, 2, 3]

/-- The five-wheel with hub `2` and rim cycle `0 – 1 – 4 – 5 – 3 – 0`. -/
def w5 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u = 2 ∨ v = 2 ∨ (SimpleGraph.cycleGraph 5).Adj (rimPos u) (rimPos v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the five-wheel is decidable from the hub test and the rim positions. -/
instance : DecidableRel w5.Adj := fun _ _ => by
  unfold w5
  infer_instance

/-- On the sites `0, …, 5` every edge of the five-wheel has length one, two or three. -/
theorem w5_lengths (u v : Fin 6) (h : w5.Adj u v) :
    ((u : ℤ) - v).natAbs ∈ ({1, 2, 3} : Finset ℕ) := by
  revert u v
  decide +kernel

/-- Integer sites realizing the five-wheel with two recorded pairs: sums `7, 9` and
differences `1, 2`. -/
def twoPairSite : Fin 6 → ℤ := ![5, 4, 3, 2, 6, 1]

/-- Every edge of the five-wheel has sum `7` or `9`, or difference `1` or `2`, at the sites
`twoPairSite`. -/
theorem w5_twoPair (u v : Fin 6) (h : w5.Adj u v) :
    (twoPairSite u + twoPairSite v = 7 ∨ twoPairSite u + twoPairSite v = 9) ∨
    ((twoPairSite u - twoPairSite v).natAbs = 1 ∨ (twoPairSite u - twoPairSite v).natAbs = 2) := by
  revert u v
  decide +kernel

/-- The point with every coordinate equal to one third. -/
def w5Point : Fin 6 → ℚ := fun _ => 1 / 3

/-- Every clique of the five-wheel has at most three vertices, so mass at most one. -/
theorem w5Point_clique (S : Finset (Fin 6)) (hS : w5.IsClique (S : Set (Fin 6))) :
    ∑ v ∈ S, w5Point v ≤ 1 := by
  revert S
  decide +kernel

/-- The point satisfies the odd-hole inequality on every hole. The only hole is the rim,
with mass `5/3 ≤ 2`. -/
theorem w5Point_oddHole (S : Finset (Fin 6)) (hS : IsHole w5 S)
    (hodd : Odd S.card) : ∑ v ∈ S, w5Point v ≤ ((S.card : ℚ) - 1) / 2 := by
  have bound : ∀ T : Finset (Fin 6), 4 ≤ T.card → Odd T.card →
      (∀ v ∈ T, (T.filter (w5.Adj v)).card = 2) →
      ∑ v ∈ T, w5Point v ≤ ((T.card : ℚ) - 1) / 2 := by decide +kernel
  exact bound S hS.1 hodd hS.2.1

/-- The wheel inequality: weight two at the hub and one on the rim bounds every independent
set by two. -/
theorem w5_wheel (S : Finset (Fin 6)) (hS : w5.IsIndepSet (S : Set (Fin 6))) :
    ∑ v ∈ S, (if v = 2 then (2 : ℚ) else 1) ≤ 2 := by
  revert S
  decide +kernel

/-- The wheel inequality separates the point from the convex hull of independent-set
indicators, since the point has weight `7/3`. -/
theorem w5Point_not_mem_stab : w5Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 6) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | w5.IsIndepSet (S : Set (Fin 6))}) := by
  let c : Fin 6 → ℚ := fun v => if v = 2 then 2 else 1
  have halfSpace : Convex ℚ {y : Fin 6 → ℚ | ∑ v, c v * y v ≤ 2} :=
    convex_halfSpace_le
      ⟨fun x y => by simp [mul_add, Finset.sum_add_distrib],
        fun a x => by simp [Finset.mul_sum, mul_left_comm]⟩ 2
  intro h
  have hle : ∑ v, c v * w5Point v ≤ 2 := by
    refine convexHull_min ?_ halfSpace h
    rintro _ ⟨S, hS, rfl⟩
    change (∑ v : Fin 6, c v * (if v ∈ S then (1 : ℚ) else 0)) ≤ 2
    simpa [mul_ite, Finset.sum_ite_mem] using w5_wheel S hS
  have hval : ∑ v, c v * w5Point v = 7 / 3 := by decide +kernel
  rw [hval] at hle
  norm_num at hle

end ErdosSwarm.Erdos530W5
