import ErdosSwarm.Erdos530S1

/-!
# REALIZE's `M1`: one sum and two differences carry an obstruction in Erdős #530

`experiments/erdos530/upper-marginal-sharp/terminal/REALIZE.md` lists the minimal
non-h-perfect graph `M1` (graph6 `ELpw`) on `Fin 6`, with the nine edges
`03, 04, 12, 14, 15, 23, 25, 35, 45`. Its mode `b_s1` realizes it on the integer sites
`(6, 5, 3, 1, 4, 2)` with one recorded sum `7` and the differences `1` and `2`.
TWO_SUMS says that two recorded pairs can carry an obstruction only if the labelling uses
both differences and at least one sum; `M1` shows that one sum is already enough.

We check that
* at the sites `(6, 5, 3, 1, 4, 2)` every edge of `M1` has sum `7` or difference `1` or `2`;
* the point `(2/3, 1/3, 1/3, 1/3, 1/3, 1/3)` satisfies every clique inequality and every
  odd-hole inequality, with `IsHole` taken from `ErdosSwarm.Erdos530S1`;
* every independent set of `M1` has at most two vertices, while the point has total mass
  `7/3`. So the point lies outside the convex hull of the independent-set indicators, and
  `M1` is not h-perfect.
-/

namespace ErdosSwarm.Erdos530M1

open ErdosSwarm.Erdos530S1

/-- The nine edges of `M1`. -/
private def m1Edges : Finset (Sym2 (Fin 6)) :=
  {s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(1, 5), s(2, 3), s(2, 5), s(3, 5), s(4, 5)}

/-- No edge of `M1` is a loop. -/
private theorem m1Edges_not_diag : ∀ u : Fin 6, s(u, u) ∉ m1Edges := by decide

/-- The graph `M1` (graph6 `ELpw`) on `Fin 6`, with edge set `m1Edges`. -/
def m1 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) ∈ m1Edges
  symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => m1Edges_not_diag u h⟩

/-- Adjacency in `M1` is membership in a finite edge set, hence decidable. -/
instance : DecidableRel m1.Adj := fun u v => by
  unfold m1
  infer_instance

/-- Integer sites realizing `M1` with the one sum `7` and the differences `1` and `2`. -/
def oneSumSite : Fin 6 → ℤ := ![6, 5, 3, 1, 4, 2]

/-- Every edge of `M1` has sum `7`, or difference `1` or `2`, at the sites `oneSumSite`. -/
theorem m1_oneSum (u v : Fin 6) (h : m1.Adj u v) :
    oneSumSite u + oneSumSite v = 7 ∨
    (oneSumSite u - oneSumSite v).natAbs ∈ ({1, 2} : Finset ℕ) := by
  revert u v
  decide +kernel

/-- The fractional point: two thirds at vertex `0` and one third elsewhere. -/
def m1Point : Fin 6 → ℚ := ![2 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3]

/-- Every clique of `M1` has mass at most one under `m1Point`. -/
theorem m1Point_clique (S : Finset (Fin 6)) (hS : m1.IsClique (S : Set (Fin 6))) :
    ∑ v ∈ S, m1Point v ≤ 1 := by
  revert S
  decide +kernel

/-- The point satisfies the odd-hole inequality on every odd hole of `M1`. -/
theorem m1Point_oddHole (S : Finset (Fin 6)) (hS : IsHole m1 S)
    (hodd : Odd S.card) : ∑ v ∈ S, m1Point v ≤ ((S.card : ℚ) - 1) / 2 := by
  have bound : ∀ T : Finset (Fin 6), 4 ≤ T.card → Odd T.card →
      (∀ v ∈ T, (T.filter (m1.Adj v)).card = 2) →
      ∑ v ∈ T, m1Point v ≤ ((T.card : ℚ) - 1) / 2 := by decide +kernel
  exact bound S hS.1 hodd hS.2.1

/-- Every independent set of `M1` has at most two vertices. -/
theorem m1_alpha (S : Finset (Fin 6)) (hS : m1.IsIndepSet (S : Set (Fin 6))) :
    S.card ≤ 2 := by
  revert S
  decide +kernel

/-- The inequality `∑ y ≤ 2` holds on every independent-set indicator but fails at
`m1Point`, whose mass is `7/3`; so `m1Point` lies outside the stable-set polytope. -/
theorem m1Point_not_mem_stab : m1Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 6) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | m1.IsIndepSet (S : Set (Fin 6))}) := by
  have halfSpace : Convex ℚ {y : Fin 6 → ℚ | ∑ v, y v ≤ 2} :=
    convex_halfSpace_le
      ⟨fun x y => by simp [Finset.sum_add_distrib],
        fun a x => by simp [Finset.mul_sum]⟩ 2
  intro h
  have hle : ∑ v, m1Point v ≤ 2 := by
    refine convexHull_min ?_ halfSpace h
    rintro _ ⟨S, hS, rfl⟩
    change (∑ v : Fin 6, (if v ∈ S then (1 : ℚ) else 0)) ≤ 2
    have := m1_alpha S hS
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hval : ∑ v, m1Point v = 7 / 3 := by decide +kernel
  rw [hval] at hle
  norm_num at hle

end ErdosSwarm.Erdos530M1
