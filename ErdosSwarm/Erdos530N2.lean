import ErdosSwarm.Erdos530S1

/-!
# REALIZE9's `N2`: two recorded pairs carry a 9-vertex obstruction in Erdős #530

`experiments/erdos530/upper-marginal-sharp/terminal/REALIZE9.md` lists the minimal
non-h-perfect graph `N2` (graph6 `HHUKb\u`) on `Fin 9`, with the eighteen edges
`05, 06, 12, 14, 17, 18, 23, 27, 28, 34, 36, 38, 45, 47, 57, 58, 67, 68`. Its mode (b)
realizes it as an edge subset on the integer sites `(17, 11, 5, 9, 7, 1, 15, 13, 3)` with the
two sums `18, 14` and the two differences `2, 6`; mode (a) (three lengths) does not.

We check that
* at these sites every edge of `N2` has sum `18` or `14`, or difference `2` or `6`;
* the point `(2/3, 1/3, …, 1/3)` satisfies every clique inequality and every odd-hole
  inequality, with `IsHole` taken from `ErdosSwarm.Erdos530S1`;
* every independent set of `N2` has at most three vertices, while the point has total mass
  `10/3`. So the point lies outside the convex hull of the independent-set indicators, and
  `N2` is not h-perfect.
-/

namespace ErdosSwarm.Erdos530N2

open ErdosSwarm.Erdos530S1

/-- The eighteen edges of `N2`. -/
private def n2Edges : Finset (Sym2 (Fin 9)) :=
  {s(0, 5), s(0, 6), s(1, 2), s(1, 4), s(1, 7), s(1, 8), s(2, 3), s(2, 7), s(2, 8),
    s(3, 4), s(3, 6), s(3, 8), s(4, 5), s(4, 7), s(5, 7), s(5, 8), s(6, 7), s(6, 8)}

/-- No edge of `N2` is a loop. -/
private theorem n2Edges_not_diag : ∀ u : Fin 9, s(u, u) ∉ n2Edges := by decide

/-- The graph `N2` (graph6 `HHUKb\u`) on `Fin 9`, with edge set `n2Edges`. -/
def n2 : SimpleGraph (Fin 9) where
  Adj u v := s(u, v) ∈ n2Edges
  symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => n2Edges_not_diag u h⟩

/-- Adjacency in `N2` is membership in a finite edge set, hence decidable. -/
instance : DecidableRel n2.Adj := fun u v => by
  unfold n2
  infer_instance

/-- Integer sites realizing `N2` with the sums `18, 14` and the differences `2, 6`. -/
def twoPairSite : Fin 9 → ℤ := ![17, 11, 5, 9, 7, 1, 15, 13, 3]

/-- Every edge of `N2` has sum `18` or `14`, or difference `2` or `6`, at `twoPairSite`. -/
theorem n2_twoPairs (u v : Fin 9) (h : n2.Adj u v) :
    twoPairSite u + twoPairSite v ∈ ({18, 14} : Finset ℤ) ∨
    (twoPairSite u - twoPairSite v).natAbs ∈ ({2, 6} : Finset ℕ) := by
  revert u v
  decide

/-- The fractional point: two thirds at vertex `0` and one third elsewhere. -/
def n2Point : Fin 9 → ℚ := ![2 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3]

/-- Every clique of `N2` has mass at most one under `n2Point`. -/
theorem n2Point_clique (S : Finset (Fin 9)) (hS : n2.IsClique (S : Set (Fin 9))) :
    ∑ v ∈ S, n2Point v ≤ 1 := by
  revert S
  decide +kernel

/-- The point satisfies the odd-hole inequality on every odd hole of `N2`. -/
theorem n2Point_oddHole (S : Finset (Fin 9)) (hS : ErdosSwarm.Erdos530S1.IsHole n2 S)
    (hodd : Odd S.card) : ∑ v ∈ S, n2Point v ≤ ((S.card : ℚ) - 1) / 2 := by
  have bound : ∀ T : Finset (Fin 9), 4 ≤ T.card → Odd T.card →
      (∀ v ∈ T, (T.filter (n2.Adj v)).card = 2) →
      ∑ v ∈ T, n2Point v ≤ ((T.card : ℚ) - 1) / 2 := by decide +kernel
  exact bound S hS.1 hodd hS.2.1

/-- Every independent set of `N2` has at most three vertices. -/
theorem n2_alpha (S : Finset (Fin 9)) (hS : n2.IsIndepSet (S : Set (Fin 9))) :
    S.card ≤ 3 := by
  revert S
  decide +kernel

/-- The inequality `∑ y ≤ 3` holds on every independent-set indicator but fails at
`n2Point`, whose mass is `10/3`; so `n2Point` lies outside the stable-set polytope. -/
theorem n2Point_not_mem_stab : n2Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 9) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | n2.IsIndepSet (S : Set (Fin 9))}) := by
  have halfSpace : Convex ℚ {y : Fin 9 → ℚ | ∑ v, y v ≤ 3} :=
    convex_halfSpace_le
      ⟨fun x y => by simp [Finset.sum_add_distrib],
        fun a x => by simp [Finset.mul_sum]⟩ 3
  intro h
  have hle : ∑ v, n2Point v ≤ 3 := by
    refine convexHull_min ?_ halfSpace h
    rintro _ ⟨S, hS, rfl⟩
    change (∑ v : Fin 9, (if v ∈ S then (1 : ℚ) else 0)) ≤ 3
    have := n2_alpha S hS
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hval : ∑ v, n2Point v = 10 / 3 := by decide +kernel
  rw [hval] at hle
  norm_num at hle

end ErdosSwarm.Erdos530N2
