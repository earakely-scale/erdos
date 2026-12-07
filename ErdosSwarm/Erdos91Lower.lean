import ErdosSwarm.Erdos91
import ErdosSwarm.Erdos91Mono

/-!
# A trivial lower bound for the planar distinct-distance minimum

Write `g(n) = minimalDistinctDistances ℝ² n`. Fix two points `p ≠ q` of a finite planar set `A`.
Every other point `x` of `A` gives the pair `(dist x p, dist x q)` of distances of `A`, and at
most two points share a pair, because two circles with distinct centres meet in at most two
points. Hence `|A| - 2 ≤ 2 D²`, where `D` is the number of distances of `A`. Applied to an
optimal set this gives `n ≤ 2 g(n)² + 2`, so `g(n) ≥ √((n - 2) / 2)` and `g(n) → ∞`.

This is only the classical trivial lower bound; it is not progress on `erdos_91` itself.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- A finite planar set with `D` distinct distances has at most `2 D² + 2` points: the
distances to two fixed points determine every other point up to two choices. This is a
trivial lower bound for distinct distances, not progress on `erdos_91`. -/
theorem card_le_two_mul_distinctDistances_sq_add_two (A : Finset ℝ²) :
    A.card ≤ 2 * distinctDistances A ^ 2 + 2 := by
  classical
  by_cases hcard : 1 < A.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
    set S := (A.erase p).erase q with hSdef
    have hS : S.card + 2 = A.card := by
      have hqA : q ∈ A.erase p := Finset.mem_erase.mpr ⟨fun h => hpq h.symm, hq⟩
      rw [hSdef, Finset.card_erase_of_mem hqA, Finset.card_erase_of_mem hp]
      omega
    have hmem {x : ℝ²} (hx : x ∈ S) : x ∈ A ∧ x ≠ p ∧ x ≠ q := by
      simp only [hSdef, Finset.mem_erase] at hx
      exact ⟨hx.2.2, hx.2.1, hx.1⟩
    have hle : S.card ≤ 2 * (distanceSet A ×ˢ distanceSet A).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => (dist x p, dist x q))
        (fun x hx => ?_) 2 (fun d _ => ?_)
      · obtain ⟨hxA, hxp, hxq⟩ := hmem hx
        exact Finset.mem_product.mpr
          ⟨dist_mem_distanceSet hxA hp hxp, dist_mem_distanceSet hxA hq hxq⟩
      · by_contra! hthree
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hthree
        simp only [Finset.mem_filter] at hx hy hz
        have hxp : dist x p = d.1 := congrArg Prod.fst hx.2
        have hyp : dist y p = d.1 := congrArg Prod.fst hy.2
        have hzp : dist z p = d.1 := congrArg Prod.fst hz.2
        have hxq : dist x q = d.2 := congrArg Prod.snd hx.2
        have hyq : dist y q = d.2 := congrArg Prod.snd hy.2
        have hzq : dist z q = d.2 := congrArg Prod.snd hz.2
        have cases := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
          hpq hxy hxp hyp hzp hxq hyq hzq
        exact cases.elim hxz.symm hyz.symm
    rw [Finset.card_product, ← sq] at hle
    change A.card ≤ 2 * (distanceSet A).card ^ 2 + 2
    omega
  · omega

/-- Every size `n` satisfies `n ≤ 2 g(n)² + 2`, where `g(n)` is the minimum number of distinct
distances among `n` planar points; that is, `g(n) ≥ √((n - 2) / 2)`. This is a trivial lower
bound, not progress on `erdos_91`. -/
theorem le_two_mul_minimalDistinctDistances_sq_add_two (n : ℕ) :
    n ≤ 2 * minimalDistinctDistances ℝ² n ^ 2 + 2 := by
  obtain ⟨A, hAcard, hAopt⟩ := exists_isOptimal n
  rw [← hAopt, ← hAcard]
  exact card_le_two_mul_distinctDistances_sq_add_two A

/-- The minimum number of distinct distances among `n` planar points tends to infinity. This
follows from the trivial lower bound `n ≤ 2 g(n)² + 2` and is not progress on `erdos_91`. -/
theorem tendsto_minimalDistinctDistances_atTop :
    Filter.Tendsto (minimalDistinctDistances ℝ²) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b ^ 2 + 3, fun n hn => ?_⟩
  by_contra! hlt
  have h1 := le_two_mul_minimalDistinctDistances_sq_add_two n
  have h2 : minimalDistinctDistances ℝ² n ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hlt.le 2
  omega

end ErdosSwarm.Erdos91
