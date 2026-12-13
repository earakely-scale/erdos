import ErdosSwarm.Erdos1085Lenz
import FormalConjectures.ErdosProblems.«661»

/-!
# Erdős Problem 661: Lenz's configuration in `ℝ⁴`

FC's `erdos_661.variants.lenz` says that for every `n` there are disjoint `n`-point sets
`A, B ⊆ ℝ⁴` with `dist x y = 1` for all `x ∈ A`, `y ∈ B`. We reuse Lenz's points from
`Erdos1085Lenz` with `p = 2` circles and `2n` points. The point `pt 4 2 (2n) k` lies on the circle
of radius `1/√2` in the coordinate plane `(e₀, e₁)` for even `k`, and on the one in `(e₂, e₃)` for
odd `k`.

* `lenzA n` is the even-indexed points and `lenzB n` the odd-indexed ones. Points on different
  circles are exactly `1` apart (`Erdos1085.dist_pt_of_mod_ne`).
* The `2n` points are distinct (`Erdos1085.pt_injOn`), so `#A = #B = n` and `A`, `B` are disjoint.
* So the only cross distance is `1`: `crossDistanceSet (lenzA n) (lenzB n) = {1}` for `n ≥ 1`,
  and `minimalCrossDistances ℝ⁴ n = 1` for `n ≥ 1` (`minimalCrossDistances_eq_one`).
-/

namespace ErdosSwarm.Erdos661

open Finset _root_.Erdos661
open ErdosSwarm.Erdos1085 (pt pt_injOn dist_pt_of_mod_ne)

noncomputable section

/-- Lenz's point `k` among `2n` points of `ℝ⁴` on two circles. -/
abbrev P (n k : ℕ) : EuclideanSpace ℝ (Fin 4) := pt 4 2 (2 * n) k

/-- The even-indexed points: `n` points on the circle in the plane `(e₀, e₁)`. -/
def lenzA (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 4)) := (range n).image fun i => P n (2 * i)

/-- The odd-indexed points: `n` points on the circle in the plane `(e₂, e₃)`. -/
def lenzB (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  (range n).image fun i => P n (2 * i + 1)

theorem P_inj {n k k' : ℕ} (hk : k < 2 * n) (hk' : k' < 2 * n) (h : P n k = P n k') :
    k = k' :=
  pt_injOn (by norm_num) (by norm_num) (by simpa using hk) (by simpa using hk') h

theorem card_lenzA (n : ℕ) : #(lenzA n) = n := by
  rw [lenzA, card_image_of_injOn, card_range]
  intro i hi j hj h
  rw [coe_range, Set.mem_Iio] at hi hj
  have := P_inj (n := n) (by omega) (by omega) h
  omega

theorem card_lenzB (n : ℕ) : #(lenzB n) = n := by
  rw [lenzB, card_image_of_injOn, card_range]
  intro i hi j hj h
  rw [coe_range, Set.mem_Iio] at hi hj
  have := P_inj (n := n) (by omega) (by omega) h
  omega

theorem disjoint_lenzA_lenzB (n : ℕ) : Disjoint (lenzA n) (lenzB n) := by
  rw [Finset.disjoint_left]
  intro x hx hxB
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  obtain ⟨j, hj, h⟩ := mem_image.1 hxB
  rw [mem_range] at hi hj
  have := P_inj (n := n) (by omega) (by omega) h
  omega

theorem dist_lenzA_lenzB {n : ℕ} {x y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ lenzA n)
    (hy : y ∈ lenzB n) : dist x y = 1 := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact dist_pt_of_mod_ne (by norm_num) (by norm_num) (by omega)

/-- FC's `erdos_661.variants.lenz`. -/
theorem lenz (n : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1 :=
  ⟨lenzA n, lenzB n, card_lenzA n, card_lenzB n, disjoint_lenzA_lenzB n,
    fun _ hx _ hy => dist_lenzA_lenzB hx hy⟩

/-- Two nonempty sets have a nonempty set of cross distances. -/
theorem crossDistanceSet_nonempty {X : Type*} [MetricSpace X] {A B : Finset X}
    (hA : A.Nonempty) (hB : B.Nonempty) : (crossDistanceSet A B).Nonempty :=
  (hA.product hB).image _

theorem crossDistanceSet_lenz {n : ℕ} (hn : 0 < n) :
    crossDistanceSet (lenzA n) (lenzB n) = {1} := by
  have hne : (lenzA n).Nonempty := by rw [← card_pos, card_lenzA]; exact hn
  have hne' : (lenzB n).Nonempty := by rw [← card_pos, card_lenzB]; exact hn
  refine eq_singleton_iff_unique_mem.2 ⟨?_, fun d hd => ?_⟩
  · obtain ⟨d, hd⟩ := crossDistanceSet_nonempty hne hne'
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hd
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    rw [← dist_lenzA_lenzB hx hy]
    exact hd
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hd
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    exact dist_lenzA_lenzB hx hy

/-- In `ℝ⁴` the minimum number of cross distances is `1` for every `n ≥ 1`. -/
theorem minimalCrossDistances_eq_one {n : ℕ} (hn : 0 < n) :
    minimalCrossDistances (EuclideanSpace ℝ (Fin 4)) n = 1 := by
  have h1 : 1 ∈ {m : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧
      Disjoint A B ∧ #(crossDistanceSet A B) = m} :=
    ⟨lenzA n, lenzB n, card_lenzA n, card_lenzB n, disjoint_lenzA_lenzB n,
      by rw [crossDistanceSet_lenz hn, card_singleton]⟩
  apply le_antisymm
  · exact Nat.sInf_le h1
  · refine le_csInf ⟨1, h1⟩ ?_
    rintro m ⟨A, B, hA, hB, -, rfl⟩
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← not_nonempty_iff_eq_empty, not_not]
    exact crossDistanceSet_nonempty (by rw [← card_pos, hA]; exact hn)
      (by rw [← card_pos, hB]; exact hn)

end

end ErdosSwarm.Erdos661
