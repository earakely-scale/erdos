import ErdosSwarm.Erdos530Occupancy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# Fourth-moment occupancy bounds for Erdős problem 530

Let `T` and `Q` count unordered triples and quadruples whose points lie in a common fibre.
If `U` is the sum of the occupancy surpluses, then `3 * T^2 ≤ U * (3 * T + 4 * Q)`.
The same bound holds for the uniform averages of the three counts.
The per-cell surplus comes from `experiments/erdos530/lower-middle-energy2/full-rows/NOTES.md`.
The October 2026 sidon-palomar report illustrates the effect of a rare large fibre in
“Triple independence does not control heavy fibers”. `Erdos530ProjectionMoments` checks the
triple and quadruple collision estimates for a random linear map. `Erdos530TripleSpan`
applies them to prove the finite Sidon bound (1) from
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Occupancy

open Finset
open scoped BigOperators

variable {ι Ω : Type*}

/-- The surplus is the number of occupied cells minus the number of hits plus colliding pairs. -/
theorem sum_surplus_eq (s : Finset ι) (m : ι → ℕ) :
    ((∑ i ∈ s, surplus (m i) : ℕ) : ℤ) =
      (s.filter fun i => 0 < m i).card - ∑ i ∈ s, (m i : ℤ) + ∑ i ∈ s, ((m i).choose 2 : ℤ) := by
  simp only [Nat.cast_sum, card_filter, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [occupancy_identity (m i)]

/-- The fourth-moment bound is an equality in one cell, including an empty cell. -/
theorem three_mul_choose_three_sq (m : ℕ) :
    3 * (m.choose 3) ^ 2 = surplus m * (3 * m.choose 3 + 4 * m.choose 4) := by
  -- A point marked alongside a triple either belongs to it or completes a quadruple.
  have hcount := Nat.add_one_mul_choose_eq m 3
  rw [Nat.choose_succ_succ] at hcount
  have hmarked : 3 * m.choose 3 + 4 * m.choose 4 = m * m.choose 3 := by
    nlinarith only [hcount]
  rw [hmarked, ← mul_assoc, mul_comm (surplus m) m, ← three_mul_choose_three, sq]
  ac_rfl

/-- Triple and quadruple collisions give a lower bound on the total occupancy surplus. -/
theorem fibre_inequality (s : Finset ι) (m : ι → ℕ) :
    3 * (∑ i ∈ s, (m i).choose 3) ^ 2 ≤
      (∑ i ∈ s, surplus (m i)) * (3 * ∑ i ∈ s, (m i).choose 3 + 4 * ∑ i ∈ s, (m i).choose 4) := by
  -- Apply Cauchy–Schwarz to three times each triple count to keep all factors integral.
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => 3 * (m i).choose 3)
    (f := fun i => 3 * surplus (m i)) (g := fun i => 3 * (m i).choose 3 + 4 * (m i).choose 4)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun i _ => by
      nlinarith only [Nat.mul_le_mul_left 3 (three_mul_choose_three_sq (m i)).le])
  simp only [sum_add_distrib, ← mul_sum] at hcs
  nlinarith only [hcs]

/-- Pool a finite family of profiles by taking the product of samples and cells. -/
theorem fibre_inequality_sum (W : Finset Ω) (s : Finset ι) (m : Ω → ι → ℕ) :
    3 * (∑ w ∈ W, ∑ i ∈ s, (m w i).choose 3) ^ 2 ≤
      (∑ w ∈ W, ∑ i ∈ s, surplus (m w i)) *
        (3 * ∑ w ∈ W, ∑ i ∈ s, (m w i).choose 3 + 4 * ∑ w ∈ W, ∑ i ∈ s, (m w i).choose 4) := by
  simpa only [sum_product] using fibre_inequality (W ×ˢ s) (fun wi => m wi.1 wi.2)

/-- Fourth-moment occupancy bound for the uniform average over a finite family of profiles. -/
theorem fibre_inequality_avg (W : Finset Ω) (hW : W.Nonempty) (s : Finset ι) (m : Ω → ι → ℕ) :
    3 * ((∑ w ∈ W, ∑ i ∈ s, ((m w i).choose 3 : ℝ)) / W.card) ^ 2 ≤
      ((∑ w ∈ W, ∑ i ∈ s, (surplus (m w i) : ℝ)) / W.card) *
        (3 * ((∑ w ∈ W, ∑ i ∈ s, ((m w i).choose 3 : ℝ)) / W.card) +
         4 * ((∑ w ∈ W, ∑ i ∈ s, ((m w i).choose 4 : ℝ)) / W.card)) := by
  simp only [div_pow, ← mul_div_assoc, ← add_div]
  rw [div_mul_eq_mul_div, div_div, ← sq]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos (Nat.cast_pos.mpr hW.card_pos))).mpr
  exact_mod_cast fibre_inequality_sum W s m

end ErdosSwarm.Erdos530Occupancy
