import ErdosSwarm.Erdos530Gap103.InitialCertificate
import ErdosSwarm.Erdos530Gap96.InitialNumbers
import ErdosSwarm.Erdos530Gap96.InitialWeights

/-!
# Continuous seed estimate for the 2/25 outer-cover row

Translate the query to an integer in the left half of the mesh. The grid
bounds the potential plus every line of the directional envelope. Both
functions are affine on each adjacent unit cell for that orientation. The
positive semidefinite kernel then compares the arbitrary seed with the charges
of the certified row at that query.
-/

namespace ErdosSwarm.Erdos530Gap96.Initial

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103.Initial (gapN tabSum_eq)
open private hat_node sub_cell from ErdosSwarm.Erdos530Gap103.InitialCertificate

noncomputable section

private theorem weight_node (s : Bool) (j k : ℕ) :
    weight s ((j : ℝ) - k) = (weightN s (gapN j k) : ℝ) := by
  cases s <;> simp only [weight, weightN, if_true, Bool.false_eq_true, if_false, hat_node,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem W_node (j k : ℕ) : W ((j : ℝ) - k) = (kernelN (gapN j k) : ℝ) := by
  rw [← weight_add, weight_node, weight_node, kernelN, Nat.cast_add]

private def charge (a k : ℕ) : ℝ := chargeN a k / (unitN : ℝ)

private def potential (a : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range 130, charge a k * W (y - k)

private def chargeEnergy (a : ℕ) : ℝ := ∑ j ∈ range 130, charge a j * potential a j

private theorem pot_node (a j : ℕ) : potential a j = (potN a j : ℝ) / unitN := by
  simp only [potential, potN, tabSum_eq, Nat.cast_sum, Nat.cast_mul, sum_div, charge, W_node]
  exact sum_congr rfl fun k _ => by ring

private theorem energy_cast (a : ℕ) : chargeEnergy a = (energyN a : ℝ) / (unitN : ℝ) ^ 2 := by
  simp only [chargeEnergy, energyN, tabSum_eq, Nat.cast_sum, Nat.cast_mul, sum_div, charge, pot_node]
  exact sum_congr rfl fun k _ => by simp only [unitN, Nat.cast_ofNat]; ring

private theorem score_le_line (s : Bool) {d : ℕ} (hd : d < 130) (t : ℕ) :
    (scoreN s d : ℝ) ≤ t + (weightN s d : ℝ) / (t + 1) := by
  have h : (scoreN s d : ℝ) * (t + 1) ≤ (t : ℝ) * (t + 1) + weightN s d := by
    exact_mod_cast score_line s hd t
  have H : ((scoreN s d : ℝ) - t) * (t + 1) ≤ weightN s d := by linarith only [h]
  have ht : 0 < (t : ℝ) + 1 := by positivity
  linarith only [(le_div_iff₀ ht).mpr H]

private theorem ord_side {i j : ℕ} (s : Bool) (hs : if s then i ≤ j else j ≤ i) :
    ordN i j = scoreN s (gapN j i) := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at hs
    simp [ordN, not_lt.mpr hs]
  · simp only [if_true] at hs
    rcases lt_or_eq_of_le hs with h | rfl
    · simp [ordN, h]
    · simp [ordN, gapN, score_zero]

private theorem node_line {i lev a : ℕ}
    (hr : ∀ j < 130, unitN * lev ≤ potN a j + 192 * unitN * ordN i j) (hi : i ≤ 64)
    (s : Bool) {j : ℕ} (hj : j < 130) (hs : if s then i ≤ j else j ≤ i) (t : ℕ) :
    (lev : ℝ) ≤ potential a j + 192 * (t + weight s ((j : ℝ) - i) / (t + 1)) := by
  have h := hr j hj
  rw [ord_side s hs] at h
  have h' : (unitN : ℝ) * lev ≤ (potN a j : ℝ) + 192 * unitN * scoreN s (gapN j i) := by
    exact_mod_cast h
  have hd : gapN j i < 130 := by unfold gapN; omega
  rw [pot_node, weight_node]
  norm_num only [unitN, Nat.cast_ofNat] at h' ⊢
  linarith only [h', score_le_line s hd t]

private theorem pot_cell (a j : ℕ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    potential a (j + l) = (1 - l) * potential a j + l * potential a (j + 1 : ℕ) := by
  simp only [potential, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [sub_cell W_cell j k hl hl']; ring

private theorem local_bound {i lev a : ℕ}
    (hr : ∀ j < 130, unitN * lev ≤ potN a j + 192 * unitN * ordN i j) (hi : i ≤ 64)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 129) (hne : u ≠ i) :
    (lev : ℝ) ≤ potential a u +
      (192 : ℝ) * Row.envelope (weight (decide ((i : ℝ) < u)) (u - i)) := by
  let j := ⌊u⌋₊
  let l := u - j
  let s := decide ((i : ℝ) < u)
  have hL : (j : ℝ) ≤ u := Nat.floor_le hu.1
  have hR : u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h0 : 0 ≤ l := sub_nonneg.mpr hL
  have h1 : l ≤ 1 := by dsimp [l]; linarith
  have hjR : (j : ℝ) < 129 := hL.trans_lt hu.2
  have hj : j < 129 := by exact_mod_cast hjR
  have hs : (if s then i ≤ j else j ≤ i) ∧ (if s then i ≤ j + 1 else j + 1 ≤ i) := by
    rcases lt_or_gt_of_ne hne with hu' | hu'
    · have hji : j < i := by exact_mod_cast hL.trans_lt hu'
      simp only [s, decide_eq_false (not_lt.mpr hu'.le), Bool.false_eq_true, if_false]
      omega
    · have hij : i ≤ j := Nat.le_floor hu'.le
      simp only [s, decide_eq_true hu', if_true]
      omega
  suffices H : ((lev : ℝ) - potential a u) / 192 ≤ Row.envelope (weight s (u - i)) by
    change _ ≤ potential a u + (192 : ℝ) * Row.envelope (weight s (u - i))
    linarith only [H]
  apply le_ciInf
  intro t
  have hA := node_line hr hi s (by omega : j < 130) hs.1 t
  have hB := node_line hr hi s (by omega : j + 1 < 130) hs.2 t
  have h := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left hB h0)
  have equ : u = (j : ℝ) + l := by dsimp only [l]; ring
  rw [equ, pot_cell a j h0 h1, sub_cell (weight_cell s) j i h0 h1]
  ring_nf at h ⊢
  linarith only [h]

/-- Expand the energy of the difference between the seed and the grid charges. -/
private theorem dual (S : Finset ℕ) (y : ℕ → ℝ) (w : ℝ) (a : ℕ) :
    2 * w * (∑ x ∈ S, potential a (y x)) - chargeEnergy a ≤
      w ^ 2 * ∑ x ∈ S, ∑ z ∈ S, W (y x - y z) := by
  have h := W_psd (S.disjSum (range 130)) (Sum.elim (fun _ => w) fun k => -charge a k)
    (Sum.elim y (fun k => (k : ℝ)))
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at h
  have hS : (∑ x ∈ S, ∑ z ∈ S, w * w * W (y x - y z)) =
      w ^ 2 * ∑ x ∈ S, ∑ z ∈ S, W (y x - y z) := by simp only [sq, mul_sum]
  have hC : (∑ x ∈ S, ∑ k ∈ range 130, w * -charge a k * W (y x - k)) =
      -(w * ∑ x ∈ S, potential a (y x)) := by
    simp only [potential, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by ring
  have hC' : (∑ k ∈ range 130, ∑ x ∈ S, -charge a k * w * W (k - y x)) =
      -(w * ∑ x ∈ S, potential a (y x)) := by
    rw [sum_comm, ← hC]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    rw [← neg_sub (y x), W_even]
    ring
  have hA : (∑ j ∈ range 130, ∑ k ∈ range 130, -charge a j * -charge a k * W (j - k)) =
      chargeEnergy a := by
    simp only [chargeEnergy, potential, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [hS, hC, hC', hA] at h
  linarith only [h]

/-- With seed mass at least 23 / 25, the continuous energy and directional score
strictly exceed the collision budget at every left-half integer query. -/
theorem seed_estimate (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hmass : 23 / 25 ≤ (S.card : ℝ) * w) {i : ℕ} (hi : i ≤ 64)
    (hy : ∀ x ∈ S, y x ∈ Set.Ico (0 : ℝ) 129 ∧ y x ≠ i) :
    313000 < w ^ 2 * (∑ x ∈ S, ∑ z ∈ S, W (y x - y z)) +
      2 * 192 * w * ∑ x ∈ S, Row.envelope (weight (decide ((i : ℝ) < y x)) (y x - i)) := by
  obtain ⟨lev, a, hnodes, hrow⟩ := row_facts hi
  have hc : 25 * (313000 * (unitN : ℝ) ^ 2 + (energyN a : ℝ)) < 46 * (lev : ℝ) * (unitN : ℝ) ^ 2 := by
    exact_mod_cast hrow
  have budget : (313000 : ℝ) < 2 * (23 / 25) * lev - chargeEnergy a := by
    rw [energy_cast]
    norm_num [unitN] at hc ⊢
    linarith only [hc]
  have h := sum_le_sum (fun x (hx : x ∈ S) => local_bound hnodes hi (hy x hx).1 (hy x hx).2)
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at h
  have hmass' := mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg (α := ℝ) lev)
  have hsum := mul_le_mul_of_nonneg_left h hw
  linarith only [budget, dual S y w a, hmass', hsum]

end

end ErdosSwarm.Erdos530Gap96.Initial
