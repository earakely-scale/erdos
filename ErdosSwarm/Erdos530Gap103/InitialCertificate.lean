import ErdosSwarm.Erdos530Gap103.InitialNumbers
import ErdosSwarm.Erdos530Gap103.InitialWeights

/-!
# From the 41 integer certificates to a bound on a continuous seed

Translate the grid so the query point is an integer `i ≤ 40`. Every seed point is
then in `[0,81)`. On each unit cell, the potential of the certified charges and
each line defining the directional score are affine. Their nodal bounds therefore
hold throughout the cell. Positive semidefiniteness of the three tents gives the
quadratic bound for the original, unrounded seed coordinates.
-/

namespace ErdosSwarm.Erdos530Gap103.Initial

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

private theorem hat_node (h j k : ℕ) :
    hat h ((j : ℝ) - k) = ((h - gapN j k : ℕ) : ℝ) := by
  have hgap : |(j : ℝ) - k| = (gapN j k : ℝ) := by
    rcases le_total j k with hj | hk
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hj)),
        gapN, Nat.sub_eq_zero_of_le hj, zero_add, Nat.cast_sub hj]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)), gapN,
        Nat.sub_eq_zero_of_le hk, add_zero, Nat.cast_sub hk]
  rw [hat, hgap]
  rcases le_total (gapN j k) h with H | H
  · rw [Nat.cast_sub H, max_eq_right (sub_nonneg.mpr (by exact_mod_cast H))]
  · rw [Nat.sub_eq_zero_of_le H, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast H))]

private theorem weight_node (s : Bool) (j k : ℕ) :
    weight s ((j : ℝ) - k) = (weightN s (gapN j k) : ℝ) / 20 := by
  cases s <;> simp only [weight, weightN, if_true, Bool.false_eq_true, if_false, hat_node,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

private theorem W_node (j k : ℕ) : W ((j : ℝ) - k) = (kernelN (gapN j k) : ℝ) / 20 := by
  rw [← weight_add, weight_node, weight_node, kernelN, Nat.cast_add, add_div]

private def charge (a k : ℕ) : ℝ := charges a k / 1000000

private def potential (a : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range 82, charge a k * W (y - k)

private def chargeEnergy (a : ℕ) : ℝ := ∑ j ∈ range 82, charge a j * potential a j

private theorem pot_node (a j : ℕ) : potential a j = (potN a j : ℝ) / 20000000 := by
  simp only [potential, potN, tabSum_eq, Nat.cast_sum, Nat.cast_mul, sum_div, charge, W_node]
  exact sum_congr rfl fun k _ => by ring

private theorem energy_cast (a : ℕ) : chargeEnergy a = (energyN a : ℝ) / 20000000000000 := by
  simp only [chargeEnergy, energyN, tabSum_eq, Nat.cast_sum, Nat.cast_mul, sum_div, charge, pot_node]
  exact sum_congr rfl fun k _ => by ring

/-- A line above the score at each tabulated distance, including lines whose
index exceeds the finite range used in the certificate. -/
private theorem score_line (s : Bool) {d : ℕ} (hd : d < 82) (t : ℕ) :
    (scoreN s d : ℝ) / 100 ≤ t + ((weightN s d : ℝ) / 20) / (t + 1) := by
  obtain ⟨hcap, hlines⟩ := score_facts s hd
  have ht : 0 < (t : ℝ) + 1 := by positivity
  by_cases hs : t < 100
  · have h : 20 * (scoreN s d : ℝ) * (t + 1) ≤
        100 * (20 * (t : ℝ) * (t + 1) + weightN s d) := by exact_mod_cast hlines t hs
    have H : ((scoreN s d : ℝ) / 100 - t) * (t+1) ≤ (weightN s d : ℝ) / 20 := by
      linarith only [h]
    linarith only [(le_div_iff₀ ht).mpr H]
  · have ht' : (100 : ℝ) ≤ t := by exact_mod_cast Nat.le_of_not_gt hs
    have hc : (scoreN s d : ℝ) ≤ 10000 := by exact_mod_cast hcap
    have hz : 0 ≤ ((weightN s d : ℝ) / 20) / (t + 1) := by positivity
    linarith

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
    (hr : ∀ j < 82, 2000 * lev ≤ potN a j + 387500 * ordN i j) (hi : i ≤ 40)
    (s : Bool) {j : ℕ} (hj : j < 82) (hs : if s then i ≤ j else j ≤ i) (t : ℕ) :
    (lev : ℝ) / 10000 ≤ potential a j +
      (31/16 : ℝ) * (t + weight s ((j : ℝ) - i) / (t + 1)) := by
  have h := hr j hj
  rw [ord_side s hs] at h
  have h' : 2000 * (lev : ℝ) ≤ (potN a j : ℝ) + 387500 * scoreN s (gapN j i) := by exact_mod_cast h
  have hd : gapN j i < 82 := by unfold gapN; omega
  rw [pot_node, weight_node]
  linarith only [h', score_line s hd t]

private theorem sub_cell {f : ℝ → ℝ}
    (hf : ∀ (n : ℤ) {l : ℝ}, 0 ≤ l → l ≤ 1 → f (n+l) = (1-l) * f n + l * f (n+1))
    (j k : ℕ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    f (j + l - k) = (1-l) * f ((j : ℝ) - k) + l * f (((j+1 : ℕ) : ℝ) - k) := by
  have h := hf ((j : ℤ) - k) hl hl'
  push_cast at h ⊢
  rwa [show (j : ℝ) + l - k = j - k + l by ring,
       show (j : ℝ) + 1 - k = j - k + 1 by ring]

private theorem pot_cell (a j : ℕ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    potential a (j + l) = (1-l) * potential a j + l * potential a (j+1 : ℕ) := by
  simp only [potential, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [sub_cell W_cell j k hl hl']; ring

private theorem local_bound {i lev a : ℕ}
    (hr : ∀ j < 82, 2000 * lev ≤ potN a j + 387500 * ordN i j) (hi : i ≤ 40)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 81) (hne : u ≠ i) :
    (lev : ℝ) / 10000 ≤ potential a u +
      (31/16 : ℝ) * Row.envelope (weight (decide ((i : ℝ) < u)) (u - i)) := by
  let j := ⌊u⌋₊
  let l := u - j
  let s := decide ((i : ℝ) < u)
  have hL : (j : ℝ) ≤ u := Nat.floor_le hu.1
  have hR : u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h0 : 0 ≤ l := sub_nonneg.mpr hL
  have h1 : l ≤ 1 := by dsimp [l]; linarith
  have hjR : (j : ℝ) < 81 := hL.trans_lt hu.2
  have hj : j < 81 := by exact_mod_cast hjR
  have hs : (if s then i ≤ j else j ≤ i) ∧ (if s then i ≤ j+1 else j+1 ≤ i) := by
    rcases lt_or_gt_of_ne hne with hu' | hu'
    · have hji : j < i := by exact_mod_cast hL.trans_lt hu'
      simp only [s, decide_eq_false (not_lt.mpr hu'.le), Bool.false_eq_true, if_false]
      omega
    · have hij : i ≤ j := Nat.le_floor hu'.le
      simp only [s, decide_eq_true hu', if_true]
      omega
  suffices H : ((lev : ℝ) / 10000 - potential a u) / (31/16) ≤ Row.envelope (weight s (u-i)) by
    change _ ≤ potential a u + (31/16 : ℝ) * Row.envelope (weight s (u-i))
    linarith only [H]
  apply le_ciInf
  intro t
  have hA := node_line hr hi s (by omega : j < 82) hs.1 t
  have hB := node_line hr hi s (by omega : j+1 < 82) hs.2 t
  have h := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left hB h0)
  have equ : u = (j : ℝ) + l := by dsimp only [l]; ring
  rw [equ, pot_cell a j h0 h1, sub_cell (weight_cell s) j i h0 h1]
  ring_nf at h ⊢
  linarith only [h]

/-- Expand the energy of the difference between the seed and the grid charges. -/
private theorem dual (S : Finset ℕ) (y : ℕ → ℝ) (w : ℝ) (a : ℕ) :
    2 * w * (∑ x ∈ S, potential a (y x)) - chargeEnergy a ≤
      w^2 * ∑ x ∈ S, ∑ z ∈ S, W (y x - y z) := by
  have h := W_psd (S.disjSum (range 82)) (Sum.elim (fun _ => w) fun k => -charge a k)
    (Sum.elim y (fun k => (k : ℝ)))
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at h
  have hS : (∑ x ∈ S, ∑ z ∈ S, w * w * W (y x - y z)) =
      w^2 * ∑ x ∈ S, ∑ z ∈ S, W (y x - y z) := by simp only [sq, mul_sum]
  have hC : (∑ x ∈ S, ∑ k ∈ range 82, w * -charge a k * W (y x - k)) =
      -(w * ∑ x ∈ S, potential a (y x)) := by
    simp only [potential, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by ring
  have hC' : (∑ k ∈ range 82, ∑ x ∈ S, -charge a k * w * W (k - y x)) =
      -(w * ∑ x ∈ S, potential a (y x)) := by
    rw [sum_comm, ← hC]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    rw [← neg_sub (y x), W_even]
    ring
  have hA : (∑ j ∈ range 82, ∑ k ∈ range 82, -charge a j * -charge a k * W (j - k)) =
      chargeEnergy a := by
    simp only [chargeEnergy, potential, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [hS, hC, hC', hA] at h
  linarith only [h]

/-- At seed mass at least `31/32`, every centre in the left half has enough
local score, after accounting for the weighted energy of the seed. -/
theorem seed_estimate (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hmass : 31/32 ≤ (S.card : ℝ) * w) {i : ℕ} (hi : i ≤ 40)
    (hy : ∀ x ∈ S, y x ∈ Set.Ico (0 : ℝ) 81 ∧ y x ≠ i) :
    7303/100 < w^2 * (∑ x ∈ S, ∑ z ∈ S, W (y x - y z)) +
      2 * (31/16) * w * ∑ x ∈ S, Row.envelope (weight (decide ((i : ℝ) < y x)) (y x - i)) := by
  obtain ⟨lev, a, hnodes, hrow⟩ := row_facts hi
  have hc : 7303 * (200000000000 : ℝ) + (energyN a : ℝ) < 3875000000 * (lev : ℝ) := by
    exact_mod_cast hrow
  have budget : (7303/100 : ℝ) < 2 * (31/32) * ((lev : ℝ)/10000) - chargeEnergy a := by
    rw [energy_cast]
    linarith only [hc]
  have h := sum_le_sum (fun x (hx : x ∈ S) => local_bound hnodes hi (hy x hx).1 (hy x hx).2)
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at h
  have hmass' := mul_le_mul_of_nonneg_right hmass (show 0 ≤ (lev : ℝ)/10000 by positivity)
  have hsum := mul_le_mul_of_nonneg_left h hw
  linarith only [budget, dual S y w a, hmass', hsum]

end

end ErdosSwarm.Erdos530Gap103.Initial
