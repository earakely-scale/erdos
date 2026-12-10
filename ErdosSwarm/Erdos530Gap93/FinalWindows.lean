import ErdosSwarm.Erdos530Gap93.ScalarRow
import ErdosSwarm.Erdos530Gap93.TentOverlap
import ErdosSwarm.Erdos530Gap93.TentReciprocal

/-!
# The final five packed windows for the 93/100 certificate

For all six tents, each overlap times its reciprocal multiplier is below `2^86`,
so the product cannot carry into the next 96-bit digit. Shifting by 68 bits and
applying a 28-bit mask then reads the quotient for that node. Summing the five
outputs gives the individually floored `scalarPotential` in the integer energy cost.
The largest possible digit is `320 * (54 + 99 + 89 + 332 + 163) = 235840`.
The decoder and its scalar reference calculation are described in
`experiments/erdos530/plan-93/COMBINED.md`.
-/

namespace ErdosSwarm.Erdos530Gap93.CombinedDecoder

open Finset ErdosSwarm.Erdos530Gap428.Packed ErdosSwarm.Erdos530Gap93.TentOverlap
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones dropLanes)
open ErdosSwarm.Erdos530Gap94.GridSound
  (lane lane_and lane_mul_const lane_ones ones_lt lt_of_lanes lane_eq_zero ev_lane)

/-- A shift across packed digits followed by a mask reads the upper bits of each
original digit. The mask discards the low bits shifted in from the next digit. -/
private theorem lane_upper_bits (x N s b : ℕ) (hsb : s + b = 96) (j : ℕ) :
    lane ((x >>> s) &&& (ones N * (2 ^ b - 1))) j =
      if j < N then lane x j >>> s else 0 := by
  have hb : 2 ^ b ≤ (2 : ℕ) ^ 96 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_, hm⟩ := lane_mul_const (2 ^ b - 1) (ones_lt N) fun k hk => by
    rw [lane_ones, if_pos hk, mul_one]
    have := Nat.two_pow_pos b
    omega
  rw [lane_and, mul_comm (ones N), hm, lane_ones]
  split_ifs with hj
  · rw [mul_one, Nat.and_two_pow_sub_one_eq_mod]
    have hpow : (2 : ℕ) ^ 96 = 2 ^ s * 2 ^ b := by rw [← pow_add, hsb]
    have hdvd : (2 : ℕ) ^ b ∣ 2 ^ 96 := ⟨2 ^ s, by rw [hpow, mul_comm]⟩
    simp only [lane, digit, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ hdvd]
    rw [hpow, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      mul_comm (2 ^ s)]
  · simp

private theorem tent_width {k w : ℕ} (ht : (k, w) ∈ (146, 737) :: tents) :
    1 ≤ k ∧ k ≤ 192 := by
  simp only [tents, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
  omega

/-- At each node, the packed window is the single floored tent sum. The mask
sets all exterior digits to zero. This includes the width-146 trial window. -/
theorem lane_window {n c k w : ℕ} (ht : (k, w) ∈ (146, 737) :: tents)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    lane (window (low (n + 1)) (ones (n + 1)) c (tentTable k w)) j =
      if j ≤ n then
        w * (∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v) / (1024 * k ^ 2)
      else 0 := by
  obtain ⟨hk1, hk⟩ := tent_width ht
  let ov := dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)
  have hov : ov < 2 ^ (96 * (n + 1)) := overlap_lt w hk1 hk hc hcl
  have hrec (v : ℕ) := window_shift k w ht (lane ov v) (lane_overlap_le w hk1 hk hc hcl v)
  obtain ⟨_, hprod⟩ := lane_mul_const (tentTable k w).2 hov fun v _ => by
    rw [mul_comm]
    exact (hrec v).2.trans (by decide)
  simp only [window, ErdosSwarm.Erdos530Gap78.forceN_eq]
  change lane (((ov * (tentTable k w).2) >>> 68) &&& _) j = _
  rw [lane_upper_bits _ _ _ _ (by decide)]
  by_cases hj : j ≤ n
  · rw [if_pos (by omega), if_pos hj, mul_comm ov, hprod, mul_comm, (hrec j).1]
    rw [show lane ov j = _ from lane_overlap w hk1 hk hc hcl hj]
  · rw [if_neg (by omega), if_neg hj]

/-- The fold used in `integerCost` when the final tents agree with `tableSpec`. -/
def finalWindows (n c : ℕ) : ℕ :=
  tableSpec.finalTents.foldl (fun a t => a + window (low (n + 1)) (ones (n + 1)) c t) 0

private def tentFloor (n c j : ℕ) (t : ℕ × ℕ) : ℕ :=
  t.2 * (∑ v ∈ range (n + 1), (t.1 - Nat.dist j v) * lane c v) / (1024 * t.1 ^ 2)

private theorem sum_tentFloor_le {n c : ℕ} (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    (tents.map (tentFloor n c j)).sum ≤ 235840 := by
  calc
    _ ≤ (tents.map fun t => 320 * t.2).sum := by
      apply List.sum_le_sum
      intro ⟨k, w⟩ ht
      have hk := (tent_width (List.mem_cons_of_mem (146, 737) ht)).1
      calc tentFloor n c j (k, w) ≤ w * (5 * 65536 * k ^ 2) / (1024 * k ^ 2) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left w (overlap_sum_le hcl j))
        _ = 320 * w := by
          rw [show w * (5 * 65536 * k ^ 2) = (320 * w) * (1024 * k ^ 2) by ring,
            Nat.mul_div_cancel _ (by positivity)]
    _ = 235840 := by decide

private theorem finalWindows_eq_ev {n c : ℕ} (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) :
    finalWindows n c = ev 96 (fun j => (tents.map (tentFloor n c j)).sum) (n + 1) := by
  let W (t : ℕ × ℕ) := window (low (n + 1)) (ones (n + 1)) c (tentTable t.1 t.2)
  have hW (t : ℕ × ℕ) (ht : t ∈ tents) :
      W t = ev 96 (fun j => tentFloor n c j t) (n + 1) := by
    have hl := lane_window (List.mem_cons_of_mem (146, 737) ht) hc hcl
    have hlen : W t < 2 ^ (96 * (n + 1)) := lt_of_lanes fun j hj => by
      rw [show lane (W t) j = _ from hl j, if_neg (by omega)]
    rw [← ev_lane hlen]
    exact ev_congr fun j hj => (hl j).trans (if_pos (by omega))
  calc
    finalWindows n c = (tents.map W).sum := by
      change (tents.map (fun t => tentTable t.1 t.2)).foldl _ 0 = _
      simp only [List.sum_eq_foldl, List.foldl_map, W]
    _ = (tents.map fun t => ev 96 (fun j => tentFloor n c j t) (n + 1)).sum :=
      congrArg List.sum (List.map_congr_left hW)
    _ = _ := by
      simp only [← Fin.sum_univ_fun_getElem, ev, sum_mul]
      rw [sum_comm]

/-- The five window outputs fit in the original number of digits. -/
theorem finalWindows_lt {n c : ℕ} (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) :
    finalWindows n c < 2 ^ (96 * (n + 1)) := by
  rw [finalWindows_eq_ev hc hcl]
  exact ev_lt fun j _ => (sum_tentFloor_le hcl j).trans_lt (by decide)

private theorem lane_finalWindows_inside {n c j : ℕ} (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (hj : j < n + 1) :
    lane (finalWindows n c) j = (tents.map (tentFloor n c j)).sum := by
  rw [finalWindows_eq_ev hc hcl]
  exact digit_ev (fun v _ => (sum_tentFloor_le hcl v).trans_lt (by decide)) hj

/-- Every digit of the sum of the five windows is at most 235840.
The bound is attained by constant maximum charges at an interior node. -/
theorem lane_finalWindows_le {n c : ℕ} (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    lane (finalWindows n c) j ≤ 235840 := by
  by_cases hj : j < n + 1
  · rw [lane_finalWindows_inside hc hcl hj]
    exact sum_tentFloor_le hcl j
  · rw [lane_eq_zero (finalWindows_lt hc hcl) (by omega)]
    decide

/-- The final packed potential is the scalar sum of five individually floored tents. -/
theorem lane_finalWindows {n c : ℕ} (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : Nodes n) :
    lane (finalWindows n c) j.val = scalarPotential (fun v : Nodes n => lane c v.val) j := by
  rw [lane_finalWindows_inside hc hcl j.isLt, scalarPotential]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [Fin.sum_univ_eq_sum_range (fun v => (t.1 - Nat.dist j.val v) * lane c v)]
  rfl

end ErdosSwarm.Erdos530Gap93.CombinedDecoder
