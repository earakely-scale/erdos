import ErdosSwarm.Erdos530Gap93.CombinedDecoder
import ErdosSwarm.Erdos530Gap94.GridSound

/-!
# The packed tent overlap of the 93/100 decoder (G1b′, Erdős #530)

`CombinedDecoder.window` first forms the overlap
`dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)`. The kernel `(tentTable k w).1` is the
square of `ones k` placed at lane `192 - k`, so its lane `t` is `k - dist t 191` and its lanes
sum to `k ^ 2`. For `1 ≤ k ≤ 192` and charges `c` in `n + 1` lanes, each at most `5 * 65536`:

* `lane_overlap`: lane `j ≤ n` of the overlap is `∑ v ≤ n, (k - dist j v) * lane c v`;
* `lane_overlap_eq_zero`: the lanes past `n` vanish;
* `overlap_sum_le`, `lane_overlap_le`: every lane is at most `5 * 65536 * k ^ 2`;
* `overlap_sum_const`: constant charges `5 * 65536` attain this bound at every interior row.

There is no bound on `n`, and `n = 0` is included. The multiplier `(tentTable k w).2` and the
reciprocal division are not used here.
-/

namespace ErdosSwarm.Erdos530Gap93.TentOverlap

open Finset ErdosSwarm.Erdos530Gap428.Packed ErdosSwarm.Erdos530Gap94.GridCheck
  ErdosSwarm.Erdos530Gap94.GridSound
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (tentTable)

/-! ## The tent and its mass -/

/-- The self-convolution of the indicator of `[0, k)` is the tent of height `k` at `k - 1`. -/
theorem conv_ind (k u : ℕ) (hk : 1 ≤ k) :
    conv (fun j => if j < k then 1 else 0) (fun j => if j < k then 1 else 0) u =
      k - Nat.dist u (k - 1) := by
  rw [conv_eq_sum_range]
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [← card_filter]
  have e : (range (u + 1)).filter (fun a => a < k ∧ u - a < k) = Ico (u + 1 - k) (min (u + 1) k) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e, Nat.card_Ico]
  simp only [Nat.dist]
  omega

/-- The tent of height `k` at `k - 1` has mass `k ^ 2`. -/
theorem sum_tent_base (k : ℕ) (hk : 1 ≤ k) : ∑ u ∈ range (2 * k), (k - Nat.dist u (k - 1)) = k ^ 2 := by
  have h := ev_mul_ev 0 (f := fun j => if j < k then 1 else 0)
    (g := fun j => if j < k then 1 else 0) (n := k) (m := k)
    (fun j hj => if_neg (by omega)) (fun j hj => if_neg (by omega)) (N := 2 * k) (by omega)
  simp only [ev, zero_mul, pow_zero, mul_one] at h
  rw [← sum_congr rfl fun u _ => conv_ind k u hk, ← h,
    sum_congr rfl fun j hj => if_pos (mem_range.mp hj), sum_const, card_range, smul_eq_mul,
    mul_one, sq]

/-- On any initial segment, the tent `k - dist j v` has mass at most `k ^ 2`. -/
theorem sum_tent_le (k j m : ℕ) : ∑ v ∈ range m, (k - Nat.dist j v) ≤ k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : ∑ v ∈ range m, (k - Nat.dist j v) =
      ∑ v ∈ (range m).filter (fun v => j < v + k ∧ v < j + k), (k - Nat.dist j v) :=
    (sum_filter_of_ne fun v _ hv => by simp only [Nat.dist] at hv; omega).symm
  have h2 : ∑ v ∈ (range m).filter (fun v => j < v + k ∧ v < j + k), (k - Nat.dist j v) =
      ∑ u ∈ ((range m).filter (fun v => j < v + k ∧ v < j + k)).image (fun v => v + k - 1 - j),
        (k - Nat.dist u (k - 1)) := by
    rw [sum_image]
    · refine sum_congr rfl fun v hv => ?_
      simp only [mem_filter] at hv
      simp only [Nat.dist]
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      simp only at hab
      omega
  rw [h1, h2, ← sum_tent_base k hk]
  refine sum_le_sum_of_subset fun u hu => ?_
  simp only [mem_image, mem_filter, mem_range] at hu ⊢
  obtain ⟨v, hv, rfl⟩ := hu
  omega

/-- At an interior row the whole tent lies in the segment, so its mass is exactly `k ^ 2`. -/
theorem sum_tent_eq {k j m : ℕ} (hk : 1 ≤ k) (hj : k - 1 ≤ j) (hm : j + k ≤ m) :
    ∑ v ∈ range m, (k - Nat.dist j v) = k ^ 2 := by
  refine le_antisymm (sum_tent_le k j m) ?_
  have h1 : ∑ u ∈ range (2 * k), (k - Nat.dist u (k - 1)) =
      ∑ u ∈ (range (2 * k)).filter (fun u => u + 1 < 2 * k), (k - Nat.dist u (k - 1)) :=
    (sum_filter_of_ne fun u _ hu => by simp only [Nat.dist] at hu; omega).symm
  have h2 : ∑ u ∈ (range (2 * k)).filter (fun u => u + 1 < 2 * k), (k - Nat.dist u (k - 1)) =
      ∑ v ∈ ((range (2 * k)).filter (fun u => u + 1 < 2 * k)).image (fun u => u + j + 1 - k),
        (k - Nat.dist j v) := by
    rw [sum_image]
    · refine sum_congr rfl fun u hu => ?_
      simp only [mem_filter] at hu
      simp only [Nat.dist]
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      simp only at hab
      omega
  rw [← sum_tent_base k hk, h1, h2]
  refine sum_le_sum_of_subset fun v hv => ?_
  simp only [mem_image, mem_filter, mem_range] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  omega

/-! ## The packed kernel -/

/-- Lane `t` of the packed tent kernel is `k - dist t 191`. -/
theorem lane_tentKernel {k : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) (t : ℕ) :
    lane (tentTable k w).1 t = k - Nat.dist t 191 := by
  have hind : lane (ones k) = fun j => if j < k then 1 else 0 := funext (lane_ones k)
  have hsq := lane_mul (ones_lt k) (ones_lt k) fun t ht => by
    refine lt_of_le_of_lt (conv_le (F := 1) (G := 1)
      (fun j => by rw [lane_ones]; split_ifs <;> omega)
      (fun j => by rw [lane_ones]; split_ifs <;> omega) t) ?_
    calc (t + 1) * (1 * 1) ≤ 385 := by omega
      _ < 2 ^ 96 := by norm_num
  show lane (place (ones k ^ 2) (192 - k)) t = _
  rw [lane_place]
  split_ifs with h
  · rw [sq, hsq.2, hind, conv_ind k _ hk1]
    simp only [Nat.dist]
    omega
  · simp only [Nat.dist]
    omega

theorem tentKernel_lt {k : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) :
    (tentTable k w).1 < 2 ^ (96 * 383) :=
  lt_of_lanes fun t ht => by
    rw [lane_tentKernel w hk1 hk]
    simp only [Nat.dist]
    omega

/-! ## The overlap -/

/-- The convolution of the kernel with charges of at most `5 * 65536` per lane stays below
`5 * 65536 * k ^ 2` in every lane, whatever the number of lanes. -/
theorem conv_tent_le {k c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hcl : ∀ v, lane c v ≤ 5 * 65536) (t : ℕ) :
    conv (lane (tentTable k w).1) (lane c) t ≤ 5 * 65536 * k ^ 2 := by
  rw [conv_eq_sum_range]
  calc ∑ s ∈ range (t + 1), lane (tentTable k w).1 s * lane c (t - s)
      ≤ ∑ s ∈ range (t + 1), (k - Nat.dist 191 s) * (5 * 65536) :=
        sum_le_sum fun s _ => by
          rw [lane_tentKernel w hk1 hk, Nat.dist_comm]
          exact Nat.mul_le_mul_left _ (hcl _)
    _ = (∑ s ∈ range (t + 1), (k - Nat.dist 191 s)) * (5 * 65536) := (sum_mul _ _ _).symm
    _ ≤ k ^ 2 * (5 * 65536) := Nat.mul_le_mul_right _ (sum_tent_le k 191 (t + 1))
    _ = 5 * 65536 * k ^ 2 := mul_comm _ _

/-- The uniform bound: every row of the overlap sum is at most `5 * 65536 * k ^ 2`. -/
theorem overlap_sum_le {k n c : ℕ} (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v ≤ 5 * 65536 * k ^ 2 :=
  calc ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v
      ≤ ∑ v ∈ range (n + 1), (k - Nat.dist j v) * (5 * 65536) :=
        sum_le_sum fun v hv => Nat.mul_le_mul_left _ (hcl v (by simp at hv; omega))
    _ = (∑ v ∈ range (n + 1), (k - Nat.dist j v)) * (5 * 65536) := (sum_mul _ _ _).symm
    _ ≤ k ^ 2 * (5 * 65536) := Nat.mul_le_mul_right _ (sum_tent_le k j (n + 1))
    _ = 5 * 65536 * k ^ 2 := mul_comm _ _

/-- The bound is sharp: constant charges `5 * 65536` attain it at every row `j` whose tent
`(j - k, j + k)` lies inside `[0, n]`. -/
theorem overlap_sum_const {k n c j : ℕ} (hk1 : 1 ≤ k) (hcl : ∀ v ≤ n, lane c v = 5 * 65536)
    (hj : k - 1 ≤ j) (hjn : j + k ≤ n + 1) :
    ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v = 5 * 65536 * k ^ 2 := by
  rw [sum_congr rfl fun v hv => by rw [hcl v (by simp at hv; omega)], ← sum_mul,
    sum_tent_eq hk1 hj hjn, mul_comm]

/-- All lanes of the overlap at once: the exact tent sum at rows `j ≤ n`, zero beyond. -/
theorem lane_overlap_ite {k n c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j =
      if j ≤ n then ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v else 0 := by
  have hcl' : ∀ v, lane c v ≤ 5 * 65536 := fun v => by
    rcases Nat.lt_or_ge n v with hv | hv
    · rw [lane_eq_zero hc (by omega)]; positivity
    · exact hcl v hv
  have hprod := lane_mul (tentKernel_lt w hk1 hk) hc fun t _ =>
    lt_of_le_of_lt (conv_tent_le w hk1 hk hcl' t) (by
      calc 5 * 65536 * k ^ 2 ≤ 5 * 65536 * 192 ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
        _ < 2 ^ 96 := by norm_num)
  have hconv : ∀ j, conv (lane (tentTable k w).1) (lane c) (j + 191) =
      ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v := fun j => by
    rw [conv_eq_sum_rev]
    calc ∑ v ∈ range (j + 191 + 1), lane (tentTable k w).1 (j + 191 - v) * lane c v
        = ∑ v ∈ range (j + 192), (k - Nat.dist j v) * lane c v :=
          sum_congr rfl fun v hv => by
            have hv := mem_range.mp hv
            rw [lane_tentKernel w hk1 hk,
              show Nat.dist (j + 191 - v) 191 = Nat.dist j v by simp only [Nat.dist]; omega]
      _ = ∑ v ∈ range (j + 192 + (n + 1)), (k - Nat.dist j v) * lane c v :=
          (sum_range_of_zero (by omega) fun v hv => by
            rw [show k - Nat.dist j v = 0 by simp only [Nat.dist]; omega, zero_mul]).symm
      _ = ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v :=
          sum_range_of_zero (by omega) fun v hv => by rw [lane_eq_zero hc hv, mul_zero]
  rw [lane_and, lane_drop, hprod.2, hconv, lane_low]
  by_cases hj : j ≤ n
  · rw [if_pos (by omega), if_pos hj, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [← hconv, ← hprod.2]
    exact lane_lt _ _
  · rw [if_neg (by omega), if_neg hj, Nat.and_zero]

/-- Lane `j ≤ n` of the overlap in `CombinedDecoder.window` is the exact tent sum. -/
theorem lane_overlap {k n c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) {j : ℕ} (hj : j ≤ n) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j =
      ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v := by
  rw [lane_overlap_ite w hk1 hk hc hcl, if_pos hj]

/-- The lanes of the overlap past node `n` vanish. -/
theorem lane_overlap_eq_zero {k n c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) {j : ℕ} (hj : n < j) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j = 0 := by
  rw [lane_overlap_ite w hk1 hk hc hcl, if_neg (by omega)]

/-- Every lane of the overlap is at most `5 * 65536 * k ^ 2`. -/
theorem lane_overlap_le {k n c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j ≤ 5 * 65536 * k ^ 2 := by
  rw [lane_overlap_ite w hk1 hk hc hcl]
  split_ifs
  · exact overlap_sum_le hcl j
  · exact Nat.zero_le _

/-- The overlap fits in `n + 1` lanes. -/
theorem overlap_lt {k n c : ℕ} (w : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) :
    dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1) < 2 ^ (96 * (n + 1)) :=
  lt_of_lanes fun _ hj => lane_overlap_eq_zero w hk1 hk hc hcl (by omega)

end ErdosSwarm.Erdos530Gap93.TentOverlap
