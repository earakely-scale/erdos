import ErdosSwarm.Erdos530Gap103.GridCheck

/-!
# From the integer test to the real certificate at one centre (Erdős #530, brief 7b)

`certificate_of_check`: a successful `gridCheck i L OV A` gives, at the centre `i ≤ 384`, the
charge vector `a_j = digit_j(A)/512000` and the level `l = L/15052800000` required by
`GridCertificate`. The lemmas before it identify the integer tables of `GridCheck.lean` with the
real definitions: `kernel_nat` (`kap`), `vGrid_nat` (`vInt`), `profile_node` (`node`),
`envelope_eq` (`envN`), `psi_node`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap428.Packed

theorem sum_Icc_int_eq_range (N : ℕ) (F : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) N, F j = ∑ k ∈ range (N + 1), F (k : ℤ) := by
  symm
  refine sum_nbij' (fun k : ℕ => (k : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · intro k _
    exact Int.toNat_natCast k
  · intro j hj
    rw [mem_Icc] at hj
    exact Int.toNat_of_nonneg hj.1
  · intro k _
    rfl

theorem sum_nodes (F : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) 768, F j = ∑ k ∈ range 769, F (k : ℤ) :=
  sum_Icc_int_eq_range 768 F

/-- The kernel between two nodes, in units of `1/29400`. -/
theorem kernel_nat (j k : ℕ) :
    kernel ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / 24) = (kapSh k (j + 167) : ℝ) / 29400 := by
  have hz : ((kapSh k (j + 167) : ℕ) : ℤ) =
      17 * max 0 (168 - |(j : ℤ) - k|) + 225792 * (if (j : ℤ) - k = 0 then 1 else 0) := by
    unfold kapSh kap
    rcases le_total (j : ℤ) k with h | h
    · rw [abs_of_nonpos (by omega)]
      split_ifs <;> omega
    · rw [abs_of_nonneg (by omega)]
      split_ifs <;> omega
  have hr := congrArg (Int.cast : ℤ → ℝ) hz
  push_cast at hr
  rw [kernel_int, hr]
  push_cast
  ring

theorem zScore_eq_min (y : ℝ) : zScore y = min (kernel y) (kernel y / 2 + cCharge) := by
  unfold zScore vCharge
  rw [← min_add_add_left, add_halves]

/-- The coefficient `j + 167` of the product is the potential at node `j`. -/
theorem conv_kap_eq {d : ℕ → ℕ} (hd : ∀ k, 769 ≤ k → d k = 0) (j : ℕ) :
    conv d kap (j + 167) = ∑ k ∈ range 769, d k * kapSh k (j + 167) := by
  rw [conv_eq_sum_range]
  have h₁ : ∑ k ∈ range 769, d k * kapSh k (j + 167) =
      ∑ k ∈ range (769 + (j + 167 + 1)), d k * kapSh k (j + 167) :=
    sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => by
      rw [hd k (by simpa using hk), zero_mul]
  have h₂ : ∑ k ∈ range (j + 167 + 1), d k * kap (j + 167 - k) =
      ∑ k ∈ range (769 + (j + 167 + 1)), d k * kapSh k (j + 167) := by
    rw [← sum_subset (range_subset_range.mpr (by omega : j + 167 + 1 ≤ 769 + (j + 167 + 1)))
      fun k _ hk => by
        have hk' : j + 167 + 1 ≤ k := by simpa using hk
        unfold kapSh
        rw [if_neg (by omega), mul_zero]]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    unfold kapSh
    rw [if_pos (by omega)]
  rw [h₂, h₁]

/-- The nodal inequality in real terms, from its two integer forms. -/
theorem level_real {i L : ℕ} {d : ℕ → ℕ} (hd0 : ∀ k, 769 ≤ k → d k = 0) {j : ℕ}
    (h1 : L ≤ conv d kap (j + 167) + 4991488 * kapSh i (j + 167))
    (h2 : L ≤ conv d kap (j + 167) + 2495744 * kapSh i (j + 167) + 1907746713) :
    (L : ℝ) / 15052800000 ≤ sCoef * zScore ((((j : ℤ) - (i : ℤ) : ℤ) : ℝ) / 24) +
      ∑ k ∈ range 769, kernel ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / 24) * ((d k : ℝ) / 512000) := by
  have hG : ∑ k ∈ range 769,
      kernel ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / 24) * ((d k : ℝ) / 512000) =
        (conv d kap (j + 167) : ℝ) / 15052800000 := by
    rw [conv_kap_eq hd0, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [kernel_nat]
    push_cast
    ring
  rw [hG, zScore_eq_min, kernel_nat]
  have h1' : (L : ℝ) ≤ conv d kap (j + 167) + 4991488 * kapSh i (j + 167) := by
    exact_mod_cast h1
  have h2' : (L : ℝ) ≤ conv d kap (j + 167) + 2495744 * kapSh i (j + 167) + 1907746713 := by
    exact_mod_cast h2
  rcases min_choice ((kapSh i (j + 167) : ℝ) / 29400)
      ((kapSh i (j + 167) : ℝ) / 29400 / 2 + cCharge) with h | h
  · rw [h]
    unfold sCoef
    linarith only [h1']
  · rw [h]
    unfold sCoef cCharge
    linarith only [h2']

/-- The grid energy in real terms. -/
theorem energy_real {d : ℕ → ℕ} (hd0 : ∀ k, 769 ≤ k → d k = 0) :
    ∑ j ∈ range 769, ∑ k ∈ range 769, (d j : ℝ) / 512000 * ((d k : ℝ) / 512000) *
        kernel ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / 24) =
      ((∑ j ∈ range 769, d j * conv d kap (j + 167) : ℕ) : ℝ) / (15052800000 * 512000) := by
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [conv_kap_eq hd0, Nat.cast_mul, Nat.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [kernel_nat]
  push_cast
  ring

theorem heights_cast (q : ℕ) : profileHeights.getD q 0 = (heights q : ℝ) := by
  unfold profileHeights heights
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> simp

/-- The profile at the grid node `m/24`, in units of `1/12000`. -/
theorem profile_node (m : ℕ) : profile ((m : ℝ) / 24) = (node m : ℝ) / 12000 := by
  rcases Nat.lt_or_ge m 108 with h | h
  · have hq : m / 12 ≤ 8 := by omega
    have hm : (m : ℝ) = 12 * ((m / 12 : ℕ) : ℝ) + ((m % 12 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod m 12).symm
    have hr : ((m % 12 : ℕ) : ℝ) < 12 := by exact_mod_cast Nat.mod_lt m (by norm_num)
    have hr0 : (0 : ℝ) ≤ ((m % 12 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h12 : ((12 - m % 12 : ℕ) : ℝ) = 12 - ((m % 12 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.mod_lt m (by norm_num)).le]
      norm_num
    rw [profile_piece hq (by linarith only [hm, hr0]) (by linarith only [hm, hr]), heights_cast,
      heights_cast]
    simp only [node, Nat.cast_add, Nat.cast_mul, h12]
    rw [hm]
    ring
  · have h108 : (108 : ℝ) ≤ m := by exact_mod_cast h
    rw [profile_far (by linarith only [h108]), node_eq_zero h]
    simp

/-- `12000·envelope(n)` at an integer offset. -/
def envZ (n : ℤ) : ℕ := if n < 0 then 0 else envN n.toNat

theorem envelope_eq (n : ℤ) : envelope n = (envZ n : ℝ) / 12000 := by
  unfold envelope envZ
  split_ifs with h
  · simp
  · have e : (max 0 (n - 2) : ℤ) = ((n.toNat - 2 : ℕ) : ℤ) := by omega
    rw [e, Int.cast_natCast, profile_node]
    rfl

/-- The endpoint weight at the centres `i ≤ 384`. -/
theorem psi_node {i : ℕ} (hi : i ≤ 384) :
    psi ((((i : ℕ) : ℤ) : ℝ) / 24) = (node i : ℝ) / 12000 := by
  rw [Int.cast_natCast]
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : (i : ℝ) ≤ 384 := by exact_mod_cast hi
  rw [psi_in (by linarith only [h0]) (by linarith only [h1]),
    profile_far (y := 32 - (i : ℝ) / 24) (by linarith only [h1]), add_zero, profile_node]

/-- The grid ordinate between two nodes, in units of `1/588000`. -/
theorem vGrid_nat (j i : ℕ) :
    vGrid ((j : ℤ) - i) = (vInt (max j i - min j i) : ℝ) / 588000 := by
  have hd : (max 0 (|(j : ℤ) - i| - 1) : ℤ) = ((max j i - min j i - 1 : ℕ) : ℤ) := by
    rcases le_total (j : ℤ) i with h | h
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  generalize max j i - min j i = m at hd
  unfold vGrid
  have hk := kernel_int ((m - 1 : ℕ) : ℤ)
  rw [Int.cast_natCast] at hk
  rw [hd, Int.cast_natCast, hk, abs_of_nonneg (Nat.cast_nonneg _)]
  rcases Nat.lt_or_ge m 2 with h | h
  · have h0 : m - 1 = 0 := by omega
    have hv : vInt m = 7644 := by
      unfold vInt
      omega
    rw [h0, hv]
    norm_num [cCharge]
  · have hne : ((m - 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne]
    rcases Nat.le_total m 169 with h' | h'
    · have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hm' : (m : ℝ) ≤ 169 := by exact_mod_cast h'
      have hv : (vInt m : ℝ) = min 7644 (170 * (169 - (m : ℝ))) := by
        unfold vInt
        rw [max_eq_left (by omega : 1 ≤ m)]
        push_cast [Nat.cast_sub h']
        rfl
      rw [hc, max_eq_right (by linarith only [hm']), hv]
      unfold cCharge
      rcases le_total (170 * (169 - (m : ℝ))) 7644 with hle | hle
      · rw [min_eq_right hle, min_eq_right (by linarith only [hle])]
        ring
      · rw [min_eq_left hle, min_eq_left (by linarith only [hle])]
        norm_num
    · have hc : (168 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 168 ≤ m - 1)
      have hv : vInt m = 0 := by
        unfold vInt
        omega
      rw [max_eq_left (by linarith only [hc]), hv]
      norm_num [cCharge]

/-- The two guard tests bound the correlation with every translate of the envelope in both
orientations. -/
theorem overlap_nat {p : ℕ → ℕ} {OV : ℕ} (hp0 : ∀ k, 769 ≤ k → p k = 0)
    (hL : ∀ t < 879, conv p envN t ≤ OV) (hR : ∀ t < 879, conv p envR t ≤ OV)
    (right : Bool) (k : ℤ) :
    ∑ j ∈ range 769, p j * envZ (if right then (j : ℤ) - k else k - j) ≤ OV := by
  cases right
  · simp only [Bool.false_eq_true, if_false]
    rcases lt_or_ge k 0 with hk | hk
    · rw [sum_eq_zero fun j _ => by
        unfold envZ
        rw [if_pos (by omega), mul_zero]]
      exact Nat.zero_le _
    rcases lt_or_ge k 879 with hk' | hk'
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      refine le_trans (le_of_eq ?_) (hL t (by omega))
      rw [conv_eq_sum_range]
      have h₁ : ∑ j ∈ range 769, p j * envZ ((t : ℤ) - j) =
          ∑ j ∈ range (769 + (t + 1)), p j * envZ ((t : ℤ) - j) :=
        sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => by
          rw [hp0 j (by simpa using hj), zero_mul]
      have h₂ : ∑ j ∈ range (t + 1), p j * envN (t - j) =
          ∑ j ∈ range (769 + (t + 1)), p j * envZ ((t : ℤ) - j) := by
        rw [← sum_subset (range_subset_range.mpr (by omega : t + 1 ≤ 769 + (t + 1)))
          fun j _ hj => by
            have hj' : t + 1 ≤ j := by simpa using hj
            unfold envZ
            rw [if_pos (by omega), mul_zero]]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        have e : ((t : ℤ) - j).toNat = t - j := by omega
        unfold envZ
        rw [if_neg (by omega), e]
      rw [h₁, h₂]
    · rw [sum_eq_zero fun j hj => by
        have := mem_range.mp hj
        unfold envZ
        rw [if_neg (by omega), envN_eq_zero (by omega), mul_zero]]
      exact Nat.zero_le _
  · simp only [if_true]
    rcases lt_or_ge k (-109) with hk | hk
    · rw [sum_eq_zero fun j _ => by
        unfold envZ
        rw [if_neg (by omega), envN_eq_zero (by omega), mul_zero]]
      exact Nat.zero_le _
    rcases lt_or_ge 768 k with hk' | hk'
    · rw [sum_eq_zero fun j hj => by
        have := mem_range.mp hj
        unfold envZ
        rw [if_pos (by omega), mul_zero]]
      exact Nat.zero_le _
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k + 109)
      refine le_trans (le_of_eq ?_) (hR t (by omega))
      rw [conv_eq_sum_range]
      have h₁ : ∑ j ∈ range 769, p j * envZ ((j : ℤ) - k) =
          ∑ j ∈ range (769 + (t + 1)), p j * envZ ((j : ℤ) - k) :=
        sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => by
          rw [hp0 j (by simpa using hj), zero_mul]
      have h₂ : ∑ j ∈ range (t + 1), p j * envR (t - j) =
          ∑ j ∈ range (769 + (t + 1)), p j * envZ ((j : ℤ) - k) := by
        rw [← sum_subset (range_subset_range.mpr (by omega : t + 1 ≤ 769 + (t + 1)))
          fun j _ hj => by
            have hj' : t + 1 ≤ j := by simpa using hj
            unfold envZ
            rw [if_neg (by omega), envN_eq_zero (by omega), mul_zero]]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        unfold envR envZ
        by_cases hjk : k ≤ j
        · have e : ((j : ℤ) - k).toNat = 109 - (t - j) := by omega
          rw [if_pos (by omega), if_neg (by omega), e]
        · rw [if_neg (by omega), if_pos (by omega)]
      rw [h₁, h₂]

/-- The sum of the squares of the envelope. -/
theorem sum_sq_envelope :
    ∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2 = 4043769800 / 12000 ^ 2 := by
  have hN : ∑ n ∈ range 110, envN n ^ 2 = 4043769800 := by decide +kernel
  have h := sum_Icc_int_eq_range 109 fun n => envelope n ^ 2
  have e : ∑ n ∈ range (109 + 1), envelope (n : ℤ) ^ 2 =
      ((∑ n ∈ range 110, envN n ^ 2 : ℕ) : ℝ) / 12000 ^ 2 := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [envelope_eq]
    unfold envZ
    rw [if_neg (by omega), Int.toNat_natCast]
    push_cast
    ring
  rw [e, hN] at h
  exact_mod_cast h

/-- A successful test gives the charge vector and the level of `GridCertificate` at the
centre `i`. -/
theorem certificate_of_check {i L OV A : ℕ} (hi : i ≤ 384) (h : gridCheck i L OV A = true) :
    ∃ (a : ℤ → ℝ) (l : ℝ), 0 ≤ l ∧
      (∀ j ∈ Icc (0 : ℤ) 768, l ≤ sCoef * zScore (((j - (i : ℤ) : ℤ) : ℝ) / 24) +
        ∑ j' ∈ Icc (0 : ℤ) 768, kernel (((j - j' : ℤ) : ℝ) / 24) * a j') ∧
      ∀ (right : Bool) (k : ℤ),
        32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 +
            ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
              a j * a j' * kernel (((j - j' : ℤ) : ℝ) / 24) +
            2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
              a j * (vGrid (j - (i : ℤ)) * envelope (if right then j - k else k - j)) +
            sCoef ^ 2 * cCharge ^ 2 * (∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2) / (192 / 25) <
          2 * (31 - 1 / 10 ^ 5) * l + 2 * cCharge * sCoef ^ 2 * psi ((((i : ℕ) : ℤ) : ℝ) / 24) := by
  obtain ⟨-, ha0, h1, h2, hoL, hoR, hfin⟩ := facts_of_check hi h
  refine ⟨fun j => (digit 96 A j.toNat : ℝ) / 512000, (L : ℝ) / 15052800000, by positivity,
    ?_, ?_⟩
  · intro j hj
    rw [mem_Icc] at hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
    simp only [sum_nodes, Int.toNat_natCast]
    exact level_real ha0 (h1 n (by omega)) (h2 n (by omega))
  · intro right k
    simp only [sum_nodes, Int.toNat_natCast]
    have hSah : ∑ j ∈ range 769, (digit 96 A j : ℝ) / 512000 *
        (vGrid ((j : ℤ) - (i : ℤ)) * envelope (if right = true then (j : ℤ) - k else k - j)) ≤
          (OV : ℝ) / (512000 * 588000 * 12000) := by
      have hn := overlap_nat (p := wOf A i) (fun k hk => by
        unfold wOf
        rw [ha0 k hk, zero_mul]) hoL hoR right k
      have hr : ((∑ j ∈ range 769,
          wOf A i j * envZ (if right = true then (j : ℤ) - k else k - j) : ℕ) : ℝ) ≤ OV := by
        exact_mod_cast hn
      have he : ∑ j ∈ range 769, (digit 96 A j : ℝ) / 512000 *
          (vGrid ((j : ℤ) - (i : ℤ)) * envelope (if right = true then (j : ℤ) - k else k - j)) =
            ((∑ j ∈ range 769,
              wOf A i j * envZ (if right = true then (j : ℤ) - k else k - j) : ℕ) : ℝ) /
              (512000 * 588000 * 12000) := by
        rw [Nat.cast_sum, sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [vGrid_nat, envelope_eq]
        unfold wOf
        push_cast
        ring
      rw [he]
      exact div_le_div_of_nonneg_right hr (by norm_num)
    have hf : (37438679161447224622276 : ℝ) +
        140625 * ((∑ k ∈ range 769, digit 96 A k * conv (digit 96 A) kap (k + 167) : ℕ) : ℝ) +
          5849400 * (OV : ℝ) < 4463998560000 * (L : ℝ) + 223183472530636800 * (node i : ℝ) := by
      exact_mod_cast hfin
    rw [energy_real ha0, sum_sq_envelope, psi_node hi]
    simp only [sCoef, cCharge]
    linarith only [hSah, hf]

end ErdosSwarm.Erdos530Gap103
