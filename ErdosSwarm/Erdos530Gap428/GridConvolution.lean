import ErdosSwarm.Erdos530Gap428.Data

/-!
# Prefix evaluation of the grid potential for the 1/135 row of Erdős #530

`gridPotential a j` is a sum over all 3,782 nodes of signed dyadic charges
against the eight tents of the row. With the prefix arrays
`P n = ∑ k < n, a k` and `H n = ∑ k < n, k · a k`, each tent of width `d`
contributes `∑ k, (d - |j - k|)₊ a k`, which splits at `j` into the index
ranges `[max(0, j + 1 - d), j + 1)` and `[j + 1, min(3782, j + d))`.
On each range the tent is affine in `k`, so four prefix differences give its
sum. This is step 6 of the plan in `Plan.lean` and needs no other step.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset

/-- The charges as a sequence on ℕ, zero from the last node on. -/
private def ext (a : Node → ℤ) (k : ℕ) : ℤ :=
  if h : k < 3782 then a ⟨k, h⟩ else 0

private theorem ext_of_le {a : Node → ℤ} {k : ℕ} (hk : 3782 ≤ k) : ext a k = 0 := by
  simp [ext, Nat.not_lt.mpr hk]

private theorem ext_val (a : Node → ℤ) (k : Node) : ext a k.val = a k := by
  simp [ext, k.isLt]

/-- Both recurrences, read on plain indices. -/
private theorem prefix_eq (a : Node → ℤ) (P H : PrefixIndex → ℤ)
    (hzero : P 0 = 0 ∧ H 0 = 0)
    (hstep : ∀ k : Node, P k.succ = P k.castSucc + a k ∧
      H k.succ = H k.castSucc + (k.val : ℤ) * a k) :
    ∀ n (hn : n < 3783),
      P ⟨n, hn⟩ = ∑ k ∈ range n, ext a k ∧
        H ⟨n, hn⟩ = ∑ k ∈ range n, (k : ℤ) * ext a k := by
  intro n
  induction n with
  | zero =>
    intro hn
    simpa using hzero
  | succ n ih =>
    intro hn
    have hn' : n < 3782 := by omega
    obtain ⟨hP, hH⟩ := ih (by omega)
    obtain ⟨sP, sH⟩ := hstep ⟨n, hn'⟩
    have e₁ : (⟨n, hn'⟩ : Node).succ = (⟨n + 1, hn⟩ : PrefixIndex) := rfl
    have e₂ : (⟨n, hn'⟩ : Node).castSucc = (⟨n, by omega⟩ : PrefixIndex) := rfl
    rw [e₁, e₂] at sP sH
    have ea : ext a n = a ⟨n, hn'⟩ := ext_val a ⟨n, hn'⟩
    rw [sum_range_succ, sum_range_succ, sP, sH, hP, hH, ea]
    exact ⟨rfl, rfl⟩

/-- A sum of a sequence vanishing from 3782 on does not see the clipping. -/
private theorem sum_range_min {f : ℕ → ℤ} (hf : ∀ k, 3782 ≤ k → f k = 0) (n : ℕ) :
    ∑ k ∈ range (min n 3782), f k = ∑ k ∈ range n, f k := by
  refine sum_subset (range_subset_range.mpr (min_le_left _ _)) fun k hk hk' => hf k ?_
  simp only [mem_range, lt_min_iff, not_and, not_lt] at hk hk'
  exact hk' hk

private theorem clipped_P (a : Node → ℤ) (P H : PrefixIndex → ℤ)
    (hzero : P 0 = 0 ∧ H 0 = 0)
    (hstep : ∀ k : Node, P k.succ = P k.castSucc + a k ∧
      H k.succ = H k.castSucc + (k.val : ℤ) * a k) (n : ℕ) :
    clipped P n = ∑ k ∈ range n, ext a k := by
  rw [clipped, (prefix_eq a P H hzero hstep _ _).1]
  exact sum_range_min (fun k hk => ext_of_le hk) n

private theorem clipped_H (a : Node → ℤ) (P H : PrefixIndex → ℤ)
    (hzero : P 0 = 0 ∧ H 0 = 0)
    (hstep : ∀ k : Node, P k.succ = P k.castSucc + a k ∧
      H k.succ = H k.castSucc + (k.val : ℤ) * a k) (n : ℕ) :
    clipped H n = ∑ k ∈ range n, (k : ℤ) * ext a k := by
  rw [clipped, (prefix_eq a P H hzero hstep _ _).2]
  exact sum_range_min (fun k hk => by simp [ext_of_le hk]) n

/-- The integer tent of width `d` centered at `j`. -/
private def tent (d j k : ℕ) : ℤ := max ((d : ℤ) - |(j : ℤ) - k|) 0

/-- The four prefix differences sum one tent against any sequence. -/
private theorem tentSum_eq (f : ℕ → ℤ) (d j : ℕ) (hd : 0 < d) :
    tentSum (fun n => ∑ k ∈ range n, f k) (fun n => ∑ k ∈ range n, (k : ℤ) * f k) d j =
      ∑ k ∈ range (j + d), tent d j k * f k := by
  have hlm : j + 1 - d ≤ j + 1 := Nat.sub_le _ _
  have hmr : j + 1 ≤ j + d := by omega
  have left : ∑ k ∈ range (j + 1 - d), tent d j k * f k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hk' : k + d < j + 1 := by have := mem_range.mp hk; omega
    have : tent d j k = 0 := by
      unfold tent
      rw [abs_of_nonneg (by omega)]
      omega
    rw [this, zero_mul]
  have mid : ∑ k ∈ Ico (j + 1 - d) (j + 1), tent d j k * f k =
      ((d : ℤ) - j) * ((∑ k ∈ range (j + 1), f k) - ∑ k ∈ range (j + 1 - d), f k) +
        ((∑ k ∈ range (j + 1), (k : ℤ) * f k) - ∑ k ∈ range (j + 1 - d), (k : ℤ) * f k) := by
    rw [← sum_Ico_eq_sub _ hlm, ← sum_Ico_eq_sub _ hlm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hk
    have : tent d j k = (d : ℤ) - j + k := by
      unfold tent
      rw [abs_of_nonneg (by omega)]
      omega
    rw [this]
    ring
  have right : ∑ k ∈ Ico (j + 1) (j + d), tent d j k * f k =
      ((d : ℤ) + j) * ((∑ k ∈ range (j + d), f k) - ∑ k ∈ range (j + 1), f k) -
        ((∑ k ∈ range (j + d), (k : ℤ) * f k) - ∑ k ∈ range (j + 1), (k : ℤ) * f k) := by
    rw [← sum_Ico_eq_sub _ hmr, ← sum_Ico_eq_sub _ hmr, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hk
    have : tent d j k = (d : ℤ) + j - k := by
      unfold tent
      rw [abs_of_nonpos (by omega)]
      omega
    rw [this]
    ring
  have split : ∑ k ∈ range (j + d), tent d j k * f k =
      ∑ k ∈ range (j + 1 - d), tent d j k * f k +
        ∑ k ∈ Ico (j + 1 - d) (j + 1), tent d j k * f k +
          ∑ k ∈ Ico (j + 1) (j + d), tent d j k * f k := by
    rw [sum_range_add_sum_Ico _ hlm, sum_range_add_sum_Ico _ hmr]
  rw [split, left, mid, right, tentSum]
  ring

/-- One tent, summed over the nodes. -/
private theorem node_sum_tent (a : Node → ℤ) (d : ℕ) (j : Node) :
    ∑ k : Node, a k * tent d j.val k.val =
      ∑ k ∈ range (j.val + d), tent d j.val k * ext a k := by
  have h₁ : ∑ k : Node, a k * tent d j.val k.val =
      ∑ k ∈ range 3782, tent d j.val k * ext a k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => tent d j.val k * ext a k) 3782]
    exact sum_congr rfl fun k _ => by rw [ext_val, mul_comm]
  have h₂ : ∑ k ∈ range 3782, tent d j.val k * ext a k =
      ∑ k ∈ range (max 3782 (j.val + d)), tent d j.val k * ext a k := by
    refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun k _ hk => ?_
    rw [ext_of_le (by simpa using hk), mul_zero]
  have h₃ : ∑ k ∈ range (j.val + d), tent d j.val k * ext a k =
      ∑ k ∈ range (max 3782 (j.val + d)), tent d j.val k * ext a k := by
    refine sum_subset (range_subset_range.mpr (le_max_right _ _)) fun k _ hk => ?_
    have hk' : j.val + d ≤ k := by simpa using hk
    have : tent d j.val k = 0 := by
      unfold tent
      rw [abs_of_nonpos (by omega)]
      omega
    rw [this, zero_mul]
  rw [h₁, h₂, h₃]

/-- The rational tent at two nodes is the integer tent divided by its width. -/
private theorem tent_cast (d : ℕ) (hd : 0 < d) (j k : Node) :
    max (1 - 28 * |node j - node k| / (d : ℚ)) 0 = (tent d j.val k.val : ℚ) / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have e : node j - node k = (((j.val : ℤ) - k.val : ℤ) : ℚ) / 28 := by
    simp only [node]
    push_cast
    ring
  have e' : 1 - 28 * |node j - node k| / (d : ℚ) =
      ((((d : ℤ) - |(j.val : ℤ) - k.val| : ℤ) : ℚ)) / d := by
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 28)]
    push_cast
    field_simp
  rw [e', tent, Int.cast_max, Int.cast_zero]
  rcases le_total ((((d : ℤ) - |(j.val : ℤ) - k.val| : ℤ) : ℚ)) 0 with h | h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hd'.le), zero_div]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hd'.le)]

/-- The kernel as one sum over the tents. -/
private theorem W_eq (v : ℚ) :
    W v = (windows.map fun w : ℕ × ℚ × ℚ =>
      (w.2.1 + w.2.2) * max (1 - 28 * |v| / (w.1 : ℚ)) 0).sum := by
  simp only [W, weight, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  obtain ⟨d, p, n⟩ := w
  simp only [if_true, Bool.false_eq_true, if_false, Rat.cast_id]
  ring

private theorem sum_mul_list_sum {ι : Type*} (t : Finset ι) (c : ι → ℚ)
    (L : List (ℕ × ℚ × ℚ)) (f : ι → ℕ × ℚ × ℚ → ℚ) :
    ∑ k ∈ t, c k * (L.map (f k)).sum = (L.map fun w => ∑ k ∈ t, c k * f k w).sum := by
  induction L with
  | nil => simp
  | cons w L ih => simp [mul_add, sum_add_distrib, ih]

private theorem windows_pos : ∀ w ∈ windows, 0 < w.1 := by
  simp [windows]

/-- Two integer prefix arrays evaluate the grid potential at every node.
`P` holds the partial sums of the charges and `H` those of index times charge;
each of the eight tents then costs four prefix differences. -/
theorem grid_convolution (a : Node → ℤ) (P H : PrefixIndex → ℤ)
    (hzero : P 0 = 0 ∧ H 0 = 0)
    (hstep : ∀ k : Node, P k.succ = P k.castSucc + a k ∧
      H k.succ = H k.castSucc + (k.val : ℤ) * a k) (j : Node) :
    prefixPotential P H j = gridPotential a j := by
  have hP : clipped P = fun n => ∑ k ∈ range n, ext a k :=
    funext (clipped_P a P H hzero hstep)
  have hH : clipped H = fun n => ∑ k ∈ range n, (k : ℤ) * ext a k :=
    funext (clipped_H a P H hzero hstep)
  simp only [gridPotential, W_eq, prefixPotential, hP, hH]
  rw [sum_mul_list_sum]
  refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
  obtain ⟨d, p, n⟩ := w
  have hd : 0 < d := windows_pos _ hw
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only
  rw [tentSum_eq _ d j.val hd, ← node_sum_tent a d j]
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [tent_cast d hd j k, charge]
  field_simp

end ErdosSwarm.Erdos530Gap428
