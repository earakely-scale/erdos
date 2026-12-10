import ErdosSwarm.Erdos530Gap94.Data

/-!
# The integer nodal test at a window of equal charges (Erdős #530, 0.94 plan)

A piece of brief G3 in `Erdos530Gap94/PLAN.md`, at the integer scale of `IntegerRow`.
The kernel numerators `kn r` vanish for `r ≥ 186` and the 371 values
`kn (Nat.dist 185 t)`, `t < 371`, sum to `kernelDen`. So if every charge within
distance 185 of an interior node `j` equals `D`, then `Kc j = kernelDen * D`, and the
first conjunct of `IntegerRow` holds at `j` for every center `i`.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset

namespace UnitWindowInt

private theorem kn_eq_zero {r : ℕ} (hr : 186 ≤ r) : kn r = 0 := by
  have h1 : 1 - r = 0 := by omega
  have h2 : 186 - r = 0 := by omega
  simp [kn, h1, h2]

private theorem kn_window_sum : ∑ t ∈ range 371, kn (Nat.dist 185 t) = kernelDen := by
  decide +kernel

/-- The plain kernel row sum at an interior node. -/
private theorem kn_row_sum {n : ℕ} (j : Nodes n) (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n) :
    ∑ k : Nodes n, kn (Nat.dist j.val k.val) = kernelDen := by
  rw [Fin.sum_univ_eq_sum_range (fun k => kn (Nat.dist j.val k)) (n + 1)]
  have hsub : Ico (j.val - 185) (j.val + 186) ⊆ range (n + 1) := by
    intro k hk
    simp only [mem_Ico] at hk
    simp only [mem_range]
    omega
  rw [← sum_subset hsub ?_]
  · rw [sum_Ico_eq_sum_range]
    have hlen : j.val + 186 - (j.val - 185) = 371 := by omega
    rw [hlen, ← kn_window_sum]
    refine sum_congr rfl fun t _ => ?_
    have hd : Nat.dist j.val (j.val - 185 + t) = Nat.dist 185 t := by
      unfold Nat.dist
      omega
    rw [hd]
  · intro k _ hk
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hk
    apply kn_eq_zero
    unfold Nat.dist
    omega

end UnitWindowInt

open UnitWindowInt in
/-- If every charge within distance 185 of an interior node `j` equals `D`, the integer
kernel potential at `j` is `kernelDen * D`. -/
theorem kc_eq_of_unit_window {n D : ℕ} (c : Nodes n → ℕ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = D) :
    ∑ k : Nodes n, kn (Nat.dist j.val k.val) * c k = kernelDen * D := by
  have h : ∀ k : Nodes n, kn (Nat.dist j.val k.val) * c k = kn (Nat.dist j.val k.val) * D := by
    intro k
    by_cases hk : Nat.dist j.val k.val ≤ 185
    · rw [hc k hk]
    · rw [kn_eq_zero (by omega), zero_mul, zero_mul]
  rw [sum_congr rfl fun k _ => h k, ← sum_mul, kn_row_sum j hl hr]

/-- The first conjunct of `IntegerRow` holds at a node whose radius-185 window carries
charge `D`, for every center `i`. -/
theorem integer_nodal_of_unit_window {n D : ℕ} (c : Nodes n → ℕ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = D) (i : ℕ) :
    2 * 82 ^ 2 * kernelDen * D ≤ 2 * 82 ^ 2 * (∑ k : Nodes n, kn (Nat.dist j.val k.val) * c k) +
      320 * D * (82 ^ 2 * kn (Nat.dist j.val i) + (81 - i) ^ 2 * bn (Nat.dist j.val i)) := by
  rw [kc_eq_of_unit_window c j hl hr hc, mul_assoc (2 * 82 ^ 2) kernelDen D]
  exact Nat.le_add_right _ _

end ErdosSwarm.Erdos530Gap94
