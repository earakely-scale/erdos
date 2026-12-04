import ErdosSwarm.Erdos530Gap428.Packed
import ErdosSwarm.Erdos530Gap428.RowOrdinate

/-!
# The nodal inequalities of one cell as one bitwise test

With 96-bit digits, the 3,782 charges of a cell are one number `A`, and the
potentials at all nodes are digits 1343, …, 5124 of the product of `A` with
the packed kernel (`pot_eq_conv`, `ev_mul_ev`). `nodal_of_guard` reads the
lower nodal inequalities of `row_of_facts` off one guard-bit test.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset Packed

/-- The integer kernel, centered at index 1343. -/
def wsh (t : ℕ) : ℕ := wHat (gapN t 1343)

theorem wHat_eq_zero {m : ℕ} (hm : 1344 ≤ m) : wHat m = 0 := by
  unfold wHat
  omega

theorem wHat_le (m : ℕ) : wHat m ≤ 2 ^ 31 := by
  unfold wHat
  norm_num
  omega

theorem wsh_eq_zero {t : ℕ} (ht : 2687 ≤ t) : wsh t = 0 :=
  wHat_eq_zero (by unfold gapN; omega)

/-- The packed kernel: each tent of half-width `d` is the square of a repunit
with `d` digits, moved to the common center 1343. -/
def kernelK : ℕ :=
  let u (d : ℕ) : ℕ := (2 ^ (96 * d) - 1) / (2 ^ 96 - 1)
  let t (c d : ℕ) : ℕ := c * (2 ^ (96 * (1344 - d)) * (u d * u d))
  t 134 1344 + t 1346 672 + t 6472 336 + t 20048 168 + t 58880 84 + t 179040 42 +
    t 104160 14 + t 1121433600 1

theorem kernelK_eq : kernelK = ev 96 wsh 2687 := by
  have h : evAcc 96 wsh 2687 0 = kernelK := by decide +kernel
  rw [← h, evAcc_zero]

/-- The potential at node `j` is the coefficient `j + 1343` of the product. -/
theorem pot_eq_conv {a : ℕ → ℕ} (ha : ∀ k, 3782 ≤ k → a k = 0) (j : ℕ) :
    pot a j = conv a wsh (j + 1343) := by
  rw [conv_eq_sum_range, pot]
  have h₁ : ∑ k ∈ range 3782, a k * wHat (gapN j k) =
      ∑ k ∈ range (3782 + (j + 1343 + 1)), a k * wHat (gapN j k) :=
    sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => by
      rw [ha k (by simpa using hk), zero_mul]
  have h₂ : ∑ k ∈ range (j + 1343 + 1), a k * wsh (j + 1343 - k) =
      ∑ k ∈ range (3782 + (j + 1343 + 1)), a k * wHat (gapN j k) := by
    rw [← sum_subset (range_subset_range.mpr (by omega : j + 1343 + 1 ≤ 3782 + (j + 1343 + 1)))
      fun k _ hk => by
        have hk' : j + 1343 + 1 ≤ k := by simpa using hk
        rw [wHat_eq_zero (by unfold gapN; omega), mul_zero]]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have : gapN (j + 1343 - k) 1343 = gapN j k := by unfold gapN; omega
    rw [wsh, this]
  rw [h₁, h₂]

theorem conv_wsh_le {a : ℕ → ℕ} (ha : ∀ k, a k < 2 ^ 24) {t : ℕ} (ht : t < 6469) :
    conv a wsh t ≤ 6469 * (2 ^ 24 * 2 ^ 31) :=
  le_trans (conv_le (fun k => (ha k).le) (fun k => wHat_le _) t)
    (Nat.mul_le_mul_right _ (by omega))

/-- The low digits of the product of the packed charges and the packed kernel. -/
theorem prod_eq {a : ℕ → ℕ} {A K : ℕ} (ha0 : ∀ k, 3782 ≤ k → a k = 0)
    (ha : ∀ k, a k < 2 ^ 24) (hA : A = ev 96 a 3782) (hK : K = ev 96 wsh 2687) :
    A * K % 2 ^ (96 * 5125) = ev 96 (conv a wsh) 5125 := by
  rw [hA, hK, ev_mul_ev 96 ha0 (fun k hk => wsh_eq_zero hk) (le_refl 6469)]
  exact ev_mod (fun k hk => lt_of_le_of_lt (conv_wsh_le ha hk) (by norm_num)) (by norm_num)

/-- One guard-bit test gives the lower nodal inequality at every node. -/
theorem nodal_of_guard {a numsh : ℕ → ℕ} {A K NUM thr : ℕ}
    (ha0 : ∀ k, 3782 ≤ k → a k = 0) (ha : ∀ k, a k < 2 ^ 24) (hA : A = ev 96 a 3782)
    (hK : K = ev 96 wsh 2687)
    (hnum : ∀ t, numsh t < 2 ^ 70) (hNUM : NUM = ev 96 numsh 5125) (hthr : thr < 2 ^ 95)
    (h : (5432 * (A * K % 2 ^ (96 * 5125)) + 134400 * NUM +
          2 ^ 95 * ((2 ^ (96 * 5125) - 1) / (2 ^ 96 - 1)) -
          2 ^ (96 * 1343) * (thr * ((2 ^ (96 * 3782) - 1) / (2 ^ 96 - 1)))) &&&
        (2 ^ 95 * ((2 ^ (96 * 5125) - 1) / (2 ^ 96 - 1))) =
      2 ^ 95 * ((2 ^ (96 * 5125) - 1) / (2 ^ 96 - 1)))
    {j : ℕ} (hj : j < 3782) : thr ≤ 134400 * numsh (j + 1343) + 5432 * pot a j := by
  have hconv : ∀ t, t < 6469 → conv a wsh t ≤ 6469 * (2 ^ 24 * 2 ^ 31) := fun t ht =>
    conv_wsh_le ha ht
  have hX := prod_eq ha0 ha hA hK
  have hg : ev 96 (fun t => 5432 * conv a wsh t + 134400 * numsh t) 5125 =
      5432 * (A * K % 2 ^ (96 * 5125)) + 134400 * NUM := by
    rw [ev_add, ev_const_mul, ev_const_mul, hX, hNUM]
  have hG : ev 96 (fun _ => 2 ^ (96 - 1)) 5125 =
      2 ^ 95 * ((2 ^ (96 * 5125) - 1) / (2 ^ 96 - 1)) := by
    rw [← ev_one 96 5125 (by norm_num), ← ev_const_mul]
    exact ev_congr fun k _ => by norm_num
  have hf : ev 96 (fun t => if 1343 ≤ t then thr else 0) (1343 + 3782) =
      2 ^ (96 * 1343) * (thr * ((2 ^ (96 * 3782) - 1) / (2 ^ 96 - 1))) := by
    have e : ev 96 (fun _ => thr) 3782 = thr * ev 96 (fun _ => 1) 3782 := by
      rw [← ev_const_mul]
      exact ev_congr fun k _ => (mul_one thr).symm
    rw [ev_shift 96 (fun _ => thr) 1343 3782, e, ev_one 96 3782 (by norm_num)]
  have key := le_of_guard (B := 96) (n := 5125) (by norm_num)
    (f := fun t => if 1343 ≤ t then thr else 0)
    (g := fun t => 5432 * conv a wsh t + 134400 * numsh t)
    (fun k _ => by
      show (if 1343 ≤ k then thr else 0) < 2 ^ (96 - 1)
      split_ifs
      · exact hthr
      · norm_num)
    (fun k hk => by
      have h₁ := hconv k (by omega)
      have h₂ := hnum k
      show 5432 * conv a wsh k + 134400 * numsh k < 2 ^ (96 - 1)
      norm_num at h₁ h₂ ⊢
      omega)
    (by rw [hg, hG, hf]; exact h) (j := j + 1343) (by omega)
  simp only [show 1343 ≤ j + 1343 by omega, if_true] at key
  rw [pot_eq_conv ha0]
  omega

end ErdosSwarm.Erdos530Gap428
