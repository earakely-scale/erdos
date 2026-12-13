import FormalConjectures.ErdosProblems.«792»

/-!
# Erdős #792: the Alon–Kleitman bound for sum-free subsets

Every set `A` of `N ≥ 1` positive integers has a sum-free subset `B` with `N + 1 ≤ 3 |B|`.

Proof. Put `m = 3k + 2` with `k = ∏ A - 1`, so `m = 3 ∏ A - 1` and every `a ∈ A` is a unit
modulo `m`. The middle third `M = {k+1, …, 2k+1}` of `ZMod m` is sum-free and has `k + 1`
elements. For a unit `a`, `x ↦ x a` permutes `ZMod m`, so `∑_x #{a ∈ A : x a ∈ M} = N (k+1)`.
The term `x = 0` is zero, so some `x ≠ 0` (there are `3k + 1` of them) has
`N (k+1) ≤ (3k+1) #{a ∈ A : x a ∈ M}`, which forces `N < 3 #{…}`.
The set `B = {a ∈ A : x a ∈ M}` is sum-free because `M` is.

* `exists_sumFree_of_isUnit`: the counting step for any `k` with `A` made of units mod `3k+2`.
* `alon_kleitman_of_pos`: the bound for every nonempty set of positive integers.
* `alon_kleitman : type_of% @_root_.Erdos792.erdos_792.variants.alon_kleitman`.
-/

namespace ErdosSwarm.Erdos792

open Finset

/-- `3k + 2` is never zero, so `ZMod (3k+2)` is finite with the usual `val`. -/
instance neZero_three_mul_add_two (k : ℕ) : NeZero (3 * k + 2) := ⟨by omega⟩

/-- The middle third `{k+1, …, 2k+1}` of `ZMod (3k+2)`. -/
def middleThird (k : ℕ) : Finset (ZMod (3 * k + 2)) :=
  (Icc (k + 1) (2 * k + 1)).image (fun i : ℕ => (i : ZMod (3 * k + 2)))

theorem mem_middleThird {k : ℕ} {r : ZMod (3 * k + 2)} :
    r ∈ middleThird k ↔ k + 1 ≤ r.val ∧ r.val ≤ 2 * k + 1 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    rw [mem_Icc] at hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · intro h
    exact mem_image.2 ⟨r.val, mem_Icc.2 h, ZMod.natCast_zmod_val r⟩

theorem card_middleThird (k : ℕ) : (middleThird k).card = k + 1 := by
  unfold middleThird
  rw [card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj hij
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    have := congrArg ZMod.val hij
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- The middle third is sum-free in `ZMod (3k+2)`, also with `r = s`. -/
theorem add_not_mem_middleThird {k : ℕ} {r s : ZMod (3 * k + 2)}
    (hr : r ∈ middleThird k) (hs : s ∈ middleThird k) : r + s ∉ middleThird k := by
  rw [mem_middleThird] at hr hs ⊢
  rw [ZMod.val_add]
  intro h
  by_cases hlt : r.val + s.val < 3 * k + 2
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem zero_not_mem_middleThird (k : ℕ) : (0 : ZMod (3 * k + 2)) ∉ middleThird k := by
  rw [mem_middleThird, ZMod.val_zero]
  omega

/-- For a unit `u`, exactly `k + 1` residues `x` have `x u` in the middle third. -/
theorem card_filter_mul_mem_middleThird {k : ℕ} (u : (ZMod (3 * k + 2))ˣ) :
      (univ.filter fun x : ZMod (3 * k + 2) => x * (u : ZMod (3 * k + 2)) ∈ middleThird k).card
      = k + 1 := by
  rw [← card_middleThird k]
  refine card_bij' (fun x _ => x * (u : ZMod (3 * k + 2)))
    (fun y _ => y * ((u⁻¹ : (ZMod (3 * k + 2))ˣ) : ZMod (3 * k + 2))) ?_ ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.1 hx).2
  · intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [mul_assoc, Units.inv_mul, mul_one]
    exact hy
  · intro x _
    rw [mul_assoc, Units.mul_inv, mul_one]
  · intro y _
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- The counting step: if every element of `A` is a unit modulo `3k+2`, some sum-free
`B ⊆ A` has `|A| (k+1) ≤ (3k+1) |B|`. -/
theorem exists_sumFree_of_isUnit (A : Finset ℤ) (k : ℕ)
    (hA : ∀ a ∈ A, IsUnit (a : ZMod (3 * k + 2))) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card * (k + 1) ≤ (3 * k + 1) * B.card := by
  set M := middleThird k
  set hits : ZMod (3 * k + 2) → ℕ :=
    fun x => (A.filter fun a : ℤ => x * ((a : ℤ) : ZMod (3 * k + 2)) ∈ M).card
  -- double counting over all residues `x`
  have htotal : ∑ x, hits x = A.card * (k + 1) := by
    simp only [hits, card_filter]
    rw [sum_comm]
    have hcol : ∀ a ∈ A,
        (∑ x : ZMod (3 * k + 2), if x * ((a : ℤ) : ZMod (3 * k + 2)) ∈ M then 1 else 0)
        = k + 1 := by
      intro a ha
      obtain ⟨u, hu⟩ := hA a ha
      rw [← hu, ← card_filter_mul_mem_middleThird u, card_filter]
    rw [sum_congr rfl hcol, sum_const, smul_eq_mul]
  have hzero : hits 0 = 0 := by
    simp only [hits, zero_mul, card_eq_zero, filter_eq_empty_iff]
    intro _ _
    exact zero_not_mem_middleThird k
  have herase : ∑ x ∈ univ.erase (0 : ZMod (3 * k + 2)), hits x = A.card * (k + 1) := by
    rw [← htotal, ← add_sum_erase _ _ (mem_univ (0 : ZMod (3 * k + 2))), hzero, zero_add]
  have hcard : (univ.erase (0 : ZMod (3 * k + 2))).card = 3 * k + 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hne : (univ.erase (0 : ZMod (3 * k + 2))).Nonempty := by
    rw [← card_pos, hcard]
    omega
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le hne
    (f := fun _ => A.card * (k + 1)) (g := fun x => (3 * k + 1) * hits x) (by
      rw [sum_const, hcard, smul_eq_mul, ← mul_sum, herase])
  refine ⟨A.filter fun a : ℤ => x * ((a : ℤ) : ZMod (3 * k + 2)) ∈ M, filter_subset _ _, ?_, hx⟩
  rw [isSumFree_iff]
  intro y hy z hz hyz
  rw [mem_coe, mem_filter] at hy hz hyz
  have h := add_not_mem_middleThird hy.2 hz.2
  rw [← mul_add] at h
  push_cast at hyz
  exact h hyz.2

/-- Alon–Kleitman: every nonempty set `A` of positive integers has a sum-free subset `B`
with `|A| + 1 ≤ 3 |B|`. -/
theorem alon_kleitman_of_pos (A : Finset ℤ) (h_positive : ∀ a ∈ A, 0 < a)
    (h_ne : A.Nonempty) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  set P : ℕ := ∏ a ∈ A, a.toNat
  have hP : 0 < P := prod_pos fun a ha => by have := h_positive a ha; omega
  set k := P - 1
  have hunit : ∀ a ∈ A, IsUnit (a : ZMod (3 * k + 2)) := by
    intro a ha
    have ha0 := h_positive a ha
    have hdvd : a.toNat ∣ P := dvd_prod_of_mem _ ha
    have hcast : (a : ZMod (3 * k + 2)) = ((a.toNat : ℕ) : ZMod (3 * k + 2)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0.le]
    refine isUnit_iff_exists_inv.2 ⟨((3 * (P / a.toNat) : ℕ) : ZMod (3 * k + 2)), ?_⟩
    rw [hcast, ← Nat.cast_mul]
    have h3 : a.toNat * (3 * (P / a.toNat)) = (3 * k + 2) + 1 := by
      rw [Nat.mul_left_comm, Nat.mul_div_cancel' hdvd]
      omega
    rw [h3, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  obtain ⟨B, hB, hfree, hle⟩ := exists_sumFree_of_isUnit A k hunit
  refine ⟨B, hB, hfree, ?_⟩
  have hN : 0 < A.card := card_pos.2 h_ne
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

/-- Erdős #792, `variants.alon_kleitman`, exactly as stated upstream. -/
theorem alon_kleitman : type_of% @_root_.Erdos792.erdos_792.variants.alon_kleitman := by
  intro A h_positive h_card
  exact alon_kleitman_of_pos A h_positive (card_pos.1 (by omega))

end ErdosSwarm.Erdos792
