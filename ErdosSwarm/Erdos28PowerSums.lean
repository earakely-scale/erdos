import ErdosSwarm.Erdos28FiniteObstruction
import Mathlib.Analysis.PSeries

/-!
# Erdős Problem 28: only sets with convergent power sums matter

If every ordered representation count of `A ⊆ ℕ` is at most `B`, then the `(k + 1)²` ordered
pairs from the first `k + 1` elements of `A` have at most `2 a_k + 1` different sums, so
`(k + 1)² ≤ B (2 a_k + 1)`. Hence `∑_{a ∈ A} a^(-s)` converges for every `s > 1/2`.

A set with unbounded counts already has infinite limsup, because the count at `n` is at most
`n + 1`. So Problem 28 is equivalent to its restriction to sets whose power sums converge for
every exponent above `1/2`. This is only a reformulation: it does not decide Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- If all ordered representation counts are at most `B`, the first `k + 1` elements of `A`
satisfy `(k + 1)² ≤ B (2 a_k + 1)`. -/
theorem sq_le_mul_nth_of_sumRep_le {A : Set ℕ} (hA : A.Infinite) {B : ℕ}
    (hB : ∀ n, sumRep A n ≤ B) (k : ℕ) :
    (k + 1) ^ 2 ≤ B * (2 * Nat.nth (· ∈ A) k + 1) := by
  classical
  let F := (range (k + 1)).image (Nat.nth (· ∈ A))
  have hF : #F = k + 1 := by
    rw [card_image_of_injective _ (Nat.nth_injective (p := (· ∈ A)) hA), card_range]
  have hmem : ∀ x ∈ F, x ∈ A ∧ x ≤ Nat.nth (· ∈ A) k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨Nat.nth_mem_of_infinite (p := (· ∈ A)) hA i,
      (Nat.nth_strictMono (p := (· ∈ A)) hA).monotone (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  have h := card_le_mul_card_image_of_maps_to (s := F ×ˢ F) (f := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (2 * Nat.nth (· ∈ A) k + 1)) (fun p hp => by
      have h1 := (hmem _ (mem_product.mp hp).1).2
      have h2 := (hmem _ (mem_product.mp hp).2).2
      exact mem_range.mpr (by omega)) B (fun n _ => by
      refine le_trans (card_le_card fun p hp => ?_) ((sumRep_def A n).symm.le.trans (hB n))
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr hn, (hmem _ (mem_product.mp hp).1).1,
        (hmem _ (mem_product.mp hp).2).1⟩)
  rwa [card_product, hF, card_range, ← sq] at h

/-- A set with bounded ordered representation counts has convergent power sums for every
exponent above `1/2`. -/
theorem summable_rpow_neg_of_sumRep_le {A : Set ℕ} {B : ℕ} (hB : ∀ n, sumRep A n ≤ B) {s : ℝ}
    (hs : 1 / 2 < s) : Summable fun a : A => ((a : ℕ) : ℝ) ^ (-s) := by
  classical
  rcases A.finite_or_infinite with hfin | hinf
  · have := hfin.to_subtype
    exact Summable.of_finite
  have : Infinite A := hinf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  have he (k : ℕ) : Nat.nth (· ∈ A) k = e k :=
    congrFun (Nat.nth_eq_orderIsoOfNat (p := (· ∈ A)) hinf) k
  have hB0 : 0 < B := by
    have h := sq_le_mul_nth_of_sumRep_le hinf hB 0
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have hC : (0 : ℝ) < 3 * B := by positivity
  have key (k : ℕ) : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * B * ((e (k + 1) : ℕ) : ℝ) := by
    have h := sq_le_mul_nth_of_sumRep_le hinf hB (k + 1)
    rw [he] at h
    have h0 : (e 0 : ℕ) < e (k + 1) := e.strictMono (Nat.succ_pos k)
    have h1 : (k + 1) ^ 2 ≤ 3 * B * (e (k + 1) : ℕ) := calc
      (k + 1) ^ 2 ≤ (k + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ B * (2 * (e (k + 1) : ℕ) + 1) := h
      _ ≤ B * (3 * (e (k + 1) : ℕ)) := Nat.mul_le_mul_left B (by omega)
      _ = 3 * B * (e (k + 1) : ℕ) := by ring
    exact_mod_cast h1
  have h2 : Summable fun k : ℕ => (3 * B : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-(2 * s)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -(2 * s) < -1))).mul_left _
  have h3 : Summable fun k : ℕ => ((e (k + 1) : ℕ) : ℝ) ^ (-s) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle : (3 * B : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((e (k + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_two]
      exact (inv_mul_le_iff₀ hC).mpr (key k)
    calc ((e (k + 1) : ℕ) : ℝ) ^ (-s)
        ≤ ((3 * B : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = (3 * B : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-(2 * s)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk.le,
            Real.inv_rpow hC.le, Real.rpow_neg hC.le, inv_inv, mul_neg]
  have hall : Summable fun k : ℕ => ((e k : ℕ) : ℝ) ^ (-s) :=
    (summable_nat_add_iff 1).mp h3
  exact (e.toEquiv.summable_iff (f := fun a : A => ((a : ℕ) : ℝ) ^ (-s))).mp hall

/-- Problem 28 is equivalent to its restriction to sets whose power sums converge for every
exponent above `1/2`. -/
theorem erdos_28_iff_summable_rpow :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (∀ s : ℝ, 1 / 2 < s → Summable fun a : A => ((a : ℕ) : ℝ) ^ (-s)) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  classical
  refine ⟨fun h A hA _ => h A hA, fun h A hA => ?_⟩
  by_cases hbd : ∃ B, ∀ n, sumRep A n ≤ B
  · obtain ⟨B, hB⟩ := hbd
    exact h A hA fun s hs => summable_rpow_neg_of_sumRep_le hB hs
  push Not at hbd
  refine ENat.eq_top_iff_forall_ge.mpr fun m => le_limsup_of_frequently_le ?_
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn⟩ := hbd (m + N)
  have hle : sumRep A n ≤ n + 1 := by
    rw [sumRep_def]
    exact (card_filter_le _ _).trans_eq (Nat.card_antidiagonal n)
  exact ⟨n, by omega, by exact_mod_cast (by omega : m ≤ sumRep A n)⟩

end ErdosSwarm.Erdos28
