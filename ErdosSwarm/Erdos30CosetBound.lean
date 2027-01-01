import ErdosSwarm.Erdos530SidonTranslate
import Mathlib

/-!
# Discrepancy of a perfect difference set on a coset

For the unit sieve in Erdős #30 we need each residue class, including
nonzero classes. A centered kernel indicator in Cauchy-Schwarz recovers
the factor 1 − 1/d even for a small quotient of order d.
-/

namespace ErdosSwarm.Erdos30

open Finset Erdos530SidonTranslate

private theorem centered_bound {G : Type*} [Fintype G] [Nonempty G]
    (U : Finset G) (hu : 0 < U.card) (F : G → ℝ) (c a Q : ℝ)
    (ha : a * Fintype.card G = U.card) (h1 : a ≤ 1)
    (hs : ∑ x, F x = 0) (hv : ∑ x, F x ^ 2 = Q * a * (1-a) * Fintype.card G)
    (hc : ∀ x ∈ U, F x = c) (hQ : 0 ≤ Q) :
    |c| ≤ (1-a) * Real.sqrt Q := by
  classical
  let g (x : G) := (if x ∈ U then (1 : ℝ) else 0) - a
  have sum_if (b : ℝ) : (∑ x : G, if x ∈ U then b else 0) = U.card * b := by
    rw [← sum_filter, show univ.filter (· ∈ U) = U by ext; simp, sum_const, nsmul_eq_mul]
  have hfg : ∑ x, F x * g x = U.card * c := by
    have h (x : G) : F x * g x = (if x ∈ U then c else 0) - a * F x := by
      unfold g
      split
      · rename_i hx
        rw [hc x hx]
        ring
      · ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_if, ← mul_sum, hs, mul_zero, sub_zero]
  have hgg : ∑ x, g x ^ 2 = U.card * (1-a) := by
    have h (x : G) : g x ^ 2 = (if x ∈ U then 1-2*a else 0) + a^2 := by
      unfold g
      split <;> ring
    simp_rw [h]
    rw [sum_add_distrib, sum_if, sum_const, card_univ, nsmul_eq_mul, ← ha]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ F g
  rw [hfg, hgg, hv, ← mul_assoc, mul_right_comm Q a, mul_assoc Q, ← ha] at h
  have hp : (0 : ℝ) < U.card := by exact_mod_cast hu
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr h1) (Real.sqrt_nonneg Q))
  rw [sq_abs, mul_pow, Real.sq_sqrt hQ]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← ha]
  nlinarith only [h]

/-- Sharp discrepancy for a fiber of any finite quotient map. -/
theorem perfect_coset_bound {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (f : G →+ H) (hf : Function.Surjective f) (r : H)
    (S : Finset G) (hS : IsSidon (S : Set G)) (hD : missingDifferences S = ∅) :
    |((S.filter fun x => f x = r).card : ℝ) - S.card / (Fintype.card H : ℝ)| ≤
      (1 - 1 / (Fintype.card H : ℝ)) * Real.sqrt (S.card - 1) := by
  classical
  let I (b : H) := univ.filter fun x => f x = b
  have hi (x : G) (b : H) : x ∈ I b ↔ f x = b := by simp [I]
  have eq (b : H) : (I b).card = (I 0).card := by
    obtain ⟨z,hz⟩ := hf b
    apply card_bij' (fun x _ => x-z) (fun x _ => x+z)
    · intro x hx
      simp [hi, (hi x b).mp hx, hz]
    · intro x hx
      simp [hi, (hi x 0).mp hx, hz]
    · exact fun _ _ => sub_add_cancel _ _
    · exact fun _ _ => add_sub_cancel_right _ _
  have hm : Fintype.card G = Fintype.card H * (I 0).card := by
    have h : (univ : Finset G).card = ∑ b : H, (I b).card :=
      card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
    simpa only [eq, sum_const, smul_eq_mul, card_univ] using h
  let a := 1 / (Fintype.card H : ℝ)
  have hp : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have ha : a * Fintype.card G = (I 0).card := by
    rw [hm, Nat.cast_mul]
    unfold a
    field_simp
  have hd : ((I r).card : ℝ) / Fintype.card G = a := by
    rw [eq, ← ha, mul_div_cancel_right₀ _ (by positivity)]
  let F (x : G) := (translateHits (I r) S x : ℝ) - S.card * a
  have hs : ∑ x, F x = 0 := by
    have h := expect_translateHits (I r) S
    rw [Fintype.expect_eq_sum_div_card, hd, div_eq_iff (by positivity)] at h
    unfold F
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h]
    ring
  have hv : ∑ x, F x ^ 2 = (S.card - 1 : ℝ) * a * (1-a) * Fintype.card G := by
    have h := translateVariance_eq_of_missing_empty (I r) S hS hD
    simp only [translateVariance, Fintype.expect_eq_sum_div_card, hd] at h
    exact (div_eq_iff (by positivity)).mp h
  by_cases hc : 0 < S.card
  swap
  · rw [card_eq_zero.mp (Nat.eq_zero_of_not_pos hc)]
    simp [Real.sqrt_eq_zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  refine centered_bound (I 0) (card_pos.mpr ⟨0, (hi _ _).mpr (map_zero f)⟩) F _ a _
    ha (div_le_self (by norm_num) hp) hs hv ?_ (sub_nonneg.mpr (by exact_mod_cast hc))
  intro x hx
  have he : translateHits (I r) S x = (S.filter fun y => f y = r).card := by
    rw [translateHits_eq_card_filter]
    simp only [hi, map_add, (hi x _).mp hx, zero_add]
  simp [F, he, a, div_eq_mul_inv]

/-- Every residue class modulo a divisor of the Singer modulus. -/
theorem perfect_residue_bound {q m : ℕ} [NeZero m] (hm : m = q^2+q+1)
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) (hk : S.card = q+1)
    {d : ℕ} (hd : d ∣ m) (a : ℕ) :
    |((S.filter fun x => x.val ≡ a [MOD d]).card : ℝ) - (q+1 : ℝ) / d| ≤
      (1 - 1 / (d : ℝ)) * Real.sqrt q := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos m)).ne'⟩
  have hD : missingDifferences S = ∅ := by
    have h := card_missingDifferences S hS
    rw [ZMod.card, hk] at h
    have hm' : (m : ℝ) = (q : ℝ)^2+q+1 := by exact_mod_cast hm
    push_cast at h
    apply card_eq_zero.mp
    exact_mod_cast (show ((missingDifferences S).card : ℝ) = 0 by linarith)
  have h := perfect_coset_bound (ZMod.castHom hd (ZMod d)).toAddMonoidHom
    (ZMod.castHom_surjective hd) (a : ZMod d) S hS hD
  have he (x : ZMod m) : (ZMod.castHom hd (ZMod d)).toAddMonoidHom x = (x.val : ZMod d) :=
    ZMod.cast_eq_val x
  simpa only [he,
    ZMod.natCast_eq_natCast_iff, hk, ZMod.card, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right] using h

end ErdosSwarm.Erdos30
