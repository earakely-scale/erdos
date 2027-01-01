import ErdosSwarm.Erdos30LongGaps
import ErdosSwarm.Erdos530SidonTranslate

/-!
# A positive proportion of long Singer gaps

If N empty windows of length L are spread over k gaps, at least
N/2 windows survive increasing L by ⌊N/(2k)⌋. Translation variance
bounds the number that can survive. The shift rank estimate then
gives a linear lower bound on k for any fixed even threshold ratio
strictly below two. This is partial progress toward Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset Erdos530SidonTranslate

/-- A second moment upper bound for the empty windows of a perfect
Sidon set. The input here does not require a trace parametrization. -/
theorem gapWindows_mul_length_le {m q : ℕ} [NeZero m] (hm : m = q^2+q+1)
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) (hc : S.card = q+1)
    {T : ℕ} (hT : T ≤ m) : (gapWindows S T).card * T ≤ q*m := by
  classical
  by_cases ht : T = 0
  · simp [ht]
  let I := (Ioc 0 T).image (fun j : ℕ => (j : ZMod m))
  have hi : I.card = T := by
    unfold I
    rw [card_image_of_injOn, Nat.card_Ioc, Nat.sub_zero]
    intro i hi j hj he
    have hv : ((i-1 : ℕ) : ZMod m) = ↑(j-1 : ℕ) := by
      change (i : ZMod m) = j at he
      rw [Nat.cast_sub (mem_Ioc.mp hi).1, Nat.cast_sub (mem_Ioc.mp hj).1, he]
    have := congrArg ZMod.val hv
    have hi' := mem_Ioc.mp hi
    have hj' := mem_Ioc.mp hj
    rw [ZMod.val_natCast_of_lt (by omega : i-1 < m), ZMod.val_natCast_of_lt
      (by omega : j-1 < m)] at this
    omega
  have hD : missingDifferences S = ∅ := by
    have h := card_missingDifferences S hS
    rw [ZMod.card, hc] at h
    have hmr : (m : ℝ) = (q : ℝ)^2 + q + 1 := by exact_mod_cast hm
    push_cast at h
    apply card_eq_zero.mp
    exact_mod_cast (show ((missingDifferences S).card : ℝ) = 0 by linarith)
  let a := (T : ℝ) / m
  let F (x : ZMod m) := ((translateHits I S x : ℝ) - (q+1)*a)^2
  have hvar : (∑ x, F x) / m = q*a*(1-a) := by
    have h := translateVariance_eq_of_missing_empty I S hS hD
    simp only [translateVariance, Fintype.expect_eq_sum_div_card, ZMod.card, hi, hc,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    exact h
  have hz (x) (hx : x ∈ gapWindows S T) : translateHits I S (-x) = 0 := by
    rw [translateHits_eq_card_filter_sub, card_eq_zero, filter_eq_empty_iff]
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [sub_neg_eq_add, add_comm]
    exact (mem_filter.mp hx).2 j hj
  have he : ((gapWindows S T).card : ℝ) * ((q+1)*a)^2 ≤ ∑ x, F x := by
    calc
      _ = ∑ x ∈ gapWindows S T, F (-x) := by
        rw [sum_congr rfl (g := fun _ => ((q+1)*a)^2)
          (fun x hx => by simp [F, hz x hx]), sum_const, nsmul_eq_mul]
      _ ≤ ∑ x : ZMod m, F (-x) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ = _ := Equiv.sum_comp (Equiv.neg _) F
  have hm' : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have ha : 0 < a := by have ht' := Nat.pos_of_ne_zero ht; unfold a; positivity
  have hm2 : (m : ℝ) ≤ ((q : ℝ)+1)^2 := by
    rw [hm]
    push_cast
    nlinarith
  have hfinal : ((gapWindows S T).card : ℝ) * T ≤ q*m := by
    apply le_of_mul_le_mul_right _ ha
    calc
      _ = ((gapWindows S T).card : ℝ) * (m * a^2) := by
        unfold a
        field_simp
      _ ≤ ((gapWindows S T).card : ℝ) * ((q+1)*a)^2 := by rw [mul_pow]; gcongr
      _ ≤ ∑ x, F x := he
      _ = q*a*(1-a)*m := (div_eq_iff hm'.ne').mp hvar
      _ ≤ _ := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (mul_nonneg hm'.le (sq_nonneg a))]
  exact_mod_cast hfinal

/-- Combining the lower bound for empty windows at L with the upper
bound at another scale gives a linear count of long gaps. -/
theorem long_gap_density {K : Type*} [Field K] {q e G L : ℕ} {t : K}
    (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (S : Finset (ZMod (q^2+q+1))) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hs : ∀ i : ℕ, ↑i ∈ S ↔ 1+t^i+t^((q+1)*i) = 0)
    (hG : G ∈ cyclicGaps S) (hmax : ∀ g ∈ cyclicGaps S, g ≤ G)
    (hc : S.card = q+1) (hl : 1 ≤ L) (hL : L+2*e = 2*(q-1)) :
    ((e+1)*(e+2))^2 ≤ 4*q*(q^2+q+1) * #{g ∈ cyclicGaps S | L < g} := by
  let m := q^2+q+1
  have : NeZero m := ⟨by unfold m; omega⟩
  let N := (e+1)*(e+2)
  let k := #{g ∈ cyclicGaps S | L < g}
  have hk : 0 < k := card_pos.mpr ⟨G, mem_filter.mpr ⟨hG, by
    obtain ⟨A,hA,z,hz⟩ := exists_unique_empty_translate S hS (by omega) hG hmax
    have := trace_cover_card_le hq ht S hs A z hz
    omega⟩⟩
  let d := N/(2*k)
  have hd : d*(2*k) ≤ N := Nat.div_mul_le_self _ _
  have hd' : N ≤ (d+1)*(2*k) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k) |>.mp (show N/(2*k) < d+1 by omega)).le
  have hm : d+1 ≤ m := by
    have hn : N ≤ q*(q+1) := Nat.mul_le_mul (by omega) (by omega)
    have := Nat.div_le_self N (2*k)
    unfold m
    rw [pow_two]
    rw [Nat.mul_add, Nat.mul_one] at hn
    omega
  have hn : N ≤ (gapWindows S (d+1)).card + k*d := by
    rw [card_gapWindows S _ hS (by omega)]
    apply (long_gap_excess hq ht S hS hs hG hmax (by omega) hL).trans
    unfold k
    rw [← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    exact sum_le_sum fun g _ => by split <;> omega
  have hhalf : N ≤ 2 * (gapWindows S (d+1)).card := by nlinarith only [hd,hn]
  have hupper := gapWindows_mul_length_le (q := q) rfl S hS hc hm
  calc
    N^2 = N*N := sq _
    _ ≤ (2*(gapWindows S (d+1)).card) * ((d+1)*(2*k)) := Nat.mul_le_mul hhalf hd'
    _ = 4 * ((gapWindows S (d+1)).card * (d+1)) * k := by ring
    _ ≤ 4 * (q*m) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hupper)
    _ = _ := by rw [← mul_assoc]

end ErdosSwarm.Erdos30
