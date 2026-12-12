import ErdosSwarm.Erdos28DigitWindows
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.ZMod

/-!
# A strict Jensen bound for mixtures of the two incoming carries in Erdős #28

For a digit alphabet `D`, let `P(r)` count ordered pairs whose sum is congruent to
`r` modulo the radix. An incoming carry replaces `P(r)` by its cyclic predecessor.
If a mixture of the two counts were constant, `P` would have period two. Its
Fourier transform is the square of that of the digit indicator, so that indicator
would also have period two. An alphabet containing both zero and one would be full.

For a proper alphabet covering every digit by ordinary sums, strict concavity of
the logarithm then gives a positive gap below the logarithm of the arithmetic
mean. The same gap works for all mixtures by compactness of the weight interval.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

/-- The cyclic ordered-pair count after mixing the zero and one incoming carries,
with weight `θ` assigned to carry zero. -/
noncomputable def digitResidueMixture (q : ℕ) (D : Finset ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  θ * (digitResiduePairs q D r).card +
    (1 - θ) * (digitResiduePairs q D ((r + q - 1) % q)).card

private theorem sum_zmod_val {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x : ZMod q, f x.val = ∑ r ∈ range q, f r := by
  apply sum_bij (fun x _ => x.val)
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun _ _ _ _ h => ZMod.val_injective q h
  · intro r hr
    exact ⟨(r : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hr)⟩
  · exact fun _ _ => rfl

private theorem val_predecessor {q : ℕ} [NeZero q] (x : ZMod q) :
    (x - 1).val = (x.val + q - 1) % q := by
  have hq := NeZero.pos q
  have h : ((x.val + q - 1 : ℕ) : ZMod q) = x - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
      add_zero, Nat.cast_one]
  rw [← h, ZMod.val_natCast]

/-- A translation preserves the total absolute deviation from the constant.
If that deviation is positive, the two mixture weights must agree. -/
private theorem period_two_of_constant_mixture {q : ℕ} [NeZero q] (p : ZMod q → ℝ)
    {θ c : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (h : ∀ x, θ * p x + (1 - θ) * p (x - 1) = c) (x : ZMod q) :
    p (x + 2) = p x := by
  by_cases hhalf : θ = 1 / 2
  · have h₁ := h (x + 1)
    have h₂ := h (x + 2)
    rw [add_sub_cancel_right, hhalf] at h₁
    rw [show x + 2 - 1 = x + 1 by ring, hhalf] at h₂
    linarith
  · have habs (y : ZMod q) : θ * |p y - c| = (1 - θ) * |p (y - 1) - c| := by
      have he : θ * (p y - c) = -((1 - θ) * (p (y - 1) - c)) := by linarith [h y]
      simpa only [abs_mul, abs_neg, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
        using congrArg abs he
    have hshift : ∑ y : ZMod q, |p (y - 1) - c| = ∑ y : ZMod q, |p y - c| :=
      (Equiv.subRight (1 : ZMod q)).sum_comp (fun y => |p y - c|)
    have hs : θ * ∑ y : ZMod q, |p y - c| = (1 - θ) * ∑ y : ZMod q, |p y - c| := by
      calc
        _ = (1 - θ) * ∑ y : ZMod q, |p (y - 1) - c| := by
          simp only [mul_sum]
          exact sum_congr rfl (fun y _ => habs y)
        _ = _ := by rw [hshift]
    have hz : ∑ y : ZMod q, |p y - c| = 0 := by
      by_contra hn
      have := mul_right_cancel₀ hn hs
      exact hhalf (by linarith)
    have hc (y : ZMod q) : p y = c := by
      have hy := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i - c))).mp hz y (mem_univ y)
      exact sub_eq_zero.mp (abs_eq_zero.mp hy)
    rw [hc, hc]

private theorem dft_translate {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a k : ZMod q) :
    ZMod.dft (fun r => f (r + a)) k = ZMod.stdAddChar (a * k) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro r
  change _ = ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((r + a) * k)) * f (r + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show a * k + -((r + a) * k) = -(r * k) by ring]

/-- The Fourier transform of the cyclic ordered-pair counts is the square of
the transform of the digit indicator. -/
private theorem dft_digitResiduePairs {q : ℕ} [NeZero q] {D : Finset ℕ} (hD : D ⊆ range q)
    (k : ZMod q) :
    ZMod.dft (fun r : ZMod q => ((digitResiduePairs q D r.val).card : ℂ)) k =
      (ZMod.dft (fun r : ZMod q => if r.val ∈ D then (1 : ℂ) else 0) k) ^ 2 := by
  let χ (r : ZMod q) := ZMod.stdAddChar (-(r * k))
  have hχ (x y : ZMod q) : χ (x + y) = χ x * χ y := by
    simp only [χ, add_mul, neg_add, AddChar.map_add_eq_mul]
  have hdigit : ZMod.dft (fun r : ZMod q => if r.val ∈ D then (1 : ℂ) else 0) k =
      ∑ d ∈ D, χ d := by
    calc
      _ = ∑ r : ZMod q, (if r.val ∈ D then χ (r.val : ZMod q) else 0) := by
        simp only [ZMod.dft_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ZMod.natCast_zmod_val, χ]
      _ = ∑ r ∈ range q, (if r ∈ D then χ (r : ZMod q) else 0) :=
        sum_zmod_val (q := q) (fun r => if r ∈ D then χ (r : ZMod q) else 0)
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD]
  have hpairs (r : ZMod q) : χ r * (digitResiduePairs q D r.val).card =
      ∑ p ∈ D ×ˢ D, if ((p.1 + p.2 : ℕ) : ZMod q) = r then χ r else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    apply congrArg Finset.card
    apply filter_congr
    intro p _
    rw [← (ZMod.val_injective q).eq_iff, ZMod.val_natCast]
  rw [hdigit, ZMod.dft_apply]
  change (∑ r : ZMod q, χ r * (digitResiduePairs q D r.val).card) = _
  simp_rw [hpairs]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Nat.cast_add, hχ, sum_product, ← mul_sum, ← sum_mul,
    pow_two]

/-- A frequency survives squaring exactly when its coefficient is nonzero.
Period two of the pair counts thus gives period two of the digit indicator. -/
private theorem indicator_period_two {q : ℕ} [NeZero q] {D : Finset ℕ} (hD : D ⊆ range q)
    (hp : ∀ x : ZMod q, (digitResiduePairs q D (x + 2).val).card =
      (digitResiduePairs q D x.val).card) (x : ZMod q) :
    (if (x + 2).val ∈ D then (1 : ℂ) else 0) = (if x.val ∈ D then 1 else 0) := by
  let f (r : ZMod q) : ℂ := if r.val ∈ D then 1 else 0
  let p (r : ZMod q) : ℂ := (digitResiduePairs q D r.val).card
  have hpf : (fun r : ZMod q => p (r + 2)) = p := funext fun r => by
    dsimp only [p]
    rw [hp]
  have hf : (fun r : ZMod q => f (r + 2)) = f := by
    apply ZMod.dft.injective
    funext k
    rw [dft_translate]
    have he := congrArg (fun g : ZMod q → ℂ => ZMod.dft g k) hpf
    change ZMod.dft (fun r => p (r + 2)) k = ZMod.dft p k at he
    rw [dft_translate, show ZMod.dft p k = (ZMod.dft f k) ^ 2 from dft_digitResiduePairs hD k] at he
    by_cases hz : ZMod.dft f k = 0
    · simp [hz]
    · have hone : ZMod.stdAddChar (2 * k) = 1 :=
        mul_right_cancel₀ (pow_ne_zero 2 hz) (he.trans (one_mul _).symm)
      rw [hone, one_mul]
  exact congrFun hf x

/-- Every carry mixture takes two different values on a proper alphabet
containing both zero and one. -/
theorem digitResidueMixture_nonconstant {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (h1 : 1 ∈ D) (hproper : D ≠ range q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ∃ r < q, ∃ s < q, digitResidueMixture q D θ r ≠ digitResidueMixture q D θ s := by
  let : NeZero q := ⟨by omega⟩
  by_contra! h
  let p (x : ZMod q) : ℝ := (digitResiduePairs q D x.val).card
  have hmix (x : ZMod q) : θ * p x + (1 - θ) * p (x - 1) = digitResidueMixture q D θ 0 := by
    simpa only [p, val_predecessor, digitResidueMixture] using h x.val x.val_lt 0 (by omega)
  have hp (x : ZMod q) : (digitResiduePairs q D (x + 2).val).card =
      (digitResiduePairs q D x.val).card := by
    have he := period_two_of_constant_mixture p hθ hmix x
    dsimp only [p] at he
    exact_mod_cast he
  let f (x : ZMod q) : ℂ := if x.val ∈ D then 1 else 0
  have hstep (x : ZMod q) : f (x + 2) = f x := indicator_period_two hD hp x
  have hall (n : ℕ) : f n = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [f, h0]
    | one => simp only [f, ZMod.val_natCast_of_lt hq, if_pos h1]
    | more n ih _ => simpa only [Nat.cast_add, Nat.cast_ofNat] using (hstep n).trans ih
  apply hproper (Subset.antisymm hD ?_)
  intro r hr
  have hmem := hall r
  simpa only [f, ZMod.val_natCast_of_lt (mem_range.mp hr), ite_eq_left_iff, zero_ne_one,
    imp_false, not_not] using hmem

private theorem sum_digitResidueMixture {q : ℕ} (hq : 0 < q) (D : Finset ℕ) (θ : ℝ) :
    ∑ r ∈ range q, digitResidueMixture q D θ r = (D.card : ℝ) ^ 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  let P (r : ℕ) : ℝ := (digitResiduePairs q D r).card
  have hs : ∑ r ∈ range q, P r = (D.card : ℝ) ^ 2 := by
    have hn := card_eq_sum_card_fiberwise (s := D ×ˢ D) (t := range q)
      (f := fun p : ℕ × ℕ => (p.1 + p.2) % q) (fun p _ => mem_range.mpr (Nat.mod_lt _ hq))
    dsimp only [P]
    exact_mod_cast (show ∑ r ∈ range q, (digitResiduePairs q D r).card = D.card ^ 2 by
      simpa only [digitResiduePairs, card_product, pow_two] using hn.symm)
  have hshift : ∑ r ∈ range q, P ((r + q - 1) % q) = ∑ r ∈ range q, P r := calc
    _ = ∑ x : ZMod q, P (x - 1).val := by
      simpa only [val_predecessor] using (sum_zmod_val (fun r => P ((r + q - 1) % q))).symm
    _ = ∑ x : ZMod q, P x.val := (Equiv.subRight (1 : ZMod q)).sum_comp (fun x => P x.val)
    _ = _ := sum_zmod_val P
  change ∑ r ∈ range q, (θ * P r + (1 - θ) * P ((r + q - 1) % q)) = _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hshift, hs]
  ring

private theorem digitResidueMixture_pos {q : ℕ} (hq : 0 < q) {D : Finset ℕ}
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) {r : ℕ} (hr : r < q) :
    0 < digitResidueMixture q D θ r := by
  have hp (s : ℕ) (hs : s < q) : (1 : ℝ) ≤ (digitResiduePairs q D s).card := by
    obtain ⟨a, ha, b, hb, hab⟩ := hcover s hs
    have hmem : (a, b) ∈ digitResiduePairs q D s := by
      simp [digitResiduePairs, ha, hb, hab, Nat.mod_eq_of_lt hs]
    exact_mod_cast card_pos.mpr ⟨_, hmem⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left (hp r hr) hθ.1)
    (mul_le_mul_of_nonneg_left (hp _ (Nat.mod_lt (r + q - 1) hq)) (sub_nonneg.mpr hθ.2))
  unfold digitResidueMixture
  linarith

/-- A proper covering alphabet has a positive logarithmic Jensen gap uniform
in the probability of an incoming carry. -/
theorem exists_digitResidueMixture_log_gap {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hproper : D ≠ range q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) / q ≤
        2 * Real.log D.card - Real.log q - δ := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  obtain ⟨a, ha, b, _, hab⟩ := hcover 0 hq0
  have h0 : 0 ∈ D := (show a = 0 by omega) ▸ ha
  obtain ⟨c, hc, d, hd, hcd⟩ := hcover 1 hq
  have h1 : 1 ∈ D := by
    rcases (show c = 1 ∨ d = 1 by omega) with he | he
    · exact he ▸ hc
    · exact he ▸ hd
  have hcard : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨0, h0⟩)
  let F (θ : ℝ) := (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) / q
  have hlt (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) : F θ < 2 * Real.log D.card - Real.log q := by
    let M := digitResidueMixture q D θ
    have hw : ∑ _r ∈ range q, (q : ℝ)⁻¹ = 1 := by simp [hqR.ne']
    have hj := strictConcaveOn_log_Ioi.lt_map_sum (p := M)
      (fun _ _ => inv_pos.mpr hqR) hw
      (fun r hr => digitResidueMixture_pos hq0 hcover hθ (mem_range.mp hr)) (by
        obtain ⟨r, hr, s, hs, hne⟩ := digitResidueMixture_nonconstant hq hD h0 h1 hproper hθ
        exact ⟨r, mem_range.mpr hr, s, mem_range.mpr hs, hne⟩)
    simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div, M, sum_digitResidueMixture hq0] at hj
    simpa only [F, Real.log_div (pow_ne_zero 2 hcard.ne') hqR.ne', Real.log_pow,
      Nat.cast_ofNat] using hj
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro r hr
    apply ContinuousOn.log _ (fun θ hθ => (digitResidueMixture_pos hq0 hcover hθ (mem_range.mp hr)).ne')
    unfold digitResidueMixture
    fun_prop
  obtain ⟨θ, hθ, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨2 * Real.log D.card - Real.log q - F θ, sub_pos.mpr (hlt θ hθ), ?_⟩
  intro x hx
  calc
    F x ≤ F θ := isMaxOn_iff.mp hmax x hx
    _ = _ := by ring

end ErdosSwarm.Erdos28Windows
