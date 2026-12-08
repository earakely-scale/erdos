import ErdosSwarm.Erdos28AbelLimits
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Abel sums in residue classes at low first-moment cutoffs

Suppose `A + A` is cofinite and the first representation moment below
`X` is at most `2X + K√X` along a sequence of cutoffs tending to infinity.
When `√X / L → 0` and `L / X → 0`, the Abel mass below `⌊X/2⌋` is
asymptotically shared equally among all residue classes modulo fixed `q`.

Character orthogonality expresses the sum on one residue class as an
average of twisted prefix sums. The Abel limits from task `t-9c429d7f57`
at scale `L / t` give zero for each normalized nontrivial character term.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

private theorem twist_term {q : ℕ} [NeZero q] (k : ZMod q) (a b : ℕ) (z : ℂ) :
    ZMod.stdAddChar (-(k * (b : ZMod q))) * (ZMod.stdAddChar k * z) ^ a =
      ZMod.stdAddChar (k * ((a : ZMod q) - (b : ZMod q))) * z ^ a := by
  rw [mul_pow, ← mul_assoc, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
  rw [show -(k * (b : ZMod q)) + (a : ZMod q) * k =
    k * ((a : ZMod q) - (b : ZMod q)) by ring]

/-- The finite roots-of-unity filter for the part of a generating polynomial
whose exponents are congruent to `b` modulo `q`. -/
theorem sum_residue_eq_char_average (S : Finset ℕ) (z : ℂ) (q : ℕ) [NeZero q]
    (b : ℕ) (hb : b < q) :
    (∑ a ∈ S.filter (fun a => a % q = b), z ^ a) =
      (∑ k : ZMod q, ZMod.stdAddChar (-(k * (b : ZMod q))) *
        ∑ a ∈ S, (ZMod.stdAddChar k * z) ^ a) / (q : ℂ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))).mpr
  rw [sum_mul, sum_filter]
  simp_rw [mul_sum, twist_term]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb, ZMod.card]
  by_cases h : a % q = b <;> simp [h, mul_comm]

private theorem tendsto_residue_of_phases (A : Set ℕ) (N : ℕ → ℕ) (R B : ℕ → ℝ)
    (c : ℝ) (q : ℕ) [NeZero q] (b : ℕ) (hb : b < q)
    (hrad : Tendsto (fun j => basisPrefixSum A (N j) (R j) / (B j : ℂ)) atTop (𝓝 (c : ℂ)))
    (hphase : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ 1 →
      Tendsto (fun j => basisPrefixSum A (N j) (ζ * (R j : ℂ)) / (B j : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun j => (∑ a ∈ (range (N j)).filter (fun a => a ∈ A ∧ a % q = b),
      R j ^ a) / B j) atTop (𝓝 (c / (q : ℝ))) := by
  let coeff (k : ZMod q) := ZMod.stdAddChar (-(k * (b : ZMod q)))
  have hterm (k : ZMod q) : Tendsto (fun j => coeff k *
      (basisPrefixSum A (N j) (ZMod.stdAddChar k * (R j : ℂ)) / (B j : ℂ)))
      atTop (𝓝 (if k = 0 then (c : ℂ) else 0)) := by
    by_cases hk : k = 0
    · subst k
      simpa [coeff] using hrad
    · have hnorm : ‖ZMod.stdAddChar k‖ = 1 := (ZMod.toCircle k).norm_coe
      have hne : ZMod.stdAddChar k ≠ 1 := by
        rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one]
        exact ZMod.injective_stdAddChar.ne hk
      simpa only [if_neg hk, mul_zero] using
        (hphase (ZMod.stdAddChar k) hnorm hne).const_mul (coeff k)
  have h := (tendsto_finsetSum univ (fun k _ => hterm k)).div_const (q : ℂ)
  have hsum : (∑ k : ZMod q, if k = 0 then (c : ℂ) else 0) = c := by simp
  rw [hsum] at h
  apply tendsto_ofReal_iff.mp
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  apply h.congr
  intro j
  have hf := sum_residue_eq_char_average ((range (N j)).filter (· ∈ A)) (R j : ℂ) q b hb
  simp only [filter_filter] at hf
  rw [hf]
  simp only [coeff, basisPrefixSum, ← mul_div_assoc, ← sum_div]
  ring

/-- At every positive Laplace rate `t`, each residue class modulo a fixed
positive integer `q` contributes asymptotic mass `√(2/t) √L / q` below `⌊X/2⌋`. -/
theorem tendsto_laplace_residue (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))
    {q b : ℕ} (hq : 0 < q) (hb : b < q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ a % q = b),
      Real.exp (-t * (a : ℝ) / L j)) / Real.sqrt (L j)) atTop (𝓝 (Real.sqrt (2 / t) / q)) := by
  let : NeZero q := ⟨hq.ne'⟩
  let scale (j : ℕ) := L j / t
  have hpos (j : ℕ) : 0 < scale j := div_pos (hL j) ht
  have hs : Tendsto (fun j => Real.sqrt (X j) / scale j) atTop (𝓝 0) := by
    have h := hsmall.mul_const t
    rw [zero_mul] at h
    apply h.congr
    intro j
    dsimp only [scale]
    rw [div_div_eq_mul_div]
    ring
  have hl : Tendsto (fun j => scale j / (X j : ℝ)) atTop (𝓝 0) := by
    have h := hlarge.div_const t
    rw [zero_div] at h
    exact h.congr fun j => by dsimp only [scale]; ring
  obtain ⟨hp, hc⟩ := tendsto_abel_basisPrefixSum A hA hK hX hlow hpos hs hl
  have h := (tendsto_residue_of_phases A (fun j => X j / 2) (fun j => abelRadius (scale j))
    (fun j => Real.sqrt (scale j)) (Real.sqrt 2) q b hb hp hc).div_const (Real.sqrt t)
  have hlim : Real.sqrt 2 / (q : ℝ) / Real.sqrt t = Real.sqrt (2 / t) / q := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hlim] at h
  apply h.congr
  intro j
  have hw (a : ℕ) : abelRadius (scale j) ^ a = Real.exp (-t * (a : ℝ) / L j) := by
    dsimp only [scale]
    rw [abelRadius, ← Real.exp_nat_mul, inv_div]
    congr 1
    ring
  simp only [hw, scale, Real.sqrt_div (hL j).le, div_div,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']

end ErdosSwarm.Erdos28
