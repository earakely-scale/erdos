import ErdosSwarm

/-! # Laplace masses on residue classes for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Classical Pointwise Topology

example (S : Finset ℕ) (z : ℂ) (q : ℕ) [NeZero q] (b : ℕ) (hb : b < q) :
    (∑ a ∈ S.filter (fun a => a % q = b), z ^ a) =
      (∑ k : ZMod q, ZMod.stdAddChar (-(k * (b : ZMod q))) *
        ∑ a ∈ S, (ZMod.stdAddChar k * z) ^ a) / (q : ℂ) :=
  sum_residue_eq_char_average S z q b hb

-- The class 1 mod 3 is missing and its negative class is populated.
example (z : ℂ) :
    ∑ k : ZMod 3, ZMod.stdAddChar (-k) *
      ∑ a ∈ ({0, 2, 5} : Finset ℕ), (ZMod.stdAddChar k * z) ^ a = 0 := by
  have h := sum_residue_eq_char_average {0, 2, 5} z 3 1 (by decide)
  have he : ({0, 2, 5} : Finset ℕ).filter (fun a => a % 3 = 1) = ∅ := by decide
  rw [he, sum_empty] at h
  simpa only [Nat.cast_one, mul_one, zero_mul] using
    ((eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).mp h).symm

section Limits

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))

include hA hK hX hlow hL hsmall hlarge

example {q b : ℕ} (hq : 0 < q) (hb : b < q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ a % q = b),
      Real.exp (-t * (a : ℝ) / L j)) / Real.sqrt (L j)) atTop (𝓝 (Real.sqrt (2 / t) / q)) :=
  tendsto_laplace_residue A hA hK hX hlow hL hsmall hlarge hq hb ht

example :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (· ∈ A),
      Real.exp (-(a : ℝ) / L j)) / Real.sqrt (L j)) atTop (𝓝 (Real.sqrt 2)) := by
  simpa [Nat.mod_one] using tendsto_laplace_residue A hA hK hX hlow hL hsmall hlarge
    (q := 1) (b := 0) (t := 1) (by decide) (by decide) (by norm_num)

example :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ a % 3 = 2),
      Real.exp (-2 * (a : ℝ) / L j)) / Real.sqrt (L j)) atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa using tendsto_laplace_residue A hA hK hX hlow hL hsmall hlarge
    (q := 3) (b := 2) (t := 2) (by decide) (by decide) (by norm_num)

end Limits

#print axioms sum_residue_eq_char_average
#print axioms tendsto_laplace_residue
