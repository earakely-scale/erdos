import ErdosSwarm

/-! # Unweighted interval counts for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset Real
open scoped Classical Pointwise Topology

section Limits

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * √(X j))
    (hL : ∀ j, 0 < L j) (hsmall : Tendsto (fun j => √(X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))

include hA hK hX hlow hL hsmall hlarge

example {q b : ℕ} (hq : 0 < q) (hb : b < q) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun j => (((Ico ⌈u * L j⌉₊ ⌈v * L j⌉₊).filter
      (fun a => a ∈ A ∧ a % q = b)).card : ℝ) / √(L j))
      atTop (𝓝 ((2 * √2 / (q * √π)) * (√v - √u))) :=
  tendsto_residueInterval_card A hA hK hX hlow hL hsmall hlarge hq hb hu huv

example {q b : ℕ} (hq : 0 < q) (hb : b < q) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun j => (((Ico ⌈u * L j⌉₊ ⌈v * L j⌉₊).filter
      (fun a => a ∈ A ∧ a % q = b)).card : ℝ) /
      ((Ico ⌈u * L j⌉₊ ⌈v * L j⌉₊).filter (· ∈ A)).card) atTop (𝓝 (1 / (q : ℝ))) :=
  tendsto_residueInterval_proportion A hA hK hX hlow hL hsmall hlarge hq hb hu huv

example :
    Tendsto (fun j => (((range ⌈L j⌉₊).filter (· ∈ A)).card : ℝ) / √(L j))
      atTop (𝓝 (2 * √2 / √π)) := by
  simpa [residueInterval, Nat.Ico_zero_eq_range, Nat.mod_one] using
    tendsto_residueInterval_card A hA hK hX hlow hL hsmall hlarge
      (q := 1) (b := 0) (u := 0) (v := 1) (by decide) (by decide) le_rfl zero_lt_one

example :
    Tendsto (fun j => (((Ico ⌈L j⌉₊ ⌈4 * L j⌉₊).filter
      (fun a => a ∈ A ∧ a % 3 = 2)).card : ℝ) / √(L j))
      atTop (𝓝 (2 * √2 / (3 * √π))) := by
  simpa [residueInterval, show √(4 : ℝ) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] using
    tendsto_residueInterval_card A hA hK hX hlow hL hsmall hlarge
      (q := 3) (b := 2) (u := 1) (v := 4) (by decide) (by decide) zero_le_one (by norm_num)

example :
    Tendsto (fun j => (((Ico ⌈L j⌉₊ ⌈4 * L j⌉₊).filter
      (fun a => a ∈ A ∧ a % 3 = 2)).card : ℝ) /
      ((Ico ⌈L j⌉₊ ⌈4 * L j⌉₊).filter (· ∈ A)).card) atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa [residueInterval] using tendsto_residueInterval_proportion A hA hK hX hlow hL hsmall hlarge
    (q := 3) (b := 2) (u := 1) (v := 4) (by decide) (by decide) zero_le_one (by norm_num)

end Limits

example :
    residueInterval Set.univ 1 0 (3 / 2) (3 * (3 / 2)) = {2, 3, 4} ∧
      residueInterval Set.univ 3 2 (3 / 2) (3 * (3 / 2)) = {2} := by
  have hleft : ⌈(3 / 2 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  have hright : ⌈3 * (3 / 2 : ℝ)⌉₊ = 5 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  constructor <;> unfold residueInterval <;> rw [hleft, hright] <;> ext n <;>
    simp [mem_Ico, Nat.mod_one] <;> omega

example : residueInterval Set.univ 3 2 2 5 = {2} := by
  ext n
  norm_num [residueInterval, mem_Ico]
  omega

/-- info: 'ErdosSwarm.Erdos28.tendsto_residueInterval_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_residueInterval_card

/-- info: 'ErdosSwarm.Erdos28.tendsto_residueInterval_proportion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_residueInterval_proportion
