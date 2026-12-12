import ErdosSwarm

/-! Explicit alphabet-size deficit for covering digit alphabets (Erdős #28): the three bounds
with `δ = (q - 1)/(8 q² |D|²)`, the base-five value `1/450` for digits `{0, 1, 3}`, the empty
block `k = 0`, and the base-five typical exponent. -/

open ErdosSwarm.Erdos28Windows Finset

-- The three bounds for covering digit alphabets, with the explicit real deficit.
example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) / q ≤
      2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2) :=
  digitResidueMixture_log_mean_le_deficit hq hD hcover hproper θ hθ

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) (k : ℕ) :
    digitBlockLogMean q D k ≤
      (k : ℝ) * (2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2)) :=
  digitBlockLogMean_le_deficit hq hD hcover hproper k

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    digitLogExponent q D ≤
      (2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2)) /
        Real.log q :=
  digitLogExponent_le_deficit hq hD hcover hproper

-- Base five with digits {0, 1, 3}: the deficit is (5 - 1)/(8 · 25 · 9) = 1/450.
example : (((5 : ℕ) : ℝ) - 1) / (8 * ((5 : ℕ) : ℝ) ^ 2 * (({0, 1, 3} : Finset ℕ).card : ℝ) ^ 2) =
    1 / 450 := by
  rw [show ({0, 1, 3} : Finset ℕ).card = 3 by decide]
  norm_num

-- Every carry mixture in base five loses at least 1/450 against 2 log 3 - log 5.
example (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r)) / 5 ≤
      2 * Real.log 3 - Real.log 5 - 1 / 450 := by
  have h := digitResidueMixture_log_mean_le_deficit (q := 5) (D := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide) θ hθ
  rw [show ({0, 1, 3} : Finset ℕ).card = 3 by decide] at h
  norm_num at h ⊢
  linarith

-- The empty block: k = 0 gives the bound 0.
example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    digitBlockLogMean q D 0 ≤ 0 := by
  simpa only [Nat.cast_zero, zero_mul] using digitBlockLogMean_le_deficit hq hD hcover hproper 0

example (k : ℕ) :
    digitBlockLogMean 5 {0, 1, 3} k ≤ (k : ℝ) * (2 * Real.log 3 - Real.log 5 - 1 / 450) := by
  have h := digitBlockLogMean_le_deficit (q := 5) (D := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide) k
  rw [show ({0, 1, 3} : Finset ℕ).card = 3 by decide] at h
  norm_num at h ⊢
  linarith

-- The base-five typical exponent for digits {0, 1, 3}.
example : digitLogExponent 5 {0, 1, 3} ≤ (2 * Real.log 3 - Real.log 5 - 1 / 450) / Real.log 5 := by
  have h := digitLogExponent_le_deficit (q := 5) (D := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide)
  rw [show ({0, 1, 3} : Finset ℕ).card = 3 by decide] at h
  norm_num at h ⊢
  exact h

/-- info: 'ErdosSwarm.Erdos28Windows.digitResidueMixture_log_mean_le_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitResidueMixture_log_mean_le_deficit

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockLogMean_le_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockLogMean_le_deficit

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_le_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_le_deficit

/-- info: 'ErdosSwarm.Erdos28Windows.log_le_tangent_sub_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_le_tangent_sub_sq
