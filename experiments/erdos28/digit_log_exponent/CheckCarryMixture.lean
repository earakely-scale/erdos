import ErdosSwarm

/-! Check the two carry weights, the cyclic predecessor, and the uniform logarithmic gap. -/

open ErdosSwarm.Erdos28Windows Finset

section

variable {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (hproper : D ≠ range q)

example (h0 : 0 ∈ D) (h1 : 1 ∈ D) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ∃ r < q, ∃ s < q,
      θ * (digitResiduePairs q D r).card + (1 - θ) * (digitResiduePairs q D ((r + q - 1) % q)).card ≠
      θ * (digitResiduePairs q D s).card + (1 - θ) * (digitResiduePairs q D ((s + q - 1) % q)).card :=
  digitResidueMixture_nonconstant hq hD h0 h1 hproper hθ

example (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    ∃ δ > (0 : ℝ), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∑ r ∈ range q, Real.log (θ * (digitResiduePairs q D r).card +
        (1 - θ) * (digitResiduePairs q D ((r + q - 1) % q)).card)) / q ≤
        2 * Real.log D.card - Real.log q - δ :=
  exists_digitResidueMixture_log_gap hq hD hcover hproper

end

-- Each target in the full binary alphabet has two cyclic pairs in both carry states.
example (θ : ℝ) {r : ℕ} (hr : r < 2) : digitResidueMixture 2 (range 2) θ r = 2 := by
  have hp : ∀ s < 2, (digitResiduePairs 2 (range 2) s).card = 2 := by decide
  rw [digitResidueMixture, hp r hr, hp _ (Nat.mod_lt _ (by decide))]
  push_cast
  ring

-- In radix five the cyclic counts for {0,1,3} are 1,3,1,2,2. At zero the predecessor is four.
example (θ : ℝ) : digitResidueMixture 5 {0, 1, 3} θ 0 = 2 - θ ∧
    digitResidueMixture 5 {0, 1, 3} θ 1 = 1 + 2 * θ := by
  have h : (digitResiduePairs 5 {0, 1, 3} 0).card = 1 ∧
      (digitResiduePairs 5 {0, 1, 3} 1).card = 3 ∧ (digitResiduePairs 5 {0, 1, 3} 4).card = 2 := by decide
  constructor <;> norm_num [digitResidueMixture, h.1, h.2.1, h.2.2] <;> ring

example : ∃ δ > (0 : ℝ), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    (∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r)) / 5 ≤
      2 * Real.log 3 - Real.log 5 - δ := by
  have hcard : ({0, 1, 3} : Finset ℕ).card = 3 := by decide
  simpa only [hcard, Nat.cast_ofNat] using
    (exists_digitResidueMixture_log_gap (q := 5) (D := {0, 1, 3})
      (by decide) (by decide) (by decide) (by decide))

-- The even digits in radix four have cyclic counts 2,0,2,0. At weight one half
-- they give a constant mixture, exhibiting the role of the digit one.
example {r : ℕ} (hr : r < 4) : digitResidueMixture 4 {0, 2} (1 / 2) r = 1 := by
  have hp : ∀ s < 4, (digitResiduePairs 4 {0, 2} s).card +
      (digitResiduePairs 4 {0, 2} ((s + 4 - 1) % 4)).card = 2 := by decide
  have he : ((digitResiduePairs 4 {0, 2} r).card : ℝ) +
      (digitResiduePairs 4 {0, 2} ((r + 4 - 1) % 4)).card = 2 := by exact_mod_cast hp r hr
  unfold digitResidueMixture
  linarith

/-- info: 'ErdosSwarm.Erdos28Windows.digitResidueMixture_nonconstant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitResidueMixture_nonconstant

/-- info: 'ErdosSwarm.Erdos28Windows.exists_digitResidueMixture_log_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_digitResidueMixture_log_gap
