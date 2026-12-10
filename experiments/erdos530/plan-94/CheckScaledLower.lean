import ErdosSwarm

/-! Root-import checks for the scaled lower bound W3 on the total score. -/

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (iso isoR)

-- The Plan.lean statement, unchanged.
example (_h : ContinuousLower) : ScaledLower := scaled_lower _h

-- The same statement with both definitions and the two `let`s written out.
example (h : ∀ n : ℕ, 320 ≤ n → 4 ∣ n →
      ∀ y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 320), ∀ (neg : Bool) (t : ℝ) (S : Finset ℕ)
        (z mass : ℕ → ℝ),
      (∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 320)) → (∀ j ∈ S, 0 ≤ mass j) →
      2 * (∑ j ∈ S, mass j) - (n : ℝ) / 320 + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
          ∑ j ∈ S, mass j * score ((n : ℝ) / 320) y (z j) (isoR neg t (z j)))
    {M n : ℕ} (hM : 0 < M) (hn : 320 ≤ n) (h4 : 4 ∣ n) {b : ℝ} (hb : 0 < b)
    {S B : Finset ℕ} (hS : S ⊆ host M) (hB : B ⊆ host M) (hcard : b * m M ≤ B.card)
    (g : ℕ → Bool × ℤ) :
    2 * ((n : ℝ) / 320 * b) * ((n : ℝ) / 320 / m M) * S.card -
        ((n : ℝ) / 320 * b) ^ 2 * ((n : ℝ) / 320 - beta) ≤
      totalScore M ((n : ℝ) / 320) S B g :=
  scaled_lower h hM hn h4 hb hS hB hcard g

-- Every score is nonnegative, even with the largest endpoint transfer.
example : 0 ≤ score 1 (1 / 2) 0 0 := score_nonneg _ _ _ _

-- On the host of size 20 at radius 1, the reflection z ↦ -z + 9 takes 3 to 6.
-- In rescaled coordinates it is reflection followed by translation by 8/20.
example : point 20 1 (iso (true, 9) 3) = isoR true (8 / 20) (point 20 1 3) := by
  rw [point_iso]
  norm_num

#print axioms ErdosSwarm.Erdos530Gap94.scaled_lower
