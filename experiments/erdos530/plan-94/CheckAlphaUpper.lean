import ErdosSwarm

/-!
# Terminal independence checks for Erdős #530

The examples apply the root-exported W1 bound conditionally, at the accepted
terminal census, through its written-out graph statement, and at the least
host `M = 2^448` allowed by `LargeHost`.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (leaves)

example : Census → AlphaUpper := alpha_upper

example : AlphaUpper := alpha_upper terminal_census

example : alpha = fun P : Leaf => (P.graph.induce (P.live : Set ℕ)).indepNum := rfl

-- The independence number of the induced live graph, written out.
example {M : ℕ} (hm : (2 : ℝ) ^ 224 ≤ Real.sqrt M) {C : Finset ℕ} (hC : C ⊆ Icc 1 M)
    (hn : (C.card : ℝ) ≤ 4 * Real.sqrt M) (P : Leaf) (hP : P ∈ leaves C (lastLevel M)) :
    ((P.graph.induce (P.live : Set ℕ)).indepNum : ℝ) ≤ (1 + 1 / 3200) * Real.sqrt M := by
  have h := alpha_upper terminal_census hm hC hn P hP
  rw [show eta / 2 = 1 / 3200 by norm_num [eta]] at h
  exact h

-- The least host is `M = 2^448`, where `√M = 2^224` exactly.
theorem m_cutoff : m (2 ^ 448) = 2 ^ 224 := by
  show Real.sqrt ((2 ^ 448 : ℕ) : ℝ) = 2 ^ 224
  rw [Nat.cast_pow, Nat.cast_ofNat, (pow_mul (2 : ℝ) 224 2 : (2 : ℝ) ^ 448 = (2 ^ 224) ^ 2),
    Real.sqrt_sq (by positivity)]

theorem largeHost_cutoff : LargeHost (2 ^ 448) := m_cutoff.ge

example {C : Finset ℕ} (hC : C ⊆ host (2 ^ 448)) (hn : (C.card : ℝ) ≤ 4 * m (2 ^ 448))
    (P : Leaf) (hP : P ∈ leaves C (lastLevel (2 ^ 448))) :
    (alpha P : ℝ) ≤ (1 + eta / 2) * m (2 ^ 448) :=
  alpha_upper terminal_census largeHost_cutoff hC hn P hP

-- An empty container at the cutoff.
example (P : Leaf) (hP : P ∈ leaves ∅ (lastLevel (2 ^ 448))) :
    (alpha P : ℝ) ≤ (1 + eta / 2) * 2 ^ 224 := by
  have h := alpha_upper terminal_census largeHost_cutoff (empty_subset _)
    (by rw [card_empty, Nat.cast_zero]; positivity) P hP
  rwa [m_cutoff] at h

-- The scale facts at the cutoff give the census hypotheses for the last level.
example : 12 ≤ lastLevel (2 ^ 448) ∧ (lastLevel (2 ^ 448) : ℝ) ≤ 2 * w (2 ^ 448) ^ 2 ∧
    16 * (lastLevel (2 ^ 448) : ℝ) ^ 2 ≤ 4 * m (2 ^ 448) :=
  lastLevel_bounds largeHost_cutoff

#print axioms ErdosSwarm.Erdos530Gap94.alpha_upper
