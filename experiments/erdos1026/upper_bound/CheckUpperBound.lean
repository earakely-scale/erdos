import ErdosSwarm

/-!
Fixture for Erdős #1026, `erdos_1026.variants.upper_bound` (`1 ∈ upperBounds admissibleConstants`,
Cambie's construction). Run from the repository root with `lake env lean -DwarningAsError=true` on
this file.
-/

open Finset

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1026.erdos_1026.variants.upper_bound :=
  ErdosSwarm.Results.erdos_1026_variants_upper_bound

/-- The same statement, written out literally. -/
example : (1 : ℝ) ∈ upperBounds Erdos1026.admissibleConstants :=
  ErdosSwarm.Results.erdos_1026_variants_upper_bound

/-- Unfolded: every admissible constant is at most `1`. -/
example (c : ℝ) (hc : c ∈ Erdos1026.admissibleConstants) : c ≤ 1 :=
  ErdosSwarm.Results.erdos_1026_variants_upper_bound hc

/-- So no constant above `1` is admissible, for instance `c = 1.01`. -/
example : (1.01 : ℝ) ∉ Erdos1026.admissibleConstants := fun h => by
  have := ErdosSwarm.Results.erdos_1026_variants_upper_bound h
  norm_num at this

/-- `admissibleConstants` is the FC definition, unchanged. -/
example : Erdos1026.admissibleConstants =
    {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ x : Fin n → ℝ,
      Function.Injective x → (∀ i, 0 < x i) →
      ∃ S ∈ Erdos1026.monotonicSubsequenceSums x,
        (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S} := rfl

/-- The construction at `k = 2`: indices `0, 1` form the upper block (weights `2, 3`) and
indices `2, 3` the lower block (weights `0, 1`). -/
example : ErdosSwarm.Erdos1026.w 2 0 = 2 ∧ ErdosSwarm.Erdos1026.w 2 1 = 3 ∧
    ErdosSwarm.Erdos1026.w 2 2 = 0 ∧ ErdosSwarm.Erdos1026.w 2 3 = 1 := by
  norm_num [ErdosSwarm.Erdos1026.w]

/-- At `k = 2`, `η = 1/4` the sequence is `(9/8, 19/16, 1, 17/16)`: increasing within each block,
lower block below upper block. Its longest monotone subsequences have `2 = k` terms. -/
example : ErdosSwarm.Erdos1026.seq 2 (1 / 4) 0 = 9 / 8 ∧
    ErdosSwarm.Erdos1026.seq 2 (1 / 4) 1 = 19 / 16 ∧
    ErdosSwarm.Erdos1026.seq 2 (1 / 4) 2 = 1 ∧
    ErdosSwarm.Erdos1026.seq 2 (1 / 4) 3 = 17 / 16 := by
  norm_num [ErdosSwarm.Erdos1026.seq, ErdosSwarm.Erdos1026.w]

/-- Cambie's sequence is injective and positive, as `admissibleConstants` requires. -/
example (k : ℕ) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    Function.Injective (ErdosSwarm.Erdos1026.seq k η) ∧
      ∀ i, 0 < ErdosSwarm.Erdos1026.seq k η i :=
  ⟨ErdosSwarm.Erdos1026.seq_injective hk hη,
    fun i => lt_of_lt_of_le one_pos (ErdosSwarm.Erdos1026.seq_bounds hη i).1⟩

/-- Monotone and antitone subsequences have at most `k` terms. -/
example (k : ℕ) (hk : 0 < k) (η : ℝ) (hη : 0 < η) (I : Finset (Fin (k * k)))
    (hI : MonotoneOn (ErdosSwarm.Erdos1026.seq k η) ↑I ∨
      AntitoneOn (ErdosSwarm.Erdos1026.seq k η) ↑I) : #I ≤ k :=
  hI.elim (ErdosSwarm.Erdos1026.card_le_of_monotoneOn hk hη)
    (ErdosSwarm.Erdos1026.card_le_of_antitoneOn hk hη)

/-- Monotone subsequence sums are at most `k (1 + η)`, while the total is at least `k²`. -/
example (k : ℕ) (hk : 0 < k) (η : ℝ) (hη : 0 < η) (S : ℝ)
    (hS : S ∈ Erdos1026.monotonicSubsequenceSums (ErdosSwarm.Erdos1026.seq k η)) :
    S ≤ k * (1 + η) ∧ (k : ℝ) * k ≤ ∑ i, ErdosSwarm.Erdos1026.seq k η i :=
  ⟨ErdosSwarm.Erdos1026.sum_le hk hη hS, ErdosSwarm.Erdos1026.le_sum hη⟩

#print axioms ErdosSwarm.Results.erdos_1026_variants_upper_bound
#print axioms ErdosSwarm.Erdos1026.sum_le
