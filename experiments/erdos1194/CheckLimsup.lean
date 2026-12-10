import ErdosSwarm

/-! Checks for `limsup a_n / n = ∞` in Erdős problem 1194. -/

open Filter

namespace Erdos1194

/-- The FC statement, restated verbatim. -/
example : ∀ A : Set ℕ, IsPerfectDifferenceSetInt A → ∀ C : ℝ, HasLargeElement A (fun n ↦ C * n) :=
  ErdosSwarm.Results.erdos_1194_variants_limsup_eq_top

open ErdosSwarm.Erdos1194

/-- Unpacked: for every perfect difference set and every `C`, there are arbitrarily large `n`
with `a_n ≥ C n`. -/
example (A : Set ℕ) (hA : IsPerfectDifferenceSetInt A) (C : ℝ) (M : ℕ) :
    ∃ n ≥ M, ∃ a, IsLargerElement A n a ∧ C * n ≤ a :=
  Filter.frequently_atTop.1 (limsup_eq_top A hA C) M

/-- So `a_n / n` is not bounded above on the positive `n`. -/
example (A : Set ℕ) (hA : IsPerfectDifferenceSetInt A) (C : ℝ) :
    ¬ ∀ n : ℕ, 0 < n → ∀ a, IsLargerElement A n a → (a : ℝ) ≤ C * n := by
  intro h
  obtain ⟨n, hn, a, ha, hle⟩ := Filter.frequently_atTop.1 (limsup_eq_top A hA (C + 1)) 1
  have := h n hn a ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The greedy set of the accepted construction has `a_n ≥ 1000 n` infinitely often. -/
example : HasLargeElement greedySet (fun n ↦ 1000 * n) :=
  limsup_eq_top greedySet greedySet_isPerfectDifferenceSetInt 1000

/-- The core contradiction in `ℕ`: no bound `a_n < K n` holds for all large `n`. -/
example (A : Set ℕ) (hA : IsPerfectDifferenceSetInt A) (N K : ℕ) (hK0 : 0 < K) :
    ¬ ∀ n ≥ N, ∀ a ∈ A, ∀ b ∈ A, a = b + n → a < K * n :=
  fun h ↦ false_of_lt_mul hA hK0 h

/-- The Sidon count used in the proof: `k² ≤ k + 2X + 1` for `k = |A ∩ [1, X]|`. -/
example (A : Set ℕ) (hA : IsPerfectDifferenceSetInt A) (X : ℕ) :
    (block A 0 X).card * (block A 0 X).card ≤ (block A 0 X).card + 2 * X + 1 :=
  card_mul_card_le hA X

/-- Sparse blocks: if every pair `b < a` above `B` has `a < K (a - b)`, then `A ∩ (y, 2y]` has
at most `K` elements for `y ≥ B`. -/
example (A : Set ℕ) (K B y : ℕ) (hK0 : 0 < K) (hy : B ≤ y)
    (hfar : ∀ a ∈ A, ∀ b ∈ A, b < a → B < a → a < K * (a - b)) :
    (block A y (2 * y)).card ≤ K :=
  card_block_le hK0 hfar hy

/-- `block A y z` is `A ∩ (y, z]`: here `{3, 5} ∩ (2, 5] = {3, 5}` and `{3, 5} ∩ (3, 5] = {5}`. -/
example : block {3, 5} 2 5 = {3, 5} ∧ block {3, 5} 3 5 = {5} := by
  constructor <;>
  · ext x
    simp only [mem_block, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    omega

end Erdos1194

/--
info: 'ErdosSwarm.Results.erdos_1194_variants_limsup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1194_variants_limsup_eq_top
