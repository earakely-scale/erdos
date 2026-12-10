import ErdosSwarm

/-! # Checks for the Sidon set `{n ! + n | n}` that meets every infinite progression (Erdős #198) -/

example : type_of% @_root_.Erdos198.erdos_198 := ErdosSwarm.Results.erdos_198

example : type_of% @_root_.Erdos198.erdos_198.variants.concrete :=
  ErdosSwarm.Results.erdos_198_variants_concrete

open Function Set Nat

namespace Erdos198

example : ¬ (∀ A : Set ℕ, IsSidon A → (∃ Y, IsAPOfLength Y ⊤ ∧ Y ⊆ Aᶜ)) :=
  ErdosSwarm.Results.erdos_198

example : ∃ (A : Set ℕ), A = {n ! + n | n} ∧
    IsSidon A ∧ (∀ Y, IsAPOfLength Y ⊤ → (A ∩ Y).Nonempty) :=
  ErdosSwarm.Results.erdos_198_variants_concrete

end Erdos198

namespace ErdosSwarm.Erdos198

/- The first values `g n = n ! + n` are 1, 2, 4, 9, 28, 125, and each is at least twice the
previous one. -/

example : (List.range 6).map g = [1, 2, 4, 9, 28, 125] := by decide

example : 2 * g 4 ≤ g 5 := two_mul_g_le_succ 4

/- The progression `3 + 5n` meets the set at `g (3 + 5) = 8 ! + 8 = 40328 = 3 + 8065 • 5`,
because `5 ∣ 8 !`. -/

example : g (3 + 5) = 3 + 8065 • 5 := by decide

/-- A doubling set of positive naturals is Sidon. -/
example : IsSidon ({1, 2, 4, 8} : Set ℕ) :=
  isSidon_of_two_mul_le (by simp) (by simp)

end ErdosSwarm.Erdos198

/-- info: 'ErdosSwarm.Results.erdos_198' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_198

/--
info: 'ErdosSwarm.Results.erdos_198_variants_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_198_variants_concrete
