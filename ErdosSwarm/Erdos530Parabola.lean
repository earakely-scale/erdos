import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Tactic.Ring

/-!
# The Sidon parabola for Erdős problem 530

Over any field in which `2 ≠ 0`, the sum of two points on the parabola determines
the unordered pair, including repeated summands. This is the algebraic step of
Theorem 4 in `experiments/erdos530/lower-middle-energy/NOTES.md`, §4, also used in
the October 2026 sidon-palomar report, Proposition 7.2. The linear map to the plane is in
`ErdosSwarm/Erdos530Projection.lean`, and the translate averaging that gives inequality (8)
of Theorem 4 is in `ErdosSwarm/Erdos530PrimeField.lean`.
-/

namespace ErdosSwarm.Erdos530Parabola

/-- The sum and the sum of squares determine two field elements up to permutation. -/
theorem parabola_pair {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b c d : F}
    (hs : a + b = c + d) (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hprod : a * b = c * d := by
    apply mul_left_cancel₀ h2
    calc
      2 * (a * b) = (a + b) ^ 2 - (a ^ 2 + b ^ 2) := by ring
      _ = (c + d) ^ 2 - (c ^ 2 + d ^ 2) := by rw [hs, hq]
      _ = 2 * (c * d) := by ring
  have hroot : (a - c) * (a - d) = 0 := by
    calc
      (a - c) * (a - d) = a ^ 2 - a * (c + d) + c * d := by ring
      _ = a ^ 2 - a * (a + b) + a * b := by rw [← hs, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroot with h | h
  · obtain rfl := sub_eq_zero.mp h
    exact Or.inl ⟨rfl, add_left_cancel hs⟩
  · obtain rfl := sub_eq_zero.mp h
    exact Or.inr ⟨rfl, add_left_cancel (hs.trans (add_comm _ _))⟩

/-- The parabola in the additive group of the field plane is Sidon. -/
theorem parabola_isSidon {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsSidon (Set.range fun r : F => (r, r ^ 2)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ h
  have hs : a + b = c + d := congrArg Prod.fst h
  have hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := congrArg Prod.snd h
  rcases parabola_pair h2 hs hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end ErdosSwarm.Erdos530Parabola
