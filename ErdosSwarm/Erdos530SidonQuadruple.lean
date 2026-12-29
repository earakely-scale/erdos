import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Sidon quadruples of natural numbers (Erdős Problem 530)

Two different unordered pairs with the same sum cannot share a summand.
If one pair repeats a summand, the three values form an arithmetic progression.
With four distinct values, only the outer and inner pairs can have equal sums.
-/

namespace ErdosSwarm

/-- Four increasing naturals form a Sidon set iff they contain no three-term arithmetic
progression and the sum of the extremes differs from the sum of the middle terms. -/
theorem isSidon_quadruple_iff {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsSidon ({a, b, c, d} : Set ℕ) ↔
      a + c ≠ 2 * b ∧ a + d ≠ 2 * b ∧ a + d ≠ 2 * c ∧ b + d ≠ 2 * c ∧ a + d ≠ b + c := by
  constructor
  · intro h
    have ha : a ∈ ({a, b, c, d} : Set ℕ) := by simp
    have hb : b ∈ ({a, b, c, d} : Set ℕ) := by simp
    have hc : c ∈ ({a, b, c, d} : Set ℕ) := by simp
    have hd : d ∈ ({a, b, c, d} : Set ℕ) := by simp
    simp only [two_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
    · have := h a ha b hb c hc b hb heq
      omega
    · have := h a ha b hb d hd b hb heq
      omega
    · have := h a ha c hc d hd c hc heq
      omega
    · have := h b hb c hc d hd c hc heq
      omega
    · have := h a ha b hb d hd c hc heq
      omega
  · intro h i hi j hj k hk l hl heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk hl
    omega

end ErdosSwarm
