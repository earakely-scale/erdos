import FormalConjectures.ErdosProblems.«384»

/-! # The strict prime bound in Erdős problem 384

Formal Conjectures gives `n = 4`, `k = 2` as a counterexample. Every prime
satisfies `2 ≤ p`, so the strict bound `2 * p < 4` fails.
-/

namespace ErdosSwarm.Erdos384

/-- The binomial coefficient `Nat.choose 4 2` has no prime divisor strictly below 2. -/
theorem strict : type_of% @_root_.Erdos384.erdos_384.variants.strict := by
  intro h
  obtain ⟨p, hp, _, hlt⟩ := h 4 2 (by norm_num) (by norm_num) (by decide) (by decide)
  have hp₂ : 2 ≤ p := hp.two_le
  omega

end ErdosSwarm.Erdos384
