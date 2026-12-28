import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Erdős #530 — Sidon pairs of natural numbers

For distinct `a` and `b`, the mixed sum lies strictly between the two doubles.
The same Sidon property holds when the pair reduces to a singleton.
-/

namespace ErdosSwarm

theorem isSidon_pair (a b : ℕ) : IsSidon ({a, b} : Set ℕ) := by
  intro i hi j hj k hk l hl h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk hl
  omega

end ErdosSwarm
