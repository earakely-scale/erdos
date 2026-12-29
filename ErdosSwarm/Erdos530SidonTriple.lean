import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Sidon triples of natural numbers (Erdős Problem 530)

Among the six unordered pair sums of three increasing naturals, only the sum
of the endpoints and twice the middle term can coincide.
-/

namespace ErdosSwarm

/-- Three increasing naturals form a Sidon set iff they are not in arithmetic progression. -/
theorem isSidon_triple_iff {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    IsSidon ({a, b, c} : Set ℕ) ↔ a + c ≠ 2 * b := by
  constructor
  · intro h heq
    have hpair := h a (by simp) b (by simp) c (by simp) b (by simp) (heq.trans (two_mul b))
    omega
  · intro h i hi j hj k hk l hl heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk hl
    omega

end ErdosSwarm
