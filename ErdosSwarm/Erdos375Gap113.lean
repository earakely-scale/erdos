import ErdosSwarm.Erdos375Small

/-!
# Grimm's conjecture between the primes 113 and 127

We specialize `erdos_375_le_100000` to the block of thirteen composite integers
starting at 114.
-/

namespace ErdosSwarm.Erdos375Small

/-- The thirteen composites `114, …, 126` have distinct prime divisors `p i ∣ 114 + i`. -/
theorem grimm_113 : ∃ p : Fin 13 → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ 113 + i + 1 := by
  apply erdos_375_le_100000 113 (by decide) (by decide) 13
  decide

end ErdosSwarm.Erdos375Small
