import ErdosSwarm.Erdos944Lattanzio
import ErdosSwarm.Erdos944K6
import ErdosSwarm.Erdos944Odd

/-!
# Erdős #944: Dirac's conjecture for every `k ≥ 5`

FC's solved variant `Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five` (Jensen 2002) asks,
for every `k ≥ 5`, for a graph with chromatic number `k` in which every vertex is critical and no
single edge is critical (`IsErdos944 k 1`). We prove it with three explicit families, all different
from Jensen's construction. Write `m = k - 1 ≥ 4`.

* `m` not prime (this includes `m = 4`, i.e. `k = 5`): Lattanzio's grid complement on
  `ZMod (4ab + 1)` for `m = ab`, `dirac_conjecture_k_sub_one_not_prime`
  (`ErdosSwarm/Erdos944Lattanzio.lean`).
* `m = 5` (`k = 6`): the circulant `C₂₁(1, 3, 4, 5, 6)`, `dirac_six`
  (`ErdosSwarm/Erdos944K6.lean`).
* `m` prime and `m ≥ 7`, hence odd: the complement of `C_{4m+1}(±{1, 3, 5, 7, 8, 9, 11})`,
  `Odd.exists_isErdos944` (`ErdosSwarm/Erdos944Odd.lean`).

The open problem `erdos_944` itself (all `k ≥ 4` and `r ≥ 1`) is not claimed here.
-/

universe u

namespace ErdosSwarm.Erdos944

/-- **Dirac's conjecture for `k ≥ 5`** (Jensen 2002), FC's
`Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five`, by a case split on `k - 1`: not prime
(Lattanzio), `5` (`C₂₁(1, 3, 4, 5, 6)`), or an odd prime `≥ 7` (the circulant family on
`ZMod (4(k-1) + 1)`). -/
theorem dirac_conjecture_k_ge_five :
    type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{u} := by
  intro k hk
  by_cases hp : (k - 1).Prime
  · rcases (by omega : k - 1 = 4 ∨ k - 1 = 5 ∨ k - 1 = 6 ∨ 7 ≤ k - 1) with h | h | h | h
    · rw [h] at hp
      norm_num at hp
    · rw [show k = 6 by omega]
      exact dirac_six.{u}
    · rw [h] at hp
      norm_num at hp
    · have hodd : Odd (k - 1) := hp.odd_of_ne_two (by omega)
      have hex := Odd.exists_isErdos944.{u} h hodd
      rwa [show k - 1 + 1 = k by omega] at hex
  · exact dirac_conjecture_k_sub_one_not_prime.{u} k (by omega) hp

end ErdosSwarm.Erdos944
