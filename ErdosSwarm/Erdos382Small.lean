import FormalConjectures.ErdosProblems.«382»

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 7` and `k ≤ 8`

Erdős Problem 382 (parts.ii) asks whether `v - u` can be arbitrarily large for pairs `u ≤ v`
such that the largest prime `p` dividing `∏_{u ≤ m ≤ v} m` has `p² ∣ ∏ m`
(`Erdos382.LargestPrimeRepeated u v`). This file proves the Formal Conjectures statement
`erdos_382.parts.ii` with the extra hypothesis `k ≤ 7` (`erdos_382_parts_ii_le_7`) and with
`k ≤ 8` (`erdos_382_parts_ii_le_8`).

One pair is enough for each, since the statement is monotone in `k`.

For `k ≤ 7`: `(u, v) = (4541154, 4541161)`, so `v - u = 7`. The eight numbers factor as

* `4541154 = 2 · 3 · 541 · 1399`
* `4541155 = 5 · 739 · 1229`
* `4541156 = 2² · 601 · 1889`
* `4541157 = 3³ · 79 · 2129`
* `4541158 = 2 · 37 · 109 · 563`
* `4541159 = 7 · 17 · 31 · 1231`
* `4541160 = 2³ · 3 · 5 · 13 · 41 · 71`
* `4541161 = 2131²`

so the largest prime factor of the product is `2131`, and `2131²` divides it.

For `k ≤ 8`: `(u, v) = (75047565, 75047573)`, so `v - u = 8`. The nine numbers factor as

* `75047565 = 3 · 5 · 1733 · 2887`
* `75047566 = 2 · 11 · 1093 · 3121`
* `75047567 = 7² · 1087 · 1409`
* `75047568 = 2⁴ · 3 · 19² · 61 · 71`
* `75047569 = 8663²`
* `75047570 = 2 · 5 · 13 · 157 · 3677`
* `75047571 = 3² · 17 · 67 · 7321`
* `75047572 = 2² · 4219 · 4447`
* `75047573 = 173 · 461 · 941`

so the largest prime factor of the product is `8663`, and `8663²` divides it.
`largestPrimeRepeated_4541154` and `largestPrimeRepeated_75047565` check these by
`decide +kernel`, as FC's own test `largestPrimeRepeated_48_50` does.

Computation only, not Lean-checked: `experiments/erdos382/small/win.c` lists, for each
`m ≤ 10¹⁰` with `p² ∣ m` where `p` is the largest prime factor of `m`, the longest window
`[u, v] ∋ m` whose members all have largest prime factor at most `p` (`win_1e10.log`). It finds
23 windows with `v - u = 7`, 6 with `v - u = 8` (this is the first), and one with `v - u = 9`:
`(4928180396, 4928180405)` with `p = 70201`. The `decide +kernel` proof used here did not
finish within 7 minutes on that one, so `k = 9` would need a factorisation certificate.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Small

open Erdos382

/-- `(4541154, 4541161)` satisfies `LargestPrimeRepeated`: the largest prime factor of the
product is `2131`, and `4541161 = 2131²`. -/
theorem largestPrimeRepeated_4541154 : LargestPrimeRepeated 4541154 4541161 := by
  unfold LargestPrimeRepeated
  decide +kernel

/-- `(75047565, 75047573)` satisfies `LargestPrimeRepeated`: the largest prime factor of the
product is `8663`, and `75047569 = 8663²`. -/
theorem largestPrimeRepeated_75047565 : LargestPrimeRepeated 75047565 75047573 := by
  unfold LargestPrimeRepeated
  decide +kernel

/-- FC `erdos_382.parts.ii` for `k ≤ 7`. -/
theorem erdos_382_parts_ii_le_7 :
    ∀ k : ℕ, k ≤ 7 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨4541154, 4541161, largestPrimeRepeated_4541154, by omega⟩

/-- FC `erdos_382.parts.ii` for `k ≤ 8`. -/
theorem erdos_382_parts_ii_le_8 :
    ∀ k : ℕ, k ≤ 8 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨75047565, 75047573, largestPrimeRepeated_75047565, by omega⟩

end ErdosSwarm.Erdos382Small
