import ErdosSwarm.Erdos382Nine

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 15`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 15` (`erdos_382_parts_ii_le_15`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (52629641927627, 52629641927642)`, so `v - u = 15`, with `p = 7254629`.
Here `p² = 52629641927641` is the second-to-last member of the window. The sixteen numbers factor as

* `52629641927627 = 61 · 491 · 4591 · 382747`
* `52629641927628 = 2² · 3 · 829 · 17573 · 301057`
* `52629641927629 = 13 · 997609 · 4058137`
* `52629641927630 = 2 · 5 · 919 · 1609 · 3559253`
* `52629641927631 = 3² · 71 · 227 · 439 · 826493`
* `52629641927632 = 2⁴ · 7 · 11 · 67 · 11777 · 54139`
* `52629641927633 = 41 · 234361 · 5477233`
* `52629641927634 = 2 · 3 · 19² · 131 · 1699 · 109171`
* `52629641927635 = 5 · 139 · 110161 · 687413`
* `52629641927636 = 2² · 29 · 79 · 6569 · 874271`
* `52629641927637 = 3 · 17 · 37 · 65357 · 426743`
* `52629641927638 = 2 · 59 · 99371 · 4488371`
* `52629641927639 = 7 · 863 · 29881 · 291559`
* `52629641927640 = 2³ · 3³ · 5 · 97 · 101 · 277 · 17957`
* `52629641927641 = 7254629²`
* `52629641927642 = 2 · 13 · 898409 · 2253113`

so the largest prime factor of the product is `7254629` (the largest other prime is `5477233`), and
`7254629²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/fifteen/ps_5e5_1e8.log` (the C search
`experiments/erdos382/fifteen/ps.c`). For every prime `5·10⁵ ≤ p ≤ 10⁸` it finds the longest run
of consecutive `p`-smooth integers around `p²`. That search is not exhaustive: it only looks at
windows centred on `p²` itself, not on `j·p²` with `j ≥ 2`. The windows it finds with `v - u = 12`,
`13` and `15` first occur at `p = 660683`, `4237033` and `7254629`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Fifteen

open Erdos382 ErdosSwarm.Erdos382Nine

/-- Every member of `[52629641927627, 52629641927642]` is the product of a list of positive
numbers `≤ 7254629` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 52629641927627 52629641927642,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 7254629 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[61, 491, 4591, 382747], by decide⟩
  · exact ⟨[2, 2, 3, 829, 17573, 301057], by decide⟩
  · exact ⟨[13, 997609, 4058137], by decide⟩
  · exact ⟨[2, 5, 919, 1609, 3559253], by decide⟩
  · exact ⟨[3, 3, 71, 227, 439, 826493], by decide⟩
  · exact ⟨[2, 2, 2, 2, 7, 11, 67, 11777, 54139], by decide⟩
  · exact ⟨[41, 234361, 5477233], by decide⟩
  · exact ⟨[2, 3, 19, 19, 131, 1699, 109171], by decide⟩
  · exact ⟨[5, 139, 110161, 687413], by decide⟩
  · exact ⟨[2, 2, 29, 79, 6569, 874271], by decide⟩
  · exact ⟨[3, 17, 37, 65357, 426743], by decide⟩
  · exact ⟨[2, 59, 99371, 4488371], by decide⟩
  · exact ⟨[7, 863, 29881, 291559], by decide⟩
  · exact ⟨[2, 2, 2, 3, 3, 3, 5, 97, 101, 277, 17957], by decide⟩
  · exact ⟨[7254629, 7254629], by decide⟩
  · exact ⟨[2, 13, 898409, 2253113], by decide⟩

/-- `(52629641927627, 52629641927642)` satisfies `LargestPrimeRepeated`: the largest prime factor
of the product is `7254629`, and `52629641927641 = 7254629²`. -/
theorem largestPrimeRepeated_52629641927627 :
    LargestPrimeRepeated 52629641927627 52629641927642 := by
  refine largestPrimeRepeated_of_cert (p := 7254629) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨52629641927641, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 15`. -/
theorem erdos_382_parts_ii_le_15 :
    ∀ k : ℕ, k ≤ 15 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨52629641927627, 52629641927642, largestPrimeRepeated_52629641927627, by omega⟩

end ErdosSwarm.Erdos382Fifteen
