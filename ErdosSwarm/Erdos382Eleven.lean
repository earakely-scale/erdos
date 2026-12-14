import ErdosSwarm.Erdos382Nine

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 11`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 11` (`erdos_382_parts_ii_le_11`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (111460496439, 111460496450)`, so `v - u = 11`, with `p = 333857`.
Here `p² = 111460496449` is the second-to-last member of the window. The twelve numbers factor as

* `111460496439 = 3 · 151603 · 245071`
* `111460496440 = 2³ · 5 · 79 · 2113 · 16693`
* `111460496441 = 7² · 15241 · 149249`
* `111460496442 = 2 · 3 · 19 · 137 · 223 · 32003`
* `111460496443 = 23 · 48623 · 99667`
* `111460496444 = 2² · 11 · 23869 · 106129`
* `111460496445 = 3³ · 5 · 563 · 593 · 2473`
* `111460496446 = 2 · 13 · 397 · 1019 · 10597`
* `111460496447 = 17 · 263 · 881 · 28297`
* `111460496448 = 2⁶ · 3 · 7 · 7949 · 10433`
* `111460496449 = 333857²`
* `111460496450 = 2 · 5² · 37 · 349 · 172633`

so the largest prime factor of the product is `333857` (the largest other prime is `245071`), and
`333857²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/eleven/win_6e10_1_8e11.log` (the C sieve
`experiments/erdos382/small/win.c`, windows with `v - u ≥ 8` for `6·10¹⁰ ≤ m ≤ 1.8·10¹¹`, where `m`
is the member divisible by `p²`) lists this window as the first one with `v - u ≥ 11`. Together
with the `k ≤ 10` logs, none with `v - u ≥ 11` has `m < 111460496449`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Eleven

open Erdos382 ErdosSwarm.Erdos382Nine

/-- Every member of `[111460496439, 111460496450]` is the product of a list of positive numbers
`≤ 333857` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 111460496439 111460496450,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 333857 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[3, 151603, 245071], by decide⟩
  · exact ⟨[2, 2, 2, 5, 79, 2113, 16693], by decide⟩
  · exact ⟨[7, 7, 15241, 149249], by decide⟩
  · exact ⟨[2, 3, 19, 137, 223, 32003], by decide⟩
  · exact ⟨[23, 48623, 99667], by decide⟩
  · exact ⟨[2, 2, 11, 23869, 106129], by decide⟩
  · exact ⟨[3, 3, 3, 5, 563, 593, 2473], by decide⟩
  · exact ⟨[2, 13, 397, 1019, 10597], by decide⟩
  · exact ⟨[17, 263, 881, 28297], by decide⟩
  · exact ⟨[2, 2, 2, 2, 2, 2, 3, 7, 7949, 10433], by decide⟩
  · exact ⟨[333857, 333857], by decide⟩
  · exact ⟨[2, 5, 5, 37, 349, 172633], by decide⟩

/-- `(111460496439, 111460496450)` satisfies `LargestPrimeRepeated`: the largest prime factor of
the product is `333857`, and `111460496449 = 333857²`. -/
theorem largestPrimeRepeated_111460496439 : LargestPrimeRepeated 111460496439 111460496450 := by
  refine largestPrimeRepeated_of_cert (p := 333857) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨111460496449, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 11`. -/
theorem erdos_382_parts_ii_le_11 :
    ∀ k : ℕ, k ≤ 11 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨111460496439, 111460496450, largestPrimeRepeated_111460496439, by omega⟩

end ErdosSwarm.Erdos382Eleven
