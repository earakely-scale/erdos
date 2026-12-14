import ErdosSwarm.Erdos382Nine

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 10`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 10` (`erdos_382_parts_ii_le_10`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (40533366231, 40533366241)`, so `v - u = 10`, with `p = 201329`. The
eleven numbers factor as

* `40533366231 = 3² · 26723 · 168533`
* `40533366232 = 2³ · 43 · 2341 · 50333`
* `40533366233 = 23 · 31 · 1151 · 49391`
* `40533366234 = 2 · 3 · 277 · 2801 · 8707`
* `40533366235 = 5 · 19 · 53 · 97 · 149 · 557`
* `40533366236 = 2² · 11 · 29 · 691 · 45971`
* `40533366237 = 3 · 7 · 13 · 17 · 911 · 9587`
* `40533366238 = 2 · 114277 · 177347`
* `40533366239 = 151 · 12241 · 21929`
* `40533366240 = 2⁵ · 3² · 5 · 2237 · 12583`
* `40533366241 = 201329²`

so the largest prime factor of the product is `201329`, and `201329²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/ten/win_4e10_6e10.log` (the C sieve
`experiments/erdos382/small/win.c`, windows with `v - u ≥ 8` for `4·10¹⁰ ≤ m ≤ 6·10¹⁰`) lists this
window as the only one with `v - u ≥ 10` there. Together with the `k ≤ 9` logs, none with
`v - u ≥ 10` exists for `m < 4·10¹⁰`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Ten

open Erdos382 ErdosSwarm.Erdos382Nine

/-- Every member of `[40533366231, 40533366241]` is the product of a list of positive numbers
`≤ 201329` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 40533366231 40533366241,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 201329 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[3, 3, 26723, 168533], by decide⟩
  · exact ⟨[2, 2, 2, 43, 2341, 50333], by decide⟩
  · exact ⟨[23, 31, 1151, 49391], by decide⟩
  · exact ⟨[2, 3, 277, 2801, 8707], by decide⟩
  · exact ⟨[5, 19, 53, 97, 149, 557], by decide⟩
  · exact ⟨[2, 2, 11, 29, 691, 45971], by decide⟩
  · exact ⟨[3, 7, 13, 17, 911, 9587], by decide⟩
  · exact ⟨[2, 114277, 177347], by decide⟩
  · exact ⟨[151, 12241, 21929], by decide⟩
  · exact ⟨[2, 2, 2, 2, 2, 3, 3, 5, 2237, 12583], by decide⟩
  · exact ⟨[201329, 201329], by decide⟩

/-- `(40533366231, 40533366241)` satisfies `LargestPrimeRepeated`: the largest prime factor of
the product is `201329`, and `40533366241 = 201329²`. -/
theorem largestPrimeRepeated_40533366231 : LargestPrimeRepeated 40533366231 40533366241 := by
  refine largestPrimeRepeated_of_cert (p := 201329) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨40533366241, by simp, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 10`. -/
theorem erdos_382_parts_ii_le_10 :
    ∀ k : ℕ, k ≤ 10 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨40533366231, 40533366241, largestPrimeRepeated_40533366231, by omega⟩

end ErdosSwarm.Erdos382Ten
