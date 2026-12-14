import ErdosSwarm.Erdos382Nine
import ErdosSwarm.PrimeCert

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 20`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 20` (`erdos_382_parts_ii_le_20`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (14083836969988510181, 14083836969988510201)`, so `v - u = 20`, with
`p = 3752843851`. Here `p² = 14083836969988510201 = v` is the right end of the window. The
twenty-one numbers factor as

* `14083836969988510181 = 251 · 1181 · 1608461 · 29538391`
* `14083836969988510182 = 2 · 3² · 17 · 1471 · 72353 · 432444469`
* `14083836969988510183 = 89 · 263 · 524983 · 1146119743`
* `14083836969988510184 = 2³ · 623094133 · 2825383081`
* `14083836969988510185 = 3 · 5 · 173 · 1531 · 4723 · 750568771`
* `14083836969988510186 = 2 · 7 · 11 · 127 · 677 · 709 · 1500243119`
* `14083836969988510187 = 61 · 1201 · 2957 · 57107 · 1138433`
* `14083836969988510188 = 2² · 3 · 29 · 30013 · 433813 · 3108349`
* `14083836969988510189 = 37 · 47 · 109 · 541 · 2543 · 54007153`
* `14083836969988510190 = 2 · 5 · 4013 · 2415863 · 145271201`
* `14083836969988510191 = 3⁵ · 16363 · 507599 · 6978001`
* `14083836969988510192 = 2⁴ · 13 · 157 · 229841 · 1876421927`
* `14083836969988510193 = 7 · 73 · 271 · 2903 · 13313 · 2631527`
* `14083836969988510194 = 2 · 3 · 19 · 479 · 86371 · 2986157269`
* `14083836969988510195 = 5 · 547 · 12697367 · 405555211`
* `14083836969988510196 = 2² · 419 · 4596311 · 1828258361`
* `14083836969988510197 = 3 · 11 · 31 · 107 · 131 · 868111 · 1131397`
* `14083836969988510198 = 2 · 83 · 179 · 191 · 3467 · 715768631`
* `14083836969988510199 = 17 · 569 · 430393 · 3382942391`
* `14083836969988510200 = 2³ · 3² · 5² · 7² · 23 · 170197 · 40791781`
* `14083836969988510201 = 3752843851²`

so the largest prime factor of the product is `3752843851` (the largest other prime is
`3382942391`), and `3752843851²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/twenty/ps_35e8_4275e8.log` (the C search
`experiments/erdos382/fifteen/ps.c`). For every prime `3.5·10⁹ ≤ p ≤ 4.275·10⁹` it finds the longest
run of consecutive `p`-smooth integers around `p²` and lists the runs with `v - u ≥ 16`. That
search is not exhaustive: it only looks at windows centred on `p²` itself, not on `j·p²` with
`j ≥ 2`. Its first window with `v - u ≥ 20` is this one, at `p = 3752843851`, and it has no window with
`v - u ≥ 21`. Together with `experiments/erdos382/nineteen/ps_21e8_35e8.log` (no run longer than
19 for `2.1·10⁹ ≤ p ≤ 3.5·10⁹`) and the earlier logs it names, it is the first `j = 1` window with
`v - u ≥ 20` among primes `5·10⁵ ≤ p ≤ 4.275·10⁹`.

`p` is certified prime by a Pratt certificate (`ErdosSwarm.PrimeCert.prime_of_lucas`, witness
`3`, `p - 1 = 2 · 3² · 5² · 7² · 170197`), since `norm_num`'s trial division hits the kernel's
recursion limit at this size.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Twenty

open Erdos382 ErdosSwarm.Erdos382Nine ErdosSwarm.PrimeCert

/-- `3752843851` is prime: a Pratt certificate with witness `3` and
`3752843850 = 2 · 3² · 5² · 7² · 170197`. -/
theorem prime_3752843851 : Nat.Prime 3752843851 :=
  prime_of_lucas 3752843851 3 [(2, 1), (3, 2), (5, 2), (7, 2), (170197, 1)] (by norm_num)
    (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/-- Every member of `[14083836969988510181, 14083836969988510201]` is the product of a list of
positive numbers `≤ 3752843851` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 14083836969988510181 14083836969988510201,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 3752843851 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[251, 1181, 1608461, 29538391], by decide⟩
  · exact ⟨[2, 3, 3, 17, 1471, 72353, 432444469], by decide⟩
  · exact ⟨[89, 263, 524983, 1146119743], by decide⟩
  · exact ⟨[2, 2, 2, 623094133, 2825383081], by decide⟩
  · exact ⟨[3, 5, 173, 1531, 4723, 750568771], by decide⟩
  · exact ⟨[2, 7, 11, 127, 677, 709, 1500243119], by decide⟩
  · exact ⟨[61, 1201, 2957, 57107, 1138433], by decide⟩
  · exact ⟨[2, 2, 3, 29, 30013, 433813, 3108349], by decide⟩
  · exact ⟨[37, 47, 109, 541, 2543, 54007153], by decide⟩
  · exact ⟨[2, 5, 4013, 2415863, 145271201], by decide⟩
  · exact ⟨[3, 3, 3, 3, 3, 16363, 507599, 6978001], by decide⟩
  · exact ⟨[2, 2, 2, 2, 13, 157, 229841, 1876421927], by decide⟩
  · exact ⟨[7, 73, 271, 2903, 13313, 2631527], by decide⟩
  · exact ⟨[2, 3, 19, 479, 86371, 2986157269], by decide⟩
  · exact ⟨[5, 547, 12697367, 405555211], by decide⟩
  · exact ⟨[2, 2, 419, 4596311, 1828258361], by decide⟩
  · exact ⟨[3, 11, 31, 107, 131, 868111, 1131397], by decide⟩
  · exact ⟨[2, 83, 179, 191, 3467, 715768631], by decide⟩
  · exact ⟨[17, 569, 430393, 3382942391], by decide⟩
  · exact ⟨[2, 2, 2, 3, 3, 5, 5, 7, 7, 23, 170197, 40791781], by decide⟩
  · exact ⟨[3752843851, 3752843851], by decide⟩

/-- `(14083836969988510181, 14083836969988510201)` satisfies `LargestPrimeRepeated`: the largest
prime factor of the product is `3752843851`, and `14083836969988510201 = 3752843851²`. -/
theorem largestPrimeRepeated_14083836969988510181 :
    LargestPrimeRepeated 14083836969988510181 14083836969988510201 := by
  refine largestPrimeRepeated_of_cert (p := 3752843851) (by norm_num) (by norm_num) (by norm_num)
    prime_3752843851 ⟨14083836969988510201, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 20`. -/
theorem erdos_382_parts_ii_le_20 :
    ∀ k : ℕ, k ≤ 20 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨14083836969988510181, 14083836969988510201, largestPrimeRepeated_14083836969988510181,
    by omega⟩

end ErdosSwarm.Erdos382Twenty
