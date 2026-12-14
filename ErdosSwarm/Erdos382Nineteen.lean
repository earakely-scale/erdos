import ErdosSwarm.Erdos382Nine
import ErdosSwarm.PrimeCert

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 19`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 19` (`erdos_382_parts_ii_le_19`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (9413433889652568153, 9413433889652568172)`, so `v - u = 19`, with
`p = 3068131987`. Here `p² = 9413433889652568169 = u + 16` lies in the window. The twenty
numbers factor as

* `9413433889652568153 = 3 · 7 · 59 · 173 · 2476297 · 17734867`
* `9413433889652568154 = 2 · 127 · 116456227 · 318237713`
* `9413433889652568155 = 5 · 31 · 827 · 1206433 · 60870611`
* `9413433889652568156 = 2² · 3 · 8713 · 729473 · 123421237`
* `9413433889652568157 = 10957 · 1874903 · 458223767`
* `9413433889652568158 = 2 · 89 · 9631 · 2211257 · 2483233`
* `9413433889652568159 = 3² · 5689 · 3767053 · 48805403`
* `9413433889652568160 = 2⁵ · 5 · 7 · 11 · 17 · 1049 · 10753 · 3984587`
* `9413433889652568161 = 13721 · 520649 · 1317702209`
* `9413433889652568162 = 2 · 3 · 787 · 1797181 · 1109252141`
* `9413433889652568163 = 29 · 167 · 859 · 67801 · 33373699`
* `9413433889652568164 = 2² · 2521 · 2142521 · 435702601`
* `9413433889652568165 = 3 · 5 · 13 · 19 · 23 · 180023 · 613626397`
* `9413433889652568166 = 2 · 193 · 19501 · 843503 · 1482577`
* `9413433889652568167 = 7 · 313 · 1697 · 155783 · 16251887`
* `9413433889652568168 = 2³ · 3³ · 47 · 137 · 139 · 857 · 56817259`
* `9413433889652568169 = 3068131987²`
* `9413433889652568170 = 2 · 5 · 397 · 1153 · 1553 · 1324209829`
* `9413433889652568171 = 3 · 11 · 1091 · 3039139 · 86031763`
* `9413433889652568172 = 2² · 2179 · 3571 · 135787 · 2227321`

so the largest prime factor of the product is `3068131987` (the largest other prime is
`1324209829`), and `3068131987²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/nineteen/ps_21e8_35e8.log` (the C search
`experiments/erdos382/fifteen/ps.c`). For every prime `2.1·10⁹ ≤ p ≤ 3.5·10⁹` it finds the longest
run of consecutive `p`-smooth integers around `p²` and lists the runs with `v - u ≥ 16`. That
search is not exhaustive: it only looks at windows centred on `p²` itself, not on `j·p²` with
`j ≥ 2`. Its first window with `v - u ≥ 19` is this one, at `p = 3068131987`. Together with
`experiments/erdos382/eighteen/ps_4e8_21e8.log` (no run longer than 18 for
`4·10⁸ ≤ p ≤ 2.1·10⁹`) and the earlier logs it names, it is the first `j = 1` window with
`v - u ≥ 19` among primes `5·10⁵ ≤ p ≤ 3.5·10⁹`.

`p` is certified prime by a Pratt certificate (`ErdosSwarm.PrimeCert.prime_of_lucas`, witness
`2`, `p - 1 = 2 · 3³ · 56817259`), since `norm_num`'s trial division hits the kernel's
recursion limit at this size.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Nineteen

open Erdos382 ErdosSwarm.Erdos382Nine ErdosSwarm.PrimeCert

/-- `3068131987` is prime: a Pratt certificate with witness `2` and
`3068131986 = 2 · 3³ · 56817259`. -/
theorem prime_3068131987 : Nat.Prime 3068131987 :=
  prime_of_lucas 3068131987 2 [(2, 1), (3, 3), (56817259, 1)] (by norm_num)
    (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/-- Every member of `[9413433889652568153, 9413433889652568172]` is the product of a list of
positive numbers `≤ 3068131987` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 9413433889652568153 9413433889652568172,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 3068131987 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[3, 7, 59, 173, 2476297, 17734867], by decide⟩
  · exact ⟨[2, 127, 116456227, 318237713], by decide⟩
  · exact ⟨[5, 31, 827, 1206433, 60870611], by decide⟩
  · exact ⟨[2, 2, 3, 8713, 729473, 123421237], by decide⟩
  · exact ⟨[10957, 1874903, 458223767], by decide⟩
  · exact ⟨[2, 89, 9631, 2211257, 2483233], by decide⟩
  · exact ⟨[3, 3, 5689, 3767053, 48805403], by decide⟩
  · exact ⟨[2, 2, 2, 2, 2, 5, 7, 11, 17, 1049, 10753, 3984587], by decide⟩
  · exact ⟨[13721, 520649, 1317702209], by decide⟩
  · exact ⟨[2, 3, 787, 1797181, 1109252141], by decide⟩
  · exact ⟨[29, 167, 859, 67801, 33373699], by decide⟩
  · exact ⟨[2, 2, 2521, 2142521, 435702601], by decide⟩
  · exact ⟨[3, 5, 13, 19, 23, 180023, 613626397], by decide⟩
  · exact ⟨[2, 193, 19501, 843503, 1482577], by decide⟩
  · exact ⟨[7, 313, 1697, 155783, 16251887], by decide⟩
  · exact ⟨[2, 2, 2, 3, 3, 3, 47, 137, 139, 857, 56817259], by decide⟩
  · exact ⟨[3068131987, 3068131987], by decide⟩
  · exact ⟨[2, 5, 397, 1153, 1553, 1324209829], by decide⟩
  · exact ⟨[3, 11, 1091, 3039139, 86031763], by decide⟩
  · exact ⟨[2, 2, 2179, 3571, 135787, 2227321], by decide⟩

/-- `(9413433889652568153, 9413433889652568172)` satisfies `LargestPrimeRepeated`: the largest
prime factor of the product is `3068131987`, and `9413433889652568169 = 3068131987²`. -/
theorem largestPrimeRepeated_9413433889652568153 :
    LargestPrimeRepeated 9413433889652568153 9413433889652568172 := by
  refine largestPrimeRepeated_of_cert (p := 3068131987) (by norm_num) (by norm_num) (by norm_num)
    prime_3068131987 ⟨9413433889652568169, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 19`. -/
theorem erdos_382_parts_ii_le_19 :
    ∀ k : ℕ, k ≤ 19 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨9413433889652568153, 9413433889652568172, largestPrimeRepeated_9413433889652568153,
    by omega⟩

end ErdosSwarm.Erdos382Nineteen
