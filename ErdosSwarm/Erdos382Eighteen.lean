import ErdosSwarm.Erdos382Nine
import ErdosSwarm.PrimeCert

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 18`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 18` (`erdos_382_parts_ii_le_18`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (4347828757731537944, 4347828757731537962)`, so `v - u = 18`, with
`p = 2085144781`. Here `p² = 4347828757731537961 = v - 1` lies in the window. The nineteen
numbers factor as

* `4347828757731537944 = 2³ · 28627 · 465587 · 40776107`
* `4347828757731537945 = 3² · 5 · 31 · 43 · 89 · 60539 · 13452547`
* `4347828757731537946 = 2 · 7 · 487 · 5131249 · 124277453`
* `4347828757731537947 = 11 · 243390841 · 1623960697`
* `4347828757731537948 = 2² · 3 · 23 · 677 · 554137 · 41991127`
* `4347828757731537949 = 13 · 48193 · 158699 · 43729139`
* `4347828757731537950 = 2 · 5² · 827 · 977 · 1223 · 2269 · 38783`
* `4347828757731537951 = 3 · 1249 · 2596871 · 446825923`
* `4347828757731537952 = 2⁵ · 19 · 54872231 · 130321549`
* `4347828757731537953 = 7 · 281 · 577 · 92353 · 41480239`
* `4347828757731537954 = 2 · 3⁵ · 709 · 86371 · 146090501`
* `4347828757731537955 = 5 · 547 · 8935391 · 177910483`
* `4347828757731537956 = 2² · 202049 · 1268461 · 4241101`
* `4347828757731537957 = 3 · 59 · 9721 · 214499 · 11780479`
* `4347828757731537958 = 2 · 11 · 3011 · 12613 · 29833 · 174431`
* `4347828757731537959 = 17² · 1583 · 50993 · 186373049`
* `4347828757731537960 = 2³ · 3 · 5 · 7 · 173 · 200881 · 148938913`
* `4347828757731537961 = 2085144781²`
* `4347828757731537962 = 2 · 13 · 41 · 5113 · 18401 · 43350889`

so the largest prime factor of the product is `2085144781` (the largest other prime is
`1623960697`), and `2085144781²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/eighteen/ps_4e8_21e8.log` (the C search
`experiments/erdos382/fifteen/ps.c`). For every prime `4·10⁸ ≤ p ≤ 2.1·10⁹` it finds the longest
run of consecutive `p`-smooth integers around `p²` and lists the runs with `v - u ≥ 16`. That
search is not exhaustive: it only looks at windows centred on `p²` itself, not on `j·p²` with
`j ≥ 2`. Its first window with `v - u ≥ 18` is this one, at `p = 2085144781`. Together with
`experiments/erdos382/seventeen/ps_1e8_4e8.log` (no run longer than 17 for `10⁸ ≤ p ≤ 4·10⁸`)
and `experiments/erdos382/fifteen/ps_5e5_1e8.log` (none longer than 15 for `p ≤ 10⁸`), it is the
first `j = 1` window with `v - u ≥ 18` among primes `5·10⁵ ≤ p ≤ 2.1·10⁹`.

`p` is certified prime by a Pratt certificate (`ErdosSwarm.PrimeCert.prime_of_lucas`, witness
`10`, `p - 1 = 2² · 3 · 5 · 173 · 200881`), since `norm_num`'s trial division hits the kernel's
recursion limit at this size.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Eighteen

open Erdos382 ErdosSwarm.Erdos382Nine ErdosSwarm.PrimeCert

/-- `2085144781` is prime: a Pratt certificate with witness `10` and
`2085144780 = 2² · 3 · 5 · 173 · 200881`. -/
theorem prime_2085144781 : Nat.Prime 2085144781 :=
  prime_of_lucas 2085144781 10 [(2, 2), (3, 1), (5, 1), (173, 1), (200881, 1)] (by norm_num)
    (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/-- Every member of `[4347828757731537944, 4347828757731537962]` is the product of a list of
positive numbers `≤ 2085144781` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 4347828757731537944 4347828757731537962,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 2085144781 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[2, 2, 2, 28627, 465587, 40776107], by decide⟩
  · exact ⟨[3, 3, 5, 31, 43, 89, 60539, 13452547], by decide⟩
  · exact ⟨[2, 7, 487, 5131249, 124277453], by decide⟩
  · exact ⟨[11, 243390841, 1623960697], by decide⟩
  · exact ⟨[2, 2, 3, 23, 677, 554137, 41991127], by decide⟩
  · exact ⟨[13, 48193, 158699, 43729139], by decide⟩
  · exact ⟨[2, 5, 5, 827, 977, 1223, 2269, 38783], by decide⟩
  · exact ⟨[3, 1249, 2596871, 446825923], by decide⟩
  · exact ⟨[2, 2, 2, 2, 2, 19, 54872231, 130321549], by decide⟩
  · exact ⟨[7, 281, 577, 92353, 41480239], by decide⟩
  · exact ⟨[2, 3, 3, 3, 3, 3, 709, 86371, 146090501], by decide⟩
  · exact ⟨[5, 547, 8935391, 177910483], by decide⟩
  · exact ⟨[2, 2, 202049, 1268461, 4241101], by decide⟩
  · exact ⟨[3, 59, 9721, 214499, 11780479], by decide⟩
  · exact ⟨[2, 11, 3011, 12613, 29833, 174431], by decide⟩
  · exact ⟨[17, 17, 1583, 50993, 186373049], by decide⟩
  · exact ⟨[2, 2, 2, 3, 5, 7, 173, 200881, 148938913], by decide⟩
  · exact ⟨[2085144781, 2085144781], by decide⟩
  · exact ⟨[2, 13, 41, 5113, 18401, 43350889], by decide⟩

/-- `(4347828757731537944, 4347828757731537962)` satisfies `LargestPrimeRepeated`: the largest
prime factor of the product is `2085144781`, and `4347828757731537961 = 2085144781²`. -/
theorem largestPrimeRepeated_4347828757731537944 :
    LargestPrimeRepeated 4347828757731537944 4347828757731537962 := by
  refine largestPrimeRepeated_of_cert (p := 2085144781) (by norm_num) (by norm_num) (by norm_num)
    prime_2085144781 ⟨4347828757731537961, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 18`. -/
theorem erdos_382_parts_ii_le_18 :
    ∀ k : ℕ, k ≤ 18 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨4347828757731537944, 4347828757731537962, largestPrimeRepeated_4347828757731537944,
    by omega⟩

end ErdosSwarm.Erdos382Eighteen

