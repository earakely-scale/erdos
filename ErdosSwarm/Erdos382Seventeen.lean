import ErdosSwarm.Erdos382Nine

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 17`, by a factor certificate

This file proves the Formal Conjectures statement `erdos_382.parts.ii` with the extra hypothesis
`k ≤ 17` (`erdos_382_parts_ii_le_17`). It reuses the certificate lemma
`ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert` of the `k ≤ 9` module.

The witness is `(u, v) = (12339873448110272, 12339873448110289)`, so `v - u = 17`, with
`p = 111084983`. Here `p² = 12339873448110289` is the last member of the window. The eighteen
numbers factor as

* `12339873448110272 = 2⁶ · 127 · 414503 · 3662683`
* `12339873448110273 = 3 · 13 · 17 · 53 · 131 · 1279 · 2095943`
* `12339873448110274 = 2 · 11² · 478063 · 106662119`
* `12339873448110275 = 5² · 101 · 5483 · 16843 · 52919`
* `12339873448110276 = 2² · 3 · 29 · 4387367 · 8082161`
* `12339873448110277 = 13451 · 298799 · 3070273`
* `12339873448110278 = 2 · 7 · 1451 · 9377 · 64781551`
* `12339873448110279 = 3² · 31 · 67 · 107 · 409 · 15084281`
* `12339873448110280 = 2³ · 5 · 23 · 1549 · 1559 · 5554249`
* `12339873448110281 = 41 · 743 · 14489 · 27957583`
* `12339873448110282 = 2 · 3 · 59 · 277 · 22699 · 5543971`
* `12339873448110283 = 149 · 3268103 · 25341289`
* `12339873448110284 = 2² · 44332831 · 69586541`
* `12339873448110285 = 3 · 5 · 7 · 11 · 79 · 103 · 19609 · 66959`
* `12339873448110286 = 2 · 13 · 1187 · 21397 · 18686749`
* `12339873448110287 = 599 · 195127 · 105576319`
* `12339873448110288 = 2⁴ · 3² · 19 · 97 · 199 · 7753 · 30137`
* `12339873448110289 = 111084983²`

so the largest prime factor of the product is `111084983` (the largest other prime is
`106662119`), and `111084983²` divides it.

Computation only, not Lean-checked: `experiments/erdos382/seventeen/ps_1e8_4e8.log` (the C search
`experiments/erdos382/fifteen/ps.c`). For every prime `10⁸ ≤ p ≤ 4·10⁸` it finds the longest run
of consecutive `p`-smooth integers around `p²` and lists the runs with `v - u ≥ 15`. That search
is not exhaustive: it only looks at windows centred on `p²` itself, not on `j·p²` with `j ≥ 2`.
Its first window with `v - u ≥ 16` is this one, at `p = 111084983`. Together with
`experiments/erdos382/fifteen/ps_5e5_1e8.log` (no run longer than 15 for `p ≤ 10⁸`) it is the
first `j = 1` window with `v - u ≥ 16` among primes `5·10⁵ ≤ p ≤ 4·10⁸`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Seventeen

open Erdos382 ErdosSwarm.Erdos382Nine

/-- Every member of `[12339873448110272, 12339873448110289]` is the product of a list of positive
numbers `≤ 111084983` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 12339873448110272 12339873448110289,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 111084983 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[2, 2, 2, 2, 2, 2, 127, 414503, 3662683], by decide⟩
  · exact ⟨[3, 13, 17, 53, 131, 1279, 2095943], by decide⟩
  · exact ⟨[2, 11, 11, 478063, 106662119], by decide⟩
  · exact ⟨[5, 5, 101, 5483, 16843, 52919], by decide⟩
  · exact ⟨[2, 2, 3, 29, 4387367, 8082161], by decide⟩
  · exact ⟨[13451, 298799, 3070273], by decide⟩
  · exact ⟨[2, 7, 1451, 9377, 64781551], by decide⟩
  · exact ⟨[3, 3, 31, 67, 107, 409, 15084281], by decide⟩
  · exact ⟨[2, 2, 2, 5, 23, 1549, 1559, 5554249], by decide⟩
  · exact ⟨[41, 743, 14489, 27957583], by decide⟩
  · exact ⟨[2, 3, 59, 277, 22699, 5543971], by decide⟩
  · exact ⟨[149, 3268103, 25341289], by decide⟩
  · exact ⟨[2, 2, 44332831, 69586541], by decide⟩
  · exact ⟨[3, 5, 7, 11, 79, 103, 19609, 66959], by decide⟩
  · exact ⟨[2, 13, 1187, 21397, 18686749], by decide⟩
  · exact ⟨[599, 195127, 105576319], by decide⟩
  · exact ⟨[2, 2, 2, 2, 3, 3, 19, 97, 199, 7753, 30137], by decide⟩
  · exact ⟨[111084983, 111084983], by decide⟩

/-- `(12339873448110272, 12339873448110289)` satisfies `LargestPrimeRepeated`: the largest prime
factor of the product is `111084983`, and `12339873448110289 = 111084983²`. -/
theorem largestPrimeRepeated_12339873448110272 :
    LargestPrimeRepeated 12339873448110272 12339873448110289 := by
  refine largestPrimeRepeated_of_cert (p := 111084983) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨12339873448110289, by norm_num, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 17`. -/
theorem erdos_382_parts_ii_le_17 :
    ∀ k : ℕ, k ≤ 17 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨12339873448110272, 12339873448110289, largestPrimeRepeated_12339873448110272,
    by omega⟩

end ErdosSwarm.Erdos382Seventeen
