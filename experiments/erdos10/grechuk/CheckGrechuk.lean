import ErdosSwarm

/-!
# Check: Erdős #10, `erdos_10.variants.grechuk_example`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos10/grechuk/CheckGrechuk.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos10.erdos_10.variants.grechuk_example :=
  ErdosSwarm.Results.erdos_10_variants_grechuk_example

-- The same statement, written out token for token as in FC 10.lean:98.
section Literal

open Erdos10

example :
    1117175146 ∉ sumPrimeAndTwoPows 3 := ErdosSwarm.Results.erdos_10_variants_grechuk_example

end Literal

-- `sumPrimeAndTwoPows 3` unfolded: no prime `p` and multiset of at most three exponents.
example : ¬ ∃ (p : ℕ) (pows : Multiset ℕ), p.Prime ∧ pows.card ≤ 3 ∧
    p + (pows.map (2 ^ ·)).sum = 1117175146 := by
  rintro ⟨p, pows, hp, hc, h⟩
  exact ErdosSwarm.Erdos10.grechuk_example ⟨p, pows, hp, hc, h⟩

-- Three is sharp for this number: `1117175146 = 9874793 + 2^0 + 2^12 + 2^25 + 2^30`.
example : 1117175146 ∈ Erdos10.sumPrimeAndTwoPows 4 :=
  ⟨9874793, {0, 12, 25, 30}, by norm_num, by simp, by simp⟩

-- The checker is not vacuous: it rejects `s = 2^0 + 2^12 + 2^25 + 2^30`, where `N − s` is prime.
example : ErdosSwarm.Erdos10.ok (2 ^ 0 + 2 ^ 12 + 2 ^ 25 + 2 ^ 30) = false := by decide +kernel

-- `p = 2` is excluded: `N − 2` has 15 binary ones, so it isn't a sum of at most three powers of 2.
example : (Nat.digits 2 (1117175146 - 2)).sum = 15 := by norm_num

-- The largest witness: `19391 ∣ N − (2^0 + 2^20)`.
example : 19391 ∣ 1117175146 - (2 ^ 0 + 2 ^ 20) := by norm_num

#print axioms ErdosSwarm.Results.erdos_10_variants_grechuk_example
#print axioms ErdosSwarm.Erdos10.grechuk_example
