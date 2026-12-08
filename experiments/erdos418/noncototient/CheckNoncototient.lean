import ErdosSwarm

/-! Root-only fixture for `ErdosSwarm.Erdos418Noncototient`: Browkin–Schinzel (1995). Rechecks
the pinned `Erdos418.erdos_418` and `Erdos418.erdos_418.variants.soln` via `type_of%`, the
noncototients `2 * 509203` and `4 * 509203`, and the general reduction lemma. -/

open ErdosSwarm.Erdos418

namespace CheckNoncototient

-- The pinned main statement: infinitely many integers are not of the form `n - φ n`.
example : type_of% @Erdos418.erdos_418 := infinite_noncototient

example : { (n - n.totient : ℕ) | n }ᶜ.Infinite := infinite_noncototient

-- The pinned solution variant: every `2 ^ (k + 1) * 509203` is a noncototient.
example : type_of% @Erdos418.erdos_418.variants.soln := variants_soln

example : { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := variants_soln

-- `2 * 509203 = 1018406` and `4 * 509203 = 2036812` are noncototients (k = 0 and k = 1).
example : 2 * 509203 ∈ { (n - n.totient : ℕ) | n }ᶜ := variants_soln ⟨0, by norm_num⟩

example : 4 * 509203 ∈ { (n - n.totient : ℕ) | n }ᶜ := variants_soln ⟨1, by norm_num⟩

example : ∀ n : ℕ, n - n.totient ≠ 1018406 := fun n =>
  by simpa using sub_totient_ne_two_pow_succ_mul_509203 0 n

example : ∀ n : ℕ, n - n.totient ≠ 2036812 := fun n =>
  by simpa using sub_totient_ne_two_pow_succ_mul_509203 1 n

-- The reduction for any odd prime `P` with `P + 1` not a power of two.
example {P : ℕ} (hP : P.Prime) (hPodd : Odd P) (hP1 : ∀ i : ℕ, P + 1 ≠ 2 ^ i)
    (hcov : ∀ j : ℕ, 1 ≤ j → ¬ (P * 2 ^ j - 1).Prime)
    (hC : ∀ t : ℕ, Odd t → 2 * t - t.totient ≠ 2 * P) (k n : ℕ) :
    n - n.totient ≠ 2 ^ (k + 1) * P :=
  sub_totient_ne_two_pow_mul hP hPodd hP1 hcov hC k n

end CheckNoncototient

#print axioms infinite_noncototient
#print axioms variants_soln
#print axioms sub_totient_ne_two_pow_succ_mul_509203
