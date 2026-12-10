import ErdosSwarm

/-!
Fixture for Erdős #470, `variants.abundancy_index`: if no weird number is odd, every weird
number has abundancy index `σ(n)/n < 4`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos470

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos470.erdos_470.variants.abundancy_index :=
  ErdosSwarm.Results.erdos_470_variants_abundancy_index

example : type_of% @_root_.Erdos470.erdos_470.variants.abundancy_index :=
  ErdosSwarm.Erdos470.abundancy_index

namespace Erdos470

-- the FC statement, token for token (FC 470.lean, inside `namespace Erdos470`)
example :
    (∀ n : ℕ, n.Weird → ¬Odd n) → ∀ n, n.Weird → AbundancyIndex n < 4 :=
  ErdosSwarm.Results.erdos_470_variants_abundancy_index

end Erdos470

-- the smallest weird number, `70`: abundant (`σ(70) - 70 = 74 > 70`) and not pseudoperfect
-- (no subset of `{1, 2, 5, 7, 10, 14, 35}` sums to `70`); its abundancy index is `72/35 < 4`
example : Nat.Weird 70 := by
  refine ⟨?_, ?_⟩
  · unfold Nat.Abundant; decide
  · rw [Nat.not_pseudoperfect_iff_forall]
    right
    intro s hs
    have : s ∈ (Nat.properDivisors 70).powerset := Finset.mem_powerset.2 hs
    revert s
    decide +kernel

example : Erdos470.AbundancyIndex 70 = 72 / 35 := by
  unfold Erdos470.AbundancyIndex
  rw [show ∑ d ∈ Nat.divisors 70, d = 144 by decide]
  norm_num

-- the steps: multiples of pseudoperfect numbers are pseudoperfect (`6 = 1 + 2 + 3` gives
-- `12 = 2 + 4 + 6`), powers of two are deficient, and `σ(2^k m) = σ(2^k) σ(m)` for odd `m`
example : (2 * 6).Pseudoperfect :=
  pseudoperfect_mul ⟨by norm_num, {1, 2, 3}, by decide, by decide⟩ (by norm_num)
example : ∑ d ∈ (2 ^ 3).divisors, d < 2 * 2 ^ 3 := sum_divisors_two_pow_lt 3
example : ∑ d ∈ (2 ^ 1 * 35).divisors, d =
    (∑ d ∈ (2 ^ 1).divisors, d) * ∑ d ∈ (35 : ℕ).divisors, d :=
  sum_divisors_two_pow_mul (by decide)
example : ∑ d ∈ (2 * 35 : ℕ).divisors, d =
    (∑ d ∈ (2 : ℕ).divisors, d) * ∑ d ∈ (35 : ℕ).divisors, d := by
  simpa using sum_divisors_two_pow_mul (k := 1) (m := 35) (by decide)
example (hodd : ∀ n : ℕ, n.Weird → ¬Odd n) {n : ℕ} (hn : n.Weird) :
    ∑ d ∈ n.divisors, d < 4 * n := sum_divisors_lt_four_mul hodd hn

/--
info: 'ErdosSwarm.Erdos470.abundancy_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos470.abundancy_index

/--
info: 'ErdosSwarm.Results.erdos_470_variants_abundancy_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_470_variants_abundancy_index
