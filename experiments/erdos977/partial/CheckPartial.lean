import ErdosSwarm

/-!
# Fixture: Erdős #977, partial `variants.schinzel` (`P(2^n - 1) > 2n` unless `n ≡ 4 mod 8`)

Checks through `import ErdosSwarm` that:
* `two_mul_lt_of_mod_eight_ne_four` gives `2n < P(2^n - 1)` at `n = 9` (odd), `10` and `18`
  (`n ≡ 2 mod 4` with `n + 1` prime and `2` a primitive root modulo `n + 1`), `14` and `16`;
* the hypothesis `n % 8 ≠ 4` (or `n > 12`) can't be dropped: at `n = 12`, `13` is prime,
  `ord₁₃(2) = 12` and `P(2^12 - 1) = P(4095) = 13 < 24`;
* the Aurifeuillian case is not empty: at `n = 28`, `29` is prime and `ord₂₉(2) = 28`, and still
  `127 ∣ 2^28 - 1`, so `56 < P(2^28 - 1)`;
* the Formal Conjectures statement `Erdos977.erdos_977.variants.schinzel`, restated token for
  token, follows from the Aurifeuillian case via `schinzel_of_aurifeuillian`.
-/

namespace Erdos977

open Filter

open ErdosSwarm.Erdos977

/-- The FC statement `erdos_977.variants.schinzel`, token for token, from the Aurifeuillian
case. -/
example (h : ∀ n : ℕ, 12 < n → n % 8 = 4 → (n + 1).Prime → orderOf (2 : ZMod (n + 1)) = n →
      2 * n < Nat.maxPrimeFac (2 ^ n - 1)) :
    ∀ n : ℕ, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1) :=
  schinzel_of_aurifeuillian h

example (h : ∀ n : ℕ, 12 < n → n % 8 = 4 → (n + 1).Prime → orderOf (2 : ZMod (n + 1)) = n →
      2 * n < Nat.maxPrimeFac (2 ^ n - 1)) :
    type_of% @Erdos977.erdos_977.variants.schinzel :=
  schinzel_of_aurifeuillian h

/-- Instances of the partial theorem. -/
example : 2 * 9 < Nat.maxPrimeFac (2 ^ 9 - 1) :=
  two_mul_lt_of_mod_eight_ne_four (by norm_num) (by norm_num) (by norm_num)

example : 2 * 10 < Nat.maxPrimeFac (2 ^ 10 - 1) :=
  two_mul_lt_of_mod_eight_ne_four (by norm_num) (by norm_num) (by norm_num)

example : 2 * 14 < Nat.maxPrimeFac (2 ^ 14 - 1) :=
  two_mul_lt_of_mod_eight_ne_four (by norm_num) (by norm_num) (by norm_num)

example : 2 * 16 < Nat.maxPrimeFac (2 ^ 16 - 1) :=
  two_mul_lt_of_mod_eight_ne_four (by norm_num) (by norm_num) (by norm_num)

example : 2 * 18 < Nat.maxPrimeFac (2 ^ 18 - 1) :=
  two_mul_lt_of_mod_eight_ne_four (by norm_num) (by norm_num) (by norm_num)

/-- At `n = 10` and `n = 18`, `n + 1` is prime and `2` is a primitive root modulo it, so the
`n % 4 = 2` branch (Bang's prime for `n / 2`) is the one used. -/
example : (11 : ℕ).Prime ∧ orderOf (2 : ZMod 11) = 10 :=
  ⟨by norm_num, (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩⟩

example : (19 : ℕ).Prime ∧ orderOf (2 : ZMod 19) = 18 :=
  ⟨by norm_num, (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩⟩

/-- `n = 12` is in the excluded case, and there the bound fails: `P(4095) = 13`. -/
example : 12 % 8 = 4 ∧ (13 : ℕ).Prime ∧ orderOf (2 : ZMod 13) = 12 :=
  ⟨by norm_num, by norm_num, (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩⟩

example : Nat.maxPrimeFac (2 ^ 12 - 1) = 13 := by
  norm_num [Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]

/-- `n = 28` is in the Aurifeuillian case, yet `127 ∣ 2^28 - 1` gives `56 < P(2^28 - 1)`. -/
example : 28 % 8 = 4 ∧ (29 : ℕ).Prime ∧ orderOf (2 : ZMod 29) = 28 :=
  ⟨by norm_num, by norm_num, (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩⟩

example : 2 * 28 < Nat.maxPrimeFac (2 ^ 28 - 1) :=
  lt_of_lt_of_le (by norm_num) (Nat.le_maxPrimeFac (by norm_num) (by norm_num : (127 : ℕ).Prime)
    (by norm_num))

/--
info: 'ErdosSwarm.Erdos977.two_mul_lt_of_mod_eight_ne_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977.two_mul_lt_of_mod_eight_ne_four

/--
info: 'ErdosSwarm.Erdos977.schinzel_or_aurifeuillian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977.schinzel_or_aurifeuillian

/--
info: 'ErdosSwarm.Erdos977.schinzel_of_aurifeuillian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977.schinzel_of_aurifeuillian

end Erdos977
