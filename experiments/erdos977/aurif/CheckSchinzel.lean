import ErdosSwarm

/-!
Fixture for Erdős #977, `variants.schinzel` (Schinzel 1962): `P(2^n - 1) > 2n` for every `n > 12`,
where `P` is the largest prime factor (`Nat.maxPrimeFac`). The Results export combines step T1
(`Erdos977Aurif.Primes.schinzel_of_size`) with step T2 (`Erdos977Aurif.m_lt_norm_cyclotomic`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos977.erdos_977.variants.schinzel :=
  ErdosSwarm.Results.erdos_977_variants_schinzel

/-- T1 applied to T2 gives the same statement. -/
example : type_of% @_root_.Erdos977.erdos_977.variants.schinzel :=
  ErdosSwarm.Erdos977Aurif.Primes.schinzel_of_size ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic

namespace Erdos977

open Filter

-- the FC statement, token for token (FC 977.lean:65-66, inside `namespace Erdos977`)
example :
    ∀ n : ℕ, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1) :=
  ErdosSwarm.Results.erdos_977_variants_schinzel

end Erdos977

-- instances: n = 13 (prime), and the Aurifeuillian cases n = 28 = 4·7 (29 prime, ord₂ = 28)
-- and n = 52 = 4·13 (53 prime, ord₂ = 52), which need the size bound
example : 2 * 13 < Nat.maxPrimeFac (2 ^ 13 - 1) :=
  ErdosSwarm.Results.erdos_977_variants_schinzel 13 (by norm_num)

example : 2 * 28 < Nat.maxPrimeFac (2 ^ 28 - 1) :=
  ErdosSwarm.Results.erdos_977_variants_schinzel 28 (by norm_num)

example : 2 * 52 < Nat.maxPrimeFac (2 ^ 52 - 1) :=
  ErdosSwarm.Results.erdos_977_variants_schinzel 52 (by norm_num)

example : 2 * 1000 < Nat.maxPrimeFac (2 ^ 1000 - 1) :=
  ErdosSwarm.Results.erdos_977_variants_schinzel 1000 (by norm_num)

/--
info: 'ErdosSwarm.Results.erdos_977_variants_schinzel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_977_variants_schinzel
