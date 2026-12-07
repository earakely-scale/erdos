import ErdosSwarm

/-! FC `erdos_252.variants.schinzel` (Erdős #252): under Schinzel's hypothesis H,
`∑ σ_k(n)/n!` is irrational for every natural `k`. The result is conditional on H. -/

open scoped Nat ArithmeticFunction.sigma
open Erdos252

/-- The export, by `type_of%`. -/
example : type_of% @_root_.Erdos252.erdos_252.variants.schinzel :=
  ErdosSwarm.Results.erdos_252_variants_schinzel

/-- FC 252.lean `erdos_252.variants.schinzel`, token for token. -/
example (hs : ∀ (fs : Finset (Polynomial ℤ)),
    (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite ↑{n | ∀ f ∈ fs, Prime (Polynomial.eval (↑n) f).natAbs}) :
    ∀ k, Irrational (erdos_252_sum k) :=
  ErdosSwarm.Results.erdos_252_variants_schinzel hs

section
variable (hs : ∀ (fs : Finset (Polynomial ℤ)),
    (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite ↑{n | ∀ f ∈ fs, Prime (Polynomial.eval (↑n) f).natAbs})
include hs

/-- k = 0 (unconditional, but reached through the export). -/
example : type_of% @_root_.Erdos252.erdos_252.variants.k_eq_zero :=
  ErdosSwarm.Results.erdos_252_variants_schinzel hs 0

/-- k = 3: the cubic case, through prime pairs. -/
example : type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three :=
  ErdosSwarm.Results.erdos_252_variants_schinzel hs 3

/-- k = 4: through prime 4-tuples. -/
example : type_of% @_root_.Erdos252.erdos_252.variants.k_eq_four :=
  ErdosSwarm.Results.erdos_252_variants_schinzel hs 4

/-- k = 5: the first exponent where the unconditional question is open. -/
example : Irrational (erdos_252_sum 5) :=
  ErdosSwarm.Results.erdos_252_variants_schinzel hs 5

end

#print axioms ErdosSwarm.Results.erdos_252_variants_schinzel
