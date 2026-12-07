import ErdosSwarm

/-!
# Check: Erdős #459, `erdos_459` and `erdos_459.variants.upper_tight`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos459/bounds/CheckBounds.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos459.erdos_459 := ErdosSwarm.Results.erdos_459
example : type_of% @_root_.Erdos459.erdos_459.variants.upper_tight :=
  ErdosSwarm.Results.erdos_459_variants_upper_tight

-- The same statements, written out token for token as in FC 459.lean:51 and :59.
section Literal

open Erdos459

example {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := ErdosSwarm.Results.erdos_459 hu
example {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := ErdosSwarm.Results.erdos_459_variants_upper_tight hp

end Literal

-- `f` unfolded: the least `v > u` whose prime factors all divide `u`.
example (u : ℕ) :
    Erdos459.f u = sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors} := rfl

-- The module's helpers.
example {u : ℕ} (hu : 2 ≤ u) : u < Erdos459.f u ∧
    (Erdos459.f u).primeFactors ⊆ u.primeFactors := ErdosSwarm.Erdos459.f_mem hu
example {u : ℕ} (hu : 1 ≤ u) : ¬ (u + 1).primeFactors ⊆ u.primeFactors :=
  ErdosSwarm.Erdos459.succ_not_mem hu
example {p v : ℕ} (hp : p.Prime) (hv : p < v) (hsub : v.primeFactors ⊆ p.primeFactors) :
    p ^ 2 ≤ v := ErdosSwarm.Erdos459.sq_le_of_primeFactors_subset hp hv hsub

-- Primes: the upper bound `u²` is attained.
example : Erdos459.f 2 = 4 := ErdosSwarm.Erdos459.f_prime Nat.prime_two
example : Erdos459.f 3 = 9 := ErdosSwarm.Erdos459.f_prime Nat.prime_three
example : Erdos459.f 7 = 49 := ErdosSwarm.Erdos459.f_prime (by norm_num)
example : Erdos459.f 101 = 10201 := ErdosSwarm.Erdos459.f_prime (by norm_num)

-- `u = 2^k - 2`: the lower bound `u + 2` is attained (`2^k` qualifies).
example : Erdos459.f 6 = 8 := by
  refine le_antisymm (Nat.sInf_le ⟨by norm_num, ?_⟩)
    (ErdosSwarm.Erdos459.two_add_le_f (by norm_num))
  decide +kernel
example : Erdos459.f 14 = 16 := by
  refine le_antisymm (Nat.sInf_le ⟨by norm_num, ?_⟩)
    (ErdosSwarm.Erdos459.two_add_le_f (by norm_num))
  decide +kernel

-- A composite case strictly between the bounds: `f 4 = 8` (`6 = 2·3` and `7` fail).
example : Erdos459.f 4 = 8 := by
  obtain ⟨hlt, hsub⟩ := ErdosSwarm.Erdos459.f_mem (u := 4) (by norm_num)
  have hlo := ErdosSwarm.Erdos459.two_add_le_f (u := 4) (by norm_num)
  have hhi : Erdos459.f 4 ≤ 8 := Nat.sInf_le ⟨by norm_num, by decide +kernel⟩
  interval_cases h : Erdos459.f 4
  · exact absurd hsub (by decide +kernel)
  · exact absurd hsub (by decide +kernel)
  · rfl

-- `u + 1` never qualifies, e.g. `u = 10`; and the bounds at `u = 10`.
example : ¬ (11 : ℕ).primeFactors ⊆ (10 : ℕ).primeFactors := by decide +kernel
example : 12 ≤ Erdos459.f 10 ∧ Erdos459.f 10 ≤ 100 := ErdosSwarm.Erdos459.bounds (by norm_num)

#print axioms ErdosSwarm.Results.erdos_459
#print axioms ErdosSwarm.Results.erdos_459_variants_upper_tight
#print axioms ErdosSwarm.Erdos459.f_prime
