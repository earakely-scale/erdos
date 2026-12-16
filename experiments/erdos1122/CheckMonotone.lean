import ErdosSwarm

/-!
# Check: Erdős #1122, `erdos_1122.variants.monotone`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1122/CheckMonotone.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1122.erdos_1122.variants.monotone :=
  ErdosSwarm.Results.erdos_1122_variants_monotone

-- The same statement, written out token for token as in FC 1122.lean.
section Literal

open Filter

open scoped Topology

namespace Erdos1122

example (f : ℕ → ℝ)
    (hf : ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b)
    (hmono : ∀ n ≥ 1, f n ≤ f (n + 1)) :
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n :=
  ErdosSwarm.Results.erdos_1122_variants_monotone f hf hmono

end Erdos1122

end Literal

section Steps

variable (f : ℕ → ℝ)
  (hf : ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b)
  (hmono : ∀ n ≥ 1, f n ≤ f (n + 1))

-- Growth: `f(2^(K+1) + 1) ≤ K f(2) + f(3)`.
example (K : ℕ) : f (2 ^ (K + 1) + 1) ≤ K * f 2 + f 3 :=
  ErdosSwarm.Erdos1122.pow_two_add_one_le hf hmono K

-- Prime powers: `f(p^k) = k f(p)`.
example (p : ℕ) (hp : p.Prime) (k : ℕ) : f (p ^ k) = k * f p :=
  ErdosSwarm.Erdos1122.prime_pow hf hmono hp k

-- Primes: `f(q) log p ≤ f(p) log q`.
example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : f q * Real.log p ≤ f p * Real.log q :=
  ErdosSwarm.Erdos1122.ratio_le hf hmono hp hq

end Steps

-- The export uses only the standard axioms.
/--
info: 'ErdosSwarm.Results.erdos_1122_variants_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1122_variants_monotone
