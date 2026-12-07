import ErdosSwarm

/-!
# Check: Erdős #292, `variants.mul`, `variants.prime_pow` and `variants.two_mul`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos292/egyptian/CheckEgyptian.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos292.erdos_292.variants.mul :=
  ErdosSwarm.Results.erdos_292_variants_mul
example : type_of% @_root_.Erdos292.erdos_292.variants.prime_pow :=
  ErdosSwarm.Results.erdos_292_variants_prime_pow
example : type_of% @_root_.Erdos292.erdos_292.variants.two_mul :=
  ErdosSwarm.Results.erdos_292_variants_two_mul

-- The same statements, written out token for token as in FC 292.lean:73, :78 and :83.
section Literal

open Filter Asymptotics Erdos292

example : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := ErdosSwarm.Results.erdos_292_variants_mul
example : ∀ n ∈ A, ¬ IsPrimePow n := ErdosSwarm.Results.erdos_292_variants_prime_pow
example : ∀ n ∈ A, 1 < n → 2 * n ∈ A := ErdosSwarm.Results.erdos_292_variants_two_mul

end Literal

-- The module's forms.
example {m n : ℕ} (hm : m ∈ Erdos292.A) (hn : n ∈ Erdos292.A) : m * n ∈ Erdos292.A :=
  ErdosSwarm.Erdos292.mul_mem hm hn
example {n : ℕ} (hn : n ∈ Erdos292.A) : ¬ IsPrimePow n := ErdosSwarm.Erdos292.not_isPrimePow hn
example {n : ℕ} (hn : n ∈ Erdos292.A) (h1 : 1 < n) : 2 * n ∈ Erdos292.A :=
  ErdosSwarm.Erdos292.two_mul_mem hn h1

-- Instances: `1 = 1/2 + 1/3 + 1/6` puts 6 in `A`; then `12 = 2·6` and `36 = 6·6` are in `A`.
theorem six_mem : 6 ∈ Erdos292.A :=
  ⟨{2, 3, 6}, by decide, by decide, by norm_num⟩

example : 12 ∈ Erdos292.A := ErdosSwarm.Erdos292.two_mul_mem six_mem (by norm_num)
example : 36 ∈ Erdos292.A := ErdosSwarm.Erdos292.mul_mem six_mem six_mem

-- `1 ∈ A` via `{1}`, and the hypothesis `1 < n` of `two_mul` is needed: `2 = 2·1` is a prime.
example : 1 ∈ Erdos292.A := ⟨{1}, by decide, by decide, by norm_num⟩
example : 2 * 1 ∉ Erdos292.A := fun h =>
  ErdosSwarm.Erdos292.not_isPrimePow h ⟨2, 1, Nat.prime_two.prime, by norm_num, by norm_num⟩

-- Prime powers are excluded: no Egyptian representation of 1 ends at 8, 9 or 1024.
example : 8 ∉ Erdos292.A := fun h =>
  ErdosSwarm.Erdos292.not_isPrimePow h ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩
example : 9 ∉ Erdos292.A := fun h =>
  ErdosSwarm.Erdos292.not_isPrimePow h ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩
example : 1024 ∉ Erdos292.A := fun h =>
  ErdosSwarm.Erdos292.not_isPrimePow h ⟨2, 10, Nat.prime_two.prime, by norm_num, by norm_num⟩

-- The helper: a reciprocal sum `1` containing some `n ≠ 1` avoids 1.
example {S : Finset ℕ} {n : ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (hnS : n ∈ S) (hn : n ≠ 1)
    (hsum : ∑ m ∈ S, (1 : ℚ) / m = 1) : 1 ∉ S :=
  ErdosSwarm.Erdos292.one_notMem hS hnS hn hsum

#print axioms ErdosSwarm.Results.erdos_292_variants_mul
#print axioms ErdosSwarm.Results.erdos_292_variants_prime_pow
#print axioms ErdosSwarm.Results.erdos_292_variants_two_mul
