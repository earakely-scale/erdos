import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.even_three` (`Λ(k, 3) = ∞` for even `k`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/even_three/CheckEvenThree.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos436.erdos_436.variants.even_three :=
  ErdosSwarm.Results.erdos_436_variants_even_three

-- The same statement, written out token for token as in FC 436.lean (with its local notation).
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : ∀ k ≥ 2, Even k → Λ k 3 = ⊤ := ErdosSwarm.Results.erdos_436_variants_even_three

-- The definitions, unfolded.
example (k p a : ℕ) : IsPowerResidue k p a ↔ (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a :=
  Iff.rfl
example (k m p : ℕ) :
    r k m p = ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞) := rfl
example (k m : ℕ) : runLimsup k m = limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime}) := rfl

-- Instances: `k = 2, 4, 6`.
example : Λ 2 3 = ⊤ := ErdosSwarm.Results.erdos_436_variants_even_three 2 le_rfl even_two
example : Λ 4 3 = ⊤ := ErdosSwarm.Results.erdos_436_variants_even_three 4 (by norm_num) (by decide)
example : Λ 6 3 = ⊤ := ErdosSwarm.Results.erdos_436_variants_even_three 6 (by norm_num) (by decide)

-- The even-`k` half of FC's `ge_four` (Graham): `Λ k l = ⊤` for even `k` and every `l ≥ 3`.
example : ∀ k ≥ 2, Even k → ∀ l ≥ 4, Λ k l = ⊤ :=
  fun _ _ hk _ hl => ErdosSwarm.Erdos436.runLimsup_eq_top_of_even hk (by omega)
example : Λ 2 4 = ⊤ := ErdosSwarm.Erdos436.runLimsup_eq_top_of_even even_two (by norm_num)

end Literal

open Erdos436 ErdosSwarm.Erdos436

-- `k`th powers are squares for even `k`, and longer runs start later.
example {k m p : ℕ} (hk : Even k) : r 2 m p ≤ r k m p := r_two_le_of_even hk
example {k p : ℕ} : r k 3 p ≤ r k 5 p := r_mono_length (by norm_num)

-- The non-residue step: `p ≡ 3 (mod 4m)` and `m ≡ 2 (mod 3)` make `m` a non-square mod `p`.
example : ¬ IsPowerResidue 2 43 5 := not_isPowerResidue_two_of_mod (by norm_num) (by norm_num)
example : ¬ IsPowerResidue 2 43 2 := not_isPowerResidue_two_of_mod (by norm_num) (by norm_num)

-- `modulus 5 = 4 · (2 · 5) = 40`, and `43 ≡ 3 (mod 40)`, so no run of three quadratic
-- residues mod `43` starts in `[1, 5]` (in fact the first one is `9, 10, 11`).
example : modulus 5 = 40 := by decide
example : ((5 + 1 : ℕ) : ℕ∞) ≤ r 2 3 43 := le_r_two_three (by decide)

-- Dirichlet: for every `N`, arbitrarily large primes `p` with `N + 1 ≤ r 2 3 p`.
example (N a : ℕ) : ∃ p > a, p.Prime ∧ ((N + 1 : ℕ) : ℕ∞) ≤ r 2 3 p :=
  exists_prime_le_r_two_three N a

#print axioms ErdosSwarm.Results.erdos_436_variants_even_three
#print axioms ErdosSwarm.Erdos436.runLimsup_eq_top_of_even
