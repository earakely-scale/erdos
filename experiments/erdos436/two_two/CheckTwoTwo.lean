import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.two_two` (`Λ(2, 2) = 9`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/two_two/CheckTwoTwo.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos436.erdos_436.variants.two_two :=
  ErdosSwarm.Results.erdos_436_variants_two_two

-- The same statement, written out token for token as in FC 436.lean (with its local notation).
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : Λ 2 2 = 9 := ErdosSwarm.Results.erdos_436_variants_two_two

-- The definitions, unfolded.
example (k p a : ℕ) : IsPowerResidue k p a ↔ (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a :=
  Iff.rfl
example (k m p : ℕ) :
    r k m p = ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞) := rfl
example (k m : ℕ) : runLimsup k m = limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime}) := rfl

end Literal

open Erdos436 ErdosSwarm.Erdos436

-- Upper bound: for every prime `p ≥ 11`, one of `(1, 2)`, `(4, 5)`, `(9, 10)` is a residue pair.
example {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) : r 2 2 p ≤ 9 := r_le_nine hp h11

-- Lower bound: for a prime `p ≡ 43 (mod 840)`, the first residue pair starts at `9`.
example {p : ℕ} (hp : p.Prime) (hmod : (p : ZMod 840) = 43) : r 2 2 p = 9 := r_eq_nine hp hmod

-- Instances: `43` and `883 = 43 + 840` are such primes.
example : r 2 2 43 = 9 := r_eq_nine (by norm_num) (by decide)
example : r 2 2 883 = 9 := r_eq_nine (by norm_num) (by decide)

-- Below the bound the value varies: FC's own test `r 2 2 13 = 3`.
example : r 2 2 13 = 3 := r_two_two_thirteen

-- Dirichlet: arbitrarily large primes `p ≡ 43 (mod 840)`, so `r 2 2 p = 9` infinitely often.
example (n : ℕ) : ∃ p > n, p.Prime ∧ r 2 2 p = 9 := by
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod isUnit_43 n
  exact ⟨p, hpn, hp, r_eq_nine hp hmod⟩

#print axioms ErdosSwarm.Results.erdos_436_variants_two_two
