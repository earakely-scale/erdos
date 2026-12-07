import ErdosSwarm

/-!
# Check: Erdős #770, `erdos_770.variants.odd_h_unbounded`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos770/odd-h-unbounded/CheckOddH.lean`
-/

open Set ENat

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos770.erdos_770.variants.odd_h_unbounded :=
  ErdosSwarm.Results.erdos_770_variants_odd_h_unbounded

-- The same statement, written out token for token as in FC.
example : Unbounded (· ≤ ·) (ENat.toNat '' (_root_.Erdos770.h '' Odd)) :=
  ErdosSwarm.Erdos770.odd_h_unbounded

-- The quantitative form: for every `m` some odd `n` has `h n > m`.
example (m : ℕ) : ∃ n, Odd n ∧ m < (_root_.Erdos770.h n).toNat :=
  ErdosSwarm.Erdos770.exists_odd_lt_toNat_h m

-- The two number-theoretic steps at m = 5, with the prime q = 2879 ≡ -1 (mod 8 · 5! = 960):
-- 1, …, 5 are squares mod 2879, and the odd exponent n = 1439 = q / 2 makes q divide
-- each i ^ n - 1 for 2 ≤ i ≤ 5.
example : ((2879 : ℕ) : ZMod (8 * Nat.factorial 5)) = -1 := by decide
example (i : ℕ) (hi : i ≤ 5) : IsSquare (i : ZMod 2879) :=
  ErdosSwarm.Erdos770.isSquare_of_le (m := 5) (by norm_num) (by decide) i hi
example : ∀ i ∈ (Finset.Icc 2 5 : Finset ℕ), ((i : ZMod 2879)) ^ 1439 = 1 := by decide +kernel

#print axioms ErdosSwarm.Results.erdos_770_variants_odd_h_unbounded
#print axioms ErdosSwarm.Erdos770.odd_h_unbounded
#print axioms ErdosSwarm.Erdos770.exists_odd_lt_toNat_h
