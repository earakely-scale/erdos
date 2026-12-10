import ErdosSwarm

/-!
# Check: Erdős #983, `erdos_983.variants.upper_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos983/CheckUpperBound.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos983.erdos_983.variants.upper_bound :=
  ErdosSwarm.Results.erdos_983_variants_upper_bound

-- The same statement, written out token for token as in FC 983.lean.
section Literal

open Filter Asymptotics

namespace Erdos983

example (n : ℕ) :
    f (Nat.primeCounting n + 1) n ≤ 2 * Nat.primeCounting (Nat.sqrt n) + 1 :=
  ErdosSwarm.Results.erdos_983_variants_upper_bound n

-- The definitions it rests on, unfolded.
example (A S : Finset ℕ) :
    numSmooth A S = (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card :=
  rfl

example (k n : ℕ) : f k n =
    sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
      ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < numSmooth A S} :=
  rfl

end Erdos983

end Literal

section Cases

open Erdos983 ErdosSwarm.Erdos983

-- `n = 0`: `π(0) = 0`, so `f(1, 0) ≤ 1`.
example : f (Nat.primeCounting 0 + 1) 0 ≤ 1 := by
  simpa using upper_bound 0

-- `n = 4`: `π(4) = 2` and `π(2) = 1`, so `f(3, 4) ≤ 3`.
example : f 3 4 ≤ 3 := by
  have h := upper_bound 4
  have h4 : Nat.primeCounting 4 = 2 := by decide
  have h2 : Nat.sqrt 4 = 2 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  have h2' : Nat.primeCounting 2 = 1 := by decide
  rw [h4, h2, h2'] at h
  simpa using h

-- `n = 30`: `π(30) = 10` and `π(5) = 3`, so `f(11, 30) ≤ 7`. This is the case `π(n) > 2s+1`.
example : f 11 30 ≤ 7 := by
  have h := upper_bound 30
  have h30 : Nat.primeCounting 30 = 10 := by decide
  have h5 : Nat.sqrt 30 = 5 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  have h5' : Nat.primeCounting 5 = 3 := by decide
  rw [h30, h5, h5'] at h
  simpa using h

-- The selection lemma at `t = 1` on two classes of sizes `3` and `1`.
example : ∃ T ⊆ ({0, 1} : Finset ℕ), T.card ≤ 1 ∧
    min 4 (min 2 (4 + 1 - 2)) ≤ ∑ q ∈ T, (if q = 0 then Finset.range 3 else {7}).card := by
  have := exists_heavy_subfamily {0, 1} (fun q => if q = 0 then Finset.range 3 else {7}) 1
  simpa using this

end Cases

/-- info: 'ErdosSwarm.Results.erdos_983_variants_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_983_variants_upper_bound
