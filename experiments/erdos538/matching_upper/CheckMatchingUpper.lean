import ErdosSwarm

/-!
# Check: Erdős #538, the upper half of `erdos_538.matching_order`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos538/matching_upper/CheckMatchingUpper.lean`
-/

open Asymptotics Filter

namespace Erdos538

-- The first conjunct of FC 538.lean:73-80, token for token, under FC's hypotheses
-- (inside `namespace Erdos538`, under FC's `open Asymptotics Filter`). The upper half does not
-- need `2 ≤ r`, so that binder is `_hr` here (the unused-variable linter rejects `hr`).
example (r N : ℕ) (_hr : 2 ≤ r) (hN : 2 ≤ N) :
    (∀ A : Finset ℕ, Admissible r N A →
      Real.log (Real.log (N + 1)) * (reciprocalMass A : ℝ) ≤
        2 * r * (1 + Real.log (N * N))) :=
  ErdosSwarm.Erdos538.matching_order_upper r N (by omega)

-- FC's full statement is equivalent to its construction half.
example : type_of% @_root_.Erdos538.erdos_538.matching_order ↔
    ∀ r N : ℕ, 2 ≤ r → 2 ≤ N → ∃ A : Finset ℕ, Admissible r N A ∧
      Real.log (N + 1) ≤
        4 + (8192 * (Nat.log 2 (Nat.log 2 N) + 1) : ℝ) * (reciprocalMass A : ℝ) :=
  ErdosSwarm.Erdos538.matching_order_iff_construction

-- FC's definitions, unfolded.
example (A : Finset ℕ) (m : ℕ) : representations A m =
    (Finset.range (m + 1) ×ˢ A).filter (fun pa => Nat.Prime pa.1 ∧ m = pa.1 * pa.2) := rfl
example (r N : ℕ) (A : Finset ℕ) : Admissible r N A ↔
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ m : ℕ, (representations A m).card ≤ r := Iff.rfl

end Erdos538

open Erdos538 ErdosSwarm.Erdos538

-- `A = {1}` is admissible for every `r ≥ 1`, `N ≥ 1` (the only representation of `m` is
-- `m = m · 1`), so the bound applies to it.
theorem admissible_one {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) : Admissible r N {1} := by
  refine ⟨fun a ha => by simp at ha; omega, fun m => ?_⟩
  refine le_trans (Finset.card_le_one.2 fun x hx y hy => ?_) hr
  simp only [representations, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton] at hx hy
  have h1 : x.1 = y.1 := by
    have := hx.2.2; have := hy.2.2; rw [hx.1.2] at *; rw [hy.1.2] at *; omega
  exact Prod.ext h1 (hx.1.2.trans hy.1.2.symm)

example : Real.log (Real.log (2 + 1)) * (reciprocalMass {1} : ℝ) ≤
    2 * 2 * (1 + Real.log (2 * 2)) := by
  have := matching_order_upper 2 2 (by norm_num) {1} (admissible_one (by norm_num) (by norm_num))
  push_cast at this
  exact this

example : (reciprocalMass {1} : ℝ) = 1 := by simp [reciprocalMass]

-- the Mertens-type bound at `N = 10` (primes 2, 3, 5, 7)
example : (11 : ℕ).primesBelow = {2, 3, 5, 7} := by decide
example : Real.log (Real.log ((10 : ℕ) + 1)) ≤
    2 * ∑ p ∈ (10 + 1 : ℕ).primesBelow, (p : ℝ)⁻¹ :=
  log_log_le_two_mul_primeSum (N := 10) (by norm_num)

-- the Euler-product step and the elementary inequality
example : ∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ)⁻¹ ≤
    ∏ p ∈ (10 + 1 : ℕ).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := sum_inv_le_prod_primesBelow 10
example : (1 - (1 / 2 : ℝ))⁻¹ ≤ Real.exp (2 * (1 / 2)) :=
  inv_one_sub_le_exp (by norm_num) (by norm_num)

/--
info: 'ErdosSwarm.Erdos538.matching_order_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos538.matching_order_upper

/--
info: 'ErdosSwarm.Erdos538.matching_order_iff_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos538.matching_order_iff_construction
