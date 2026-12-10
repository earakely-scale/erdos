import ErdosSwarm

/-! Check the #821 result: Pillai's `limsup g(n) = ⊤` (verbatim and via `type_of%`), the
finiteness of the fibres of `φ`, the prime window, the totient witness at `Y = 2`, and the
axioms. -/

open scoped Nat
open Filter ErdosSwarm.Erdos821

-- The FC statement, verbatim and via `type_of%`.
example : atTop.limsup (fun n : ℕ ↦ (Erdos821.g n : EReal)) = ⊤ := pillai
example : type_of% @_root_.Erdos821.erdos_821.variants.pillai :=
  ErdosSwarm.Results.erdos_821_variants_pillai

-- Every fibre `{m | φ m = n}` with `n ≥ 1` is finite, with `m ≤ n (n + 1)^(n + 2)`.
example : {m | φ m = 4}.Finite := setOf_totient_eq_finite (by norm_num)
example : ∀ m, φ m = 4 → m ≤ 4 * 5 ^ 6 := fun _ h => le_of_totient_eq (by norm_num) h

-- `lcm(1, …, 10) = 2520 ≤ 10 ^ π(10) = 10 ^ 4`.
example : (10 : ℕ).lcmUpto ≤ 10 ^ (10 : ℕ).primeCounting := lcmUpto_le_pow_primeCounting 10

-- The window `(Y, 2Y]` with at least `r` primes, and `n ≥ N` with `r ≤ g n`.
example (r : ℕ) : ∃ Y, 2 ≤ Y ∧ r ≤ ((Finset.Ioc Y (2 * Y)).filter Nat.Prime).card :=
  exists_window r
example (r N : ℕ) : ∃ n, N ≤ n ∧ r ≤ Erdos821.g n := exists_large_fibre r N

-- The witness at `Y = 2`, `p = 3`, `K = 0`: `F = 2! = 2`, `P = 2`, `Q = 1`, so
-- `m_3 = 3 · (2 · (2² / 2)) = 12` and `φ 12 = 4 = 2² · 1`.
example : φ (3 * ((∏ q ∈ (2 !).primeFactors, q) * (2 ! ^ (0 + 2) / (3 - 1)))) =
    2 ! ^ (0 + 2) * ∏ q ∈ (2 !).primeFactors, (q - 1) :=
  totient_witness 0 le_rfl Nat.prime_three (by norm_num) (by norm_num)
example : 3 * ((∏ q ∈ (2 !).primeFactors, q) * (2 ! ^ (0 + 2) / (3 - 1))) = 12 := by
  decide +kernel
example : φ 12 = 4 := by decide

-- The axioms.
/-- info: 'ErdosSwarm.Erdos821.pillai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pillai

/-- info: 'ErdosSwarm.Results.erdos_821_variants_pillai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_821_variants_pillai

/-- info: 'ErdosSwarm.Erdos821.exists_large_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_large_fibre
