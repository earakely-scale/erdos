import ErdosSwarm

/-!
# Check: Erdős #684, `erdos_684.lower_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos684/CheckLower.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos684.erdos_684.lower_bound :=
  ErdosSwarm.Results.erdos_684_lower_bound

-- The same statement, written out token for token as in FC 684.lean.
section Literal

namespace Erdos684

open Filter Real

example :
    ∃ᶠ n : ℕ in atTop, 1 < n ∧
      ∀ k : ℕ, (k : ℝ) ≤ log (n : ℝ) / 8 → smallPrimePart n k = 1 :=
  ErdosSwarm.Results.erdos_684_lower_bound

end Erdos684

end Literal

section Steps

open ErdosSwarm.Erdos684 _root_.Erdos684

-- Lucas: `p ^ a ∣ n + 1` and `k < p ^ a` give `p ∤ C(n, k)`.
example {p : ℕ} (hp : p.Prime) (a n k : ℕ) (h : p ^ a ∣ n + 1) (hk : k < p ^ a) :
    ¬ p ∣ n.choose k :=
  not_dvd_choose hp a n k h hk

-- For `n = lcm(1, …, K) · K# - 1`, the small-prime part of `C(n, k)` is `1` for all `k ≤ K`.
example (K k : ℕ) (hk : k ≤ K) : smallPrimePart (N K - 1) k = 1 := smallPrimePart_N_sub_one hk

-- Chebyshev: `log (N K) ≤ 8 K`, so `k ≤ (log n)/8` forces `k ≤ K`.
example (K : ℕ) : Real.log (N K) ≤ 8 * K := log_N_le K

-- `K = 4`: `N 4 = lcm(1, 2, 3, 4) · (2 · 3) = 12 · 6 = 72`, so `n = 71`.
example : N 4 = 72 := by decide

example (k : ℕ) (hk : k ≤ 4) : smallPrimePart 71 k = 1 := smallPrimePart_N_sub_one (K := 4) hk

-- `C(71, 3) = 57155 = 5 · 7 · 23 · 71`: prime to `2` (`8 ∣ 72`) and `3` (`9 ∣ 72`).
example : Nat.choose 71 3 = 57155 := by decide
example : ¬ 2 ∣ Nat.choose 71 3 := not_dvd_choose Nat.prime_two 3 71 3 (by norm_num) (by norm_num)
example : ¬ 3 ∣ Nat.choose 71 3 := not_dvd_choose Nat.prime_three 2 71 3 (by norm_num) (by norm_num)

-- Without the hypothesis it fails: `2 ∣ C(70, 1) = 70`.
example : 2 ∣ Nat.choose 70 1 := by decide

end Steps

/-- info: 'ErdosSwarm.Results.erdos_684_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_684_lower_bound

/-- info: 'ErdosSwarm.Erdos684.not_dvd_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos684.not_dvd_choose

/-- info: 'ErdosSwarm.Erdos684.log_N_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos684.log_N_le
