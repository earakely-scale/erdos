import ErdosSwarm

/-!
Fixture for Erdős #270, `erdos_270.variants.linear` (`∑_{m ≥ 1} m!/(2m)!` is irrational).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos270.erdos_270.variants.linear :=
  ErdosSwarm.Results.erdos_270_variants_linear

/-- The same statement, written out literally. -/
example : Irrational (Erdos270.series id) :=
  ErdosSwarm.Results.erdos_270_variants_linear

/-- FC's series unfolded at `f = id`: `∑_{n ≥ 0} 1/((n+2)(n+3)⋯(2n+2))`. -/
example : Irrational (∑' n : ℕ, (∏ i ∈ Icc (n + 2) (n + 1 + (n + 1)), (i : ℝ))⁻¹) :=
  ErdosSwarm.Erdos270.linear

/-- The denominators: `P 0 = 2`, `P 1 = 3·4`, `P 2 = 4·5·6`, `P 3 = 5·6·7·8`. -/
example : ErdosSwarm.Erdos270.P 0 = 2 ∧ ErdosSwarm.Erdos270.P 1 = 12 ∧
    ErdosSwarm.Erdos270.P 2 = 120 ∧ ErdosSwarm.Erdos270.P 3 = 1680 := by
  decide

/-- The recursion `P (n+1) = 2(2n+3) P n` and divisibility of later denominators. -/
example (n : ℕ) : ErdosSwarm.Erdos270.P (n + 1) = 2 * (2 * n + 3) * ErdosSwarm.Erdos270.P n :=
  ErdosSwarm.Erdos270.P_succ n

example : ErdosSwarm.Erdos270.P 3 ∣ ErdosSwarm.Erdos270.P 7 :=
  ErdosSwarm.Erdos270.P_dvd (by norm_num)

/-- `P N` times the tail after `N` is at most `1/(2N+3)`; at `N = 10` it is at most `1/23`. -/
example : (ErdosSwarm.Erdos270.P 10 : ℝ) * ∑' i, ErdosSwarm.Erdos270.t (i + 11) ≤ 1 / 23 := by
  have := ErdosSwarm.Erdos270.P_mul_tail_le 10
  norm_num at this ⊢
  linarith

/-- The first two terms: `1/2 + 1/12 < series id`. -/
example : (7 : ℝ) / 12 < Erdos270.series id := by
  rw [ErdosSwarm.Erdos270.series_id_eq]
  have hs := ErdosSwarm.Erdos270.summable_t
  have h2 : ∑ n ∈ range 3, ErdosSwarm.Erdos270.t n ≤ ∑' n, ErdosSwarm.Erdos270.t n :=
    hs.sum_le_tsum _ fun n _ => (ErdosSwarm.Erdos270.t_pos n).le
  have h3 : ∑ n ∈ range 3, ErdosSwarm.Erdos270.t n = 1 / 2 + 1 / 12 + 1 / 120 := by
    simp only [sum_range_succ, sum_range_zero, ErdosSwarm.Erdos270.t]
    have : ErdosSwarm.Erdos270.P 0 = 2 ∧ ErdosSwarm.Erdos270.P 1 = 12 ∧
        ErdosSwarm.Erdos270.P 2 = 120 := by decide
    rw [this.1, this.2.1, this.2.2]
    norm_num
  linarith

#print axioms ErdosSwarm.Results.erdos_270_variants_linear
#print axioms ErdosSwarm.Erdos270.linear
