import ErdosSwarm

/-!
# Root-only fixture for Erdős #1063

Restates the three closed FC variants token for token, checks them against `ErdosSwarm.Results`,
and checks small instances of the general lemmas.
-/

open Filter Real
open scoped Nat Topology

namespace Erdos1063

example {n k : ℕ} (hk : 2 ≤ k) (h : 2 * k ≤ n) :
    ∃ i < k, ¬ (n - i) ∣ n.choose k :=
  ErdosSwarm.Erdos1063.exists_exception hk h

example {k : ℕ} (hk : 3 ≤ k) :
    n k ≤ k ! :=
  ErdosSwarm.Erdos1063.monier_upper_bound hk

example {k : ℕ} (hk : 3 ≤ k) :
    n k ≤ k * (Finset.Icc 1 (k - 1)).lcm id :=
  ErdosSwarm.Erdos1063.cambie_upper_bound hk

example : type_of% @erdos_1063.variants.exists_exception :=
  @ErdosSwarm.Results.erdos_1063_variants_exists_exception

example : type_of% @erdos_1063.variants.monier_upper_bound :=
  @ErdosSwarm.Results.erdos_1063_variants_monier_upper_bound

example : type_of% @erdos_1063.variants.cambie_upper_bound :=
  @ErdosSwarm.Results.erdos_1063_variants_cambie_upper_bound

end Erdos1063

namespace ErdosSwarm.Erdos1063

-- The exception needs only `k ≤ n`, not `2 * k ≤ n`: at `n = k = 2`, `2 ∤ choose 2 2 = 1`.
example : ∃ i < 2, ¬ (2 - i) ∣ (2 : ℕ).choose 2 := exists_exception_of_le le_rfl le_rfl

-- `m = 3 * lcm(1, 2) = 6`: `5 ∣ 20` and `4 ∣ 20`, while `6 ∤ 20`.
example : (6 - 1) ∣ (6 : ℕ).choose 3 ∧ (6 - 2) ∣ (6 : ℕ).choose 3 :=
  ⟨dvd_choose_of_dvd (by norm_num) (by norm_num) (by decide) (by norm_num),
    dvd_choose_of_dvd (by norm_num) (by norm_num) (by decide) (by norm_num)⟩

example : ¬ (6 - 0) ∣ (6 : ℕ).choose 3 := by decide

-- Cambie's bound at `k = 4` is `4 * lcm(1, 2, 3) = 24`, and Monier's is `4! = 24`.
example : _root_.Erdos1063.n 4 ≤ 24 := by
  have h := cambie_upper_bound (k := 4) (by norm_num)
  have hl : (Finset.Icc 1 (4 - 1)).lcm id = 6 := by decide
  rw [hl] at h
  exact h

example : _root_.Erdos1063.n 5 ≤ 120 := monier_upper_bound (k := 5) (by norm_num)

end ErdosSwarm.Erdos1063

#print axioms ErdosSwarm.Erdos1063.exists_exception
#print axioms ErdosSwarm.Erdos1063.cambie_upper_bound
#print axioms ErdosSwarm.Erdos1063.monier_upper_bound
