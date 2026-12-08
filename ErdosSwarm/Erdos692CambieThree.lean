import FormalConjectures.ErdosProblems.«692»
import ErdosSwarm.Erdos929

/-!
# Erdős #692: `δ₁(3, 7) < δ₁(3, 6)` and `δ₁(3, 7) < δ₁(3, 8)` (Cambie)

`δ₁(n, m)` is the density of the integers with exactly one divisor in the open interval `(n, m)`.
For `(3, 6)`, `(3, 7)` and `(3, 8)` the candidate divisors are `{4, 5}`, `{4, 5, 6}` and
`{4, 5, 6, 7}`. Each of them divides `M = 20`, `60` and `420` respectively, so the set is periodic
modulo `M` and its density is `count / M` (`ErdosSwarm.Erdos929.hasDensity_of_periodic`). The
counts are `7`, `20` and `152`, found by `decide`. So `δ₁(3, 6) = 7/20`, `δ₁(3, 7) = 1/3` and
`δ₁(3, 8) = 38/105`, and both inequalities follow. A density is unique when it exists, so the
values do not depend on the choice of `δ`.
-/

open Filter Topology

namespace ErdosSwarm.Erdos692

open _root_.Erdos692

/-- A decidable form of membership in `exactlyOneDivisorIn n m`. -/
def OneDivisorIn (n m x : ℕ) : Prop := ((Finset.Ioo n m).filter (· ∣ x)).card = 1

instance (n m : ℕ) : DecidablePred (OneDivisorIn n m) := fun _ =>
  inferInstanceAs (Decidable (_ = 1))

theorem exactlyOneDivisorIn_eq (n m : ℕ) :
    exactlyOneDivisorIn n m = {x | OneDivisorIn n m x} := by
  ext x
  simp only [exactlyOneDivisorIn, OneDivisorIn, Set.mem_ofPred_eq]
  rw [← Set.ncard_coe_finset]
  congr! 2
  ext d
  simp

/-- If every integer in `(n, m)` divides `M`, then `OneDivisorIn n m` has period `M`. -/
theorem periodic_oneDivisorIn {n m M : ℕ} (h : ∀ d ∈ Finset.Ioo n m, d ∣ M) :
    Function.Periodic (OneDivisorIn n m) M := by
  intro x
  simp only [OneDivisorIn]
  rw [Finset.filter_congr (fun d hd => (Nat.dvd_add_left (h d hd)))]

/-- The value of `δ₁(n, m)` from a period `M` and the count of residues below it. -/
theorem delta_eq {n m M c : ℕ} (hM : 0 < M) (h : ∀ d ∈ Finset.Ioo n m, d ∣ M)
    (hc : Nat.count (OneDivisorIn n m) M = c) {δ : ℝ} (hδ : IsDelta₁ n m δ) :
    δ = c / M := by
  have hd := ErdosSwarm.Erdos929.hasDensity_of_periodic hM (periodic_oneDivisorIn h)
  rw [hc] at hd
  unfold IsDelta₁ at hδ
  rw [exactlyOneDivisorIn_eq] at hδ
  exact tendsto_nhds_unique hδ hd

theorem count_three_six : Nat.count (OneDivisorIn 3 6) 20 = 7 := by decide

theorem count_three_seven : Nat.count (OneDivisorIn 3 7) 60 = 20 := by decide

theorem count_three_eight : Nat.count (OneDivisorIn 3 8) 420 = 152 := by decide +kernel

theorem delta_three_six {δ : ℝ} (hδ : IsDelta₁ 3 6 δ) : δ = 7 / 20 := by
  have := delta_eq (by decide) (by decide) count_three_six hδ
  rw [this]; norm_num

theorem delta_three_seven {δ : ℝ} (hδ : IsDelta₁ 3 7 δ) : δ = 1 / 3 := by
  have := delta_eq (by decide) (by decide) count_three_seven hδ
  rw [this]; norm_num

theorem delta_three_eight {δ : ℝ} (hδ : IsDelta₁ 3 8 δ) : δ = 38 / 105 := by
  have := delta_eq (by decide) (by decide) count_three_eight hδ
  rw [this]; norm_num

/-- Cambie: `δ₁(3, 7) < δ₁(3, 6)` and `δ₁(3, 7) < δ₁(3, 8)`, so `m ↦ δ₁(3, m)` is not unimodular. -/
theorem cambie_three :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      δ 3 7 < δ 3 6 ∧ δ 3 7 < δ 3 8 := by
  intro δ hδ
  rw [delta_three_six (hδ 3 6), delta_three_seven (hδ 3 7), delta_three_eight (hδ 3 8)]
  constructor <;> norm_num

end ErdosSwarm.Erdos692
