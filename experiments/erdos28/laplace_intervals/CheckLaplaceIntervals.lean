import ErdosSwarm

/-! # Finite positive Laplace sums and their half-open intervals -/

open ErdosSwarm.Erdos28 Filter Finset Real
open scoped Classical Topology

variable {ι : ℕ → Type*} (S : (j : ℕ) → Finset (ι j)) (w x : (j : ℕ) → ι j → ℝ)
  (hw : ∀ j a, a ∈ S j → 0 ≤ w j a) (hx : ∀ j a, a ∈ S j → 0 ≤ x j a)

section Rates

variable {C : ℝ} (hC : 0 ≤ C)
  (hLap : ∀ k : ℕ, 0 < k → Tendsto
    (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))

include hw hx hC hLap

example {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun j => ∑ a ∈ (S j).filter (fun a => x j a ∈ Set.Ico u v), w j a) atTop
      (𝓝 ((2 * C / √π) * (√v - √u))) :=
  tendsto_Ico_sum_of_laplace_sqrt S w x hw hx hC hLap hu huv

-- The prefix includes every atom at zero.
example {v : ℝ} (hv : 0 < v) :
    Tendsto (fun j => ∑ a ∈ (S j).filter (fun a => x j a < v), w j a) atTop
      (𝓝 ((2 * C / √π) * √v)) := by
  have h := tendsto_Ico_sum_of_laplace_sqrt S w x hw hx hC hLap le_rfl hv
  rw [sqrt_zero, sub_zero] at h
  apply h.congr
  intro j
  apply sum_congr _ (fun _ _ => rfl)
  exact filter_congr fun a ha => and_iff_right (hx j a ha)

example :
    Tendsto (fun j => ∑ a ∈ (S j).filter (fun a => 1 ≤ x j a ∧ x j a < 4), w j a) atTop
      (𝓝 (2 * C / √π)) := by
  have h := tendsto_Ico_sum_of_laplace_sqrt S w x hw hx hC hLap
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 4)
  norm_num at h
  exact h

end Rates

include hw hx in
example (hLap : ∀ k : ℕ, 0 < k → Tendsto
    (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 0))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun j => ∑ a ∈ (S j).filter (fun a => x j a ∈ Set.Ico u v), w j a) atTop
      (𝓝 0) := by
  simpa using tendsto_Ico_sum_of_laplace_sqrt S w x hw hx (C := 0) le_rfl
    (fun k hk => by simpa using hLap k hk) hu huv

#print axioms tendsto_Ico_sum_of_laplace_sqrt
