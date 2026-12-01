import ErdosSwarm.Erdos30Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A three-entry certificate for the Sidon set upper bound

The transfer theorem of Hou and Zhao (arXiv:2607.01169, Theorem 2.1) gives a
coefficient below 0.96752 using a symmetric probability vector with three entries.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter

private noncomputable def threeEntryKernel (i : ℕ) : ℝ :=
  if i = 1 then 29 / 45 else 8 / 45

private noncomputable def threeEntryWeight : ℕ → ℝ
  | 0 => 3 / 10
  | 1 => 121 / 100
  | 2 => 47 / 50
  | 3 => 51 / 50
  | _ => 1

private noncomputable def threeEntryCertificate : HZCertificate where
  m := 3
  m_pos := by decide
  L := 2
  p := threeEntryKernel
  w := threeEntryWeight
  nonneg i hi := by
    interval_cases i <;> norm_num [threeEntryKernel]
  mass := by
    norm_num [sum_range_succ, threeEntryKernel]
  symmetry i hi := by
    interval_cases i <;> norm_num [threeEntryKernel]
  cover q hq := by
    change q ≤ 6 at hq
    interval_cases q <;>
      norm_num [sum_range_succ, threeEntryKernel, threeEntryWeight, boundaryWeight]

/-- The three-entry Hou–Zhao certificate gives an eventual upper bound with coefficient
0.96752 and a constant remainder. -/
theorem h_le_sqrt_add_threeEntry :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (_root_.Erdos30.h N : ℝ) ≤ Real.sqrt N + 0.96752 * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  have ha : threeEntryCertificate.a = 323 / 225 := by
    norm_num [HZCertificate.a, threeEntryCertificate, sum_range_succ, threeEntryKernel]
  have hb : threeEntryCertificate.b = 9781 / 15000 := by
    norm_num [HZCertificate.b, threeEntryCertificate, sum_range_succ, threeEntryWeight]
  have hcoef : Real.sqrt (threeEntryCertificate.a * threeEntryCertificate.b) ≤ 0.96752 := by
    rw [ha, hb, Real.sqrt_le_iff]
    norm_num
  obtain ⟨C, hC⟩ := h_le_sqrt_add_certificate threeEntryCertificate (by rw [hb]; norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  exact hN.trans (by gcongr)

/-- A larger coefficient absorbs the constant remainder in the three-entry bound. -/
theorem eventually_h_le_sqrt_add_of_threeEntry {c : ℝ} (hc : 0.96752 < c) :
    ∀ᶠ N : ℕ in atTop,
      (_root_.Erdos30.h N : ℝ) ≤ Real.sqrt N + c * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  obtain ⟨C, hC⟩ := h_le_sqrt_add_threeEntry
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (4⁻¹ : ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hpow.eventually_ge_atTop (C / (c - 0.96752))] with N hN hlarge
  have hrem := (div_le_iff₀ (sub_pos.mpr hc)).mp hlarge
  change C ≤ (N : ℝ) ^ (4⁻¹ : ℝ) * (c - 0.96752) at hrem
  linarith only [hN, hrem]

end ErdosSwarm.Erdos30
