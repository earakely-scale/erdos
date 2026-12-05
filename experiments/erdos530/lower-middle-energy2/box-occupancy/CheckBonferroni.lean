import ErdosSwarm

/-! # Exact checks of the finite Bonferroni bounds in §2 of POISSON.md -/

namespace CheckBonferroni

open Finset ErdosSwarm.Erdos530Monochromatic ErdosSwarm.Erdos530ProjectionMoments
  ErdosSwarm.Erdos530Bonferroni

section FiniteMaps

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

example (A : Finset α) (f : α → β) :
    ((A.image f).card : ℤ) - bonferroniSum 0 (fun j => ((monoSubsets A f j).card : ℤ)) =
      (A.image f).card := by simp [bonferroniSum]

example (f : α → β) (h : ℕ) :
    bonferroniSum h (fun j => ((monoSubsets ∅ f j).card : ℤ)) = 0 := by
  simpa using bonferroniSum_eq_card_image_of_card_le (∅ : Finset α) f (Nat.zero_le h)

example (A : Finset α) (f : α → β) (h : ℕ) (hh : A.card ≤ h) :
    bonferroniSum h (fun j => ((monoSubsets A f j).card : ℤ)) = (A.image f).card :=
  bonferroniSum_eq_card_image_of_card_le A f hh

-- One occupied fibre of size four. Its remainders at orders two and three
-- have opposite signs and neither vanishes.
example :
    let A := range 4
    let f := fun _ : ℕ => ()
    let C := fun j => ((monoSubsets A f j).card : ℤ)
    ((A.image f).card : ℤ) - bonferroniSum 2 C = 3 ∧
      ((A.image f).card : ℤ) - bonferroniSum 3 C = -1 := by
  dsimp only
  rw [card_image_sub_bonferroniSum, card_image_sub_bonferroniSum]
  decide

end FiniteMaps

private abbrev K := ZMod 3
private abbrev Plane := K × K

/-- The points whose least nonnegative representatives satisfy `u + v ≤ 2`. -/
private def sample : Finset Plane := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}

example : sample = univ.filter (fun v : Plane => v.1.val + v.2.val ≤ 2) := by decide

-- Choosing the two columns enumerates every endomorphism exactly once.
private def mapsByColumns : (Plane × Plane) ≃ (Plane →ₗ[K] Plane) :=
  let e := (LinearMap.ringLmapEquivSelf K K Plane).symm.toEquiv
  (e.prodCongr e).trans (LinearMap.coprodEquiv K).toEquiv

private instance : Fintype (Plane →ₗ[K] Plane) := Fintype.ofEquiv _ mapsByColumns

example (h : ℕ) : bonferroniSum h (meanCollisions K Plane (∅ : Finset Plane)) = 0 := by
  rw [bonferroniSum_eq_meanImageSize_of_card_le K Plane (∅ : Finset Plane) (Nat.zero_le h)]
  simp [meanImageSize]

private theorem sample_meanImageSize : meanImageSize K Plane sample = 385 / 81 := by
  have himage : ∑ ab : Plane × Plane, (sample.image (mapsByColumns ab)).card = 385 := by
    change ∑ ab : Plane × Plane, (sample.image (fun v => v.1 • ab.1 + v.2 • ab.2)).card = 385
    decide +kernel
  unfold meanImageSize
  rw [← mapsByColumns.sum_comp, ← Nat.cast_sum, himage, ← Fintype.card_congr mapsByColumns]
  norm_num [Fintype.card_prod, ZMod.card]

private def totalTruncation (h : ℕ) : ℤ :=
  ∑ ab : Plane × Plane, bonferroniSum h fun j =>
    ((monoSubsets sample (fun v => v.1 • ab.1 + v.2 • ab.2) j).card : ℤ)

private theorem sample_truncation (h : ℕ) :
    bonferroniSum h (meanCollisions K Plane sample) = (totalTruncation h : ℝ) / 81 := by
  rw [bonferroniSum_meanCollisions, ← mapsByColumns.sum_comp, ← Int.cast_sum,
    ← Fintype.card_congr mapsByColumns]
  change (totalTruncation h : ℝ) / (Fintype.card (Plane × Plane) : ℝ) = _
  norm_num [Fintype.card_prod, ZMod.card]

-- The even and odd truncations can be taken at different depths.
example :
    bonferroniSum 4 (meanCollisions K Plane sample) = 380 / 81 ∧
    meanImageSize K Plane sample = 385 / 81 ∧
    bonferroniSum 3 (meanCollisions K Plane sample) = 395 / 81 ∧
    (380 / 81 : ℝ) ≤ 385 / 81 ∧ (385 / 81 : ℝ) ≤ 395 / 81 := by
  have hfour : bonferroniSum 4 (meanCollisions K Plane sample) = 380 / 81 := by
    rw [sample_truncation, show totalTruncation 4 = 380 by decide +kernel]
    norm_num
  have hthree : bonferroniSum 3 (meanCollisions K Plane sample) = 395 / 81 := by
    rw [sample_truncation, show totalTruncation 3 = 395 by decide +kernel]
    norm_num
  refine ⟨hfour, sample_meanImageSize, hthree, ?_, ?_⟩
  · rw [← hfour, ← sample_meanImageSize]
    exact bonferroniSum_even_le_meanImageSize K Plane sample 2
  · rw [← sample_meanImageSize, ← hthree]
    exact meanImageSize_le_bonferroniSum_odd K Plane sample 1

-- At six terms every per-map inclusion–exclusion sum is exact.
example : bonferroniSum 6 (meanCollisions K Plane sample) = 385 / 81 :=
  (bonferroniSum_eq_meanImageSize_of_card_le K Plane sample (by decide)).trans sample_meanImageSize

end CheckBonferroni
