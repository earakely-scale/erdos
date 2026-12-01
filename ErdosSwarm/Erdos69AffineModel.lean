import ErdosSwarm.Erdos69ResidueModel
import ErdosSwarm.Erdos69RationalPhase
import ErdosSwarm.Erdos69Model

/-!
# The residue model for weighted prime-factor counts

Each prime contributes a cyclic residue function. Outside the range of
possible shifts, the lowest shift has a residue of its own and there is an
unoccupied residue.
-/

namespace ErdosSwarm.Erdos69

open Finset
open scoped ArithmeticFunction.omega

/-- A residue's phase contribution from one prime. -/
noncomputable def affineLocalPhase {ι : Type*} (s : Finset ι) (v : ι → ℕ) (w : ι → ℝ)
    (x Q p t : ℕ) : ℂ :=
  binaryPhase (∑ i ∈ s, if p ∣ x + v i + Q * t then w i else 0)

private theorem affineResidue_bijective {p Q b : ℕ} (hp : 0 < p) (hcop : p.Coprime Q) :
    Function.Bijective (fun r : Fin p ↦ residueFin (b + Q * r.val) p hp) := by
  apply Finite.injective_iff_bijective.mp
  intro a b' h
  have hmod : b + Q * a.val ≡ b + Q * b'.val [MOD p] := congrArg Fin.val h
  have heq := (Nat.ModEq.add_left_cancel' b hmod).cancel_left_of_coprime hcop
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b'.isLt] using heq

theorem affineLocalPhase_mod {ι : Type*} (s : Finset ι) (v : ι → ℕ) (w : ι → ℝ)
    (x Q p t : ℕ) : affineLocalPhase s v w x Q p (t % p) = affineLocalPhase s v w x Q p t := by
  have h (i : ι) : x + v i + Q * (t % p) ≡ x + v i + Q * t [MOD p] :=
    (Nat.ModEq.refl _).add ((Nat.mod_modEq t p).mul_left Q)
  simp only [affineLocalPhase]
  congr 1
  apply sum_congr rfl
  intro i _
  have heq : p ∣ x + v i + Q * (t % p) ↔ p ∣ x + v i + Q * t := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hi ↦ (h i).symm.trans hi, fun hi ↦ (h i).trans hi⟩
  rw [if_congr heq rfl rfl]

/-- The sum of local deviations is bounded by the total absolute phase weight. -/
theorem sum_norm_affineLocalPhase_sub_one_le {ι : Type*} (s : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (x : ℕ) {Q p : ℕ} (hp : 0 < p) (hcop : p.Coprime Q) :
    (∑ r : Fin p, ‖affineLocalPhase s v w x Q p r.val - 1‖) ≤
      2 * Real.pi * ∑ i ∈ s, |w i| := by
  classical
  calc
    _ ≤ ∑ r : Fin p, 2 * Real.pi * ∑ i ∈ s, if p ∣ x + v i + Q * r.val then |w i| else 0 := by
      apply sum_le_sum
      intro r _
      have h := norm_binaryPhase_sub_le
        (∑ i ∈ s, if p ∣ x + v i + Q * r.val then w i else 0) 0
      rw [binaryPhase_zero, sub_zero] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [apply_ite abs, abs_zero] using
        (abs_sum_le_sum_abs (fun i ↦ if p ∣ x + v i + Q * r.val then w i else 0) s)
    _ = _ := by
      simp_rw [← mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin p))) (t := s)]
      congr 1
      apply sum_congr rfl
      intro i _
      have hbij := affineResidue_bijective (b := x + v i) hp hcop
      let zero : Fin p := ⟨0, hp⟩
      let f (r : Fin p) : ℝ := if r = zero then |w i| else 0
      calc
        (∑ r : Fin p, if p ∣ x + v i + Q * r.val then |w i| else 0) =
            ∑ r : Fin p, f (residueFin (x + v i + Q * r.val) p hp) := by
          apply sum_congr rfl
          intro r _
          simp [f, zero, residueFin, Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
        _ = ∑ r : Fin p, f r := hbij.sum_comp f
        _ = _ := by simp [f]

private theorem norm_localAverage_le_of_two {p : ℕ} (hp : 0 < p) (z : Fin p → ℂ)
    (hz : ∀ r, ‖z r‖ ≤ 1) {a b : Fin p} (hab : a ≠ b) (hb : z b = 1) :
    ‖localAverage z‖ ≤ 1 - (2 - ‖1 + z a‖) / (p : ℝ) := by
  classical
  let R := ((univ : Finset (Fin p)).erase a).erase b
  have hbmem : b ∈ (univ : Finset (Fin p)).erase a := by simp [hab.symm]
  have hsum : (∑ r, z r) = (∑ r ∈ R, z r) + (1 + z a) := by
    rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ hbmem, hb, add_assoc]
  have hcard : R.card + 2 = p := by
    have h1 := card_erase_add_one (s := (univ : Finset (Fin p))) (mem_univ a)
    have h2 : R.card + 1 = ((univ : Finset (Fin p)).erase a).card := card_erase_add_one hbmem
    simp only [card_univ, Fintype.card_fin] at h1
    omega
  have hR : ‖∑ r ∈ R, z r‖ ≤ (R.card : ℝ) := calc
    _ ≤ ∑ r ∈ R, ‖z r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := sum_le_sum fun r _ ↦ hz r
    _ = _ := by simp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [localAverage, norm_div, Complex.norm_natCast, hsum]
  apply (div_le_iff₀ hpR).mpr
  field_simp
  have hc : (R.card : ℝ) + 2 = p := by exact_mod_cast hcard
  linarith [(norm_add_le (∑ r ∈ R, z r) (1 + z a)).trans (add_le_add_left hR _)]

/-- A uniquely minimal shift produces a distinguished local phase. -/
theorem norm_affineLocalAverage_le {ι : Type*} (s : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (x : ℕ) {Q p : ℕ} (hp : 1 < p) (hcop : p.Coprime Q)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hv : ∀ i ∈ s, v i + 1 < p)
    (hmin : ∀ i ∈ s, i ≠ i₀ → v i₀ < v i)
    (hw : 0 ≤ w i₀) (hw' : w i₀ ≤ 1 / 2) :
    ‖localAverage (fun r : Fin p ↦ affineLocalPhase s v w x Q p r.val)‖ ≤
      1 - 4 * (w i₀) ^ 2 / (p : ℝ) := by
  classical
  have hp0 := Nat.zero_lt_of_lt hp
  obtain ⟨a, ha⟩ := (affineResidue_bijective (b := x + v i₀) hp0 hcop).2 ⟨0, hp0⟩
  obtain ⟨b, hb⟩ := (affineResidue_bijective (b := x) hp0 hcop).2 ⟨1, hp⟩
  have ha0 : p ∣ x + v i₀ + Q * a.val := Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val ha)
  have hblank (i : ι) (hi : i ∈ s) : ¬ p ∣ x + v i + Q * b.val := by
    have he : (x + Q * b.val) % p = 1 := congrArg Fin.val hb
    have he' : (x + v i + Q * b.val) % p = 1 + v i := by
      rw [add_right_comm, Nat.add_mod, he, Nat.mod_eq_of_lt (show v i < p from (Nat.lt_succ_self _).trans (hv i hi)),
        Nat.mod_eq_of_lt (by simpa [add_comm] using hv i hi)]
    simp [Nat.dvd_iff_mod_eq_zero, he']
  have hsingle (i : ι) (hi : i ∈ s) (hne : i ≠ i₀) : ¬ p ∣ x + v i + Q * a.val := by
    intro hd
    have hmod := hd.modEq_zero_nat.trans ha0.modEq_zero_nat.symm
    have hm : x + Q * a.val + v i ≡ x + Q * a.val + v i₀ [MOD p] := by
      simpa only [add_right_comm x (Q * a.val)] using hmod
    have hvmod := Nat.ModEq.add_left_cancel' (x + Q * a.val) hm
    have he : v i = v i₀ := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt ((Nat.lt_succ_self _).trans (hv i hi)),
        Nat.mod_eq_of_lt ((Nat.lt_succ_self _).trans (hv i₀ hi₀))] using hvmod
    exact (hmin i hi hne).ne he.symm
  have hA : affineLocalPhase s v w x Q p a.val = binaryPhase (w i₀) := by
    unfold affineLocalPhase
    congr 1
    rw [sum_eq_single_of_mem i₀ hi₀]
    · simp [ha0]
    · intro i hi hne
      simp [hsingle i hi hne]
  have hB : affineLocalPhase s v w x Q p b.val = 1 := by
    have : (∑ i ∈ s, if p ∣ x + v i + Q * b.val then w i else 0) = 0 :=
      sum_eq_zero fun i hi ↦ if_neg (hblank i hi)
    rw [affineLocalPhase, this, binaryPhase_zero]
  have hab : a ≠ b := fun he ↦ hblank i₀ hi₀ (he ▸ ha0)
  have h := norm_localAverage_le_of_two hp0 (fun r ↦ affineLocalPhase s v w x Q p r.val)
    (fun _ ↦ (norm_binaryPhase _).le) hab hB
  rw [hA] at h
  apply h.trans
  have hdist := four_mul_le_norm_binaryPhase_sub_one hw hw'
  have hsquare := sq_norm_sub_one_le_four_mul_defect (norm_binaryPhase (w i₀))
  rw [norm_sub_rev] at hsquare
  have hle : 4 * (w i₀) ^ 2 ≤ 2 - ‖1 + binaryPhase (w i₀)‖ := by
    have hs : (4 * w i₀) ^ 2 ≤ ‖binaryPhase (w i₀) - 1‖ ^ 2 :=
      sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (by positivity)) hdist
    linarith [show (4 * w i₀) ^ 2 = 16 * (w i₀) ^ 2 by ring]
  linarith [div_le_div_of_nonneg_right hle (Nat.cast_nonneg p)]

end ErdosSwarm.Erdos69
