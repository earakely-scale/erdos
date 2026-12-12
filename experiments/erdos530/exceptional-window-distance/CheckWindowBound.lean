import ErdosSwarm

/-!
# The probability of an exceptional interval with exactly floor(qM) survivors

The 93/100 container bound applies at every prescribed start. The event below uses
the original sites in the translated interval and the integer survivor count in the paper.
-/

namespace ErdosSwarm.Erdos530Gap93.ExceptionalWindow

open MeasureTheory Finset ErdosSwarm.Erdos530Gap

private theorem floor_slack {e M : ℕ} (he : 19 ≤ e) (hM : 2 ^ e ≤ M) :
    kappa ^ 2 * M < (93 / 100 : ℝ) ^ 2 * (⌊q * (M : ℝ)⌋₊ : ℝ) := by
  have hpow : 2 ^ 19 ≤ M := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hM
  have hm : (2 : ℝ) ^ 19 ≤ M := by exact_mod_cast hpow
  have hs := congrArg (fun d : ℝ => d * M) slack_eq
  nlinarith only [hm, hs, Nat.lt_floor_add_one (q * (M : ℝ))]

/-- One-window probability used for the lower exponent of the first exceptional start. -/
theorem exact_floor_bad_window_prob_lt (j : ℕ) {M : ℕ} (hM : 2 ^ 332 ≤ M) :
    (infiniteDeletionLaw delta).real {ω |
      (survivorSet ω ∩ progressionPrefix j 1 M).ncard = ⌊q * (M : ℝ)⌋₊ ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix j 1 M, IsSidon S ∧
        (93 / 100 : ℝ) * Real.sqrt (⌊q * (M : ℝ)⌋₊ : ℝ) ≤ S.ncard} <
      Real.exp (-Real.sqrt M / 10 ^ 10) / ((M : ℝ) + 1) := by
  let f (i : ℕ) := j + 1 * i
  have hf : Function.Injective f := affine_inj j (d := 1) (by decide)
  let E : Set (ℕ → Bool) := {ω | containsSidon (prefixSurvivors M ω) (target M)}
  calc
    _ ≤ (infiniteDeletionLaw delta).real (progMap j 1 ⁻¹' E) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω ⟨hc, S, hSB, hSid, hlarge⟩
      let B := prefixSurvivors M (progMap j 1 ω)
      have himage : survivorSet ω ∩ progressionPrefix j 1 M = f '' (B : Set ℕ) :=
        survivorSet_inter_progressionPrefix ω j (by decide) M
      have hcount : (survivorSet ω ∩ progressionPrefix j 1 M).ncard = B.card := by
        rw [himage, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]
      change containsSidon B (target M)
      by_contra hno
      have hd : kappa ^ 2 * M < (93 / 100 : ℝ) ^ 2 * B.card := by
        rw [← hcount, hc]
        exact floor_slack (e := 332) (M := M) (by decide) hM
      have hlt := sidon_bound_affine_image j (d := 1) (by decide) B
        (fun _ hTB hT => card_lt_of_not_containsSidon hd hno hTB hT) S (himage ▸ hSB) hSid
      change (S.ncard : ℝ) < 93 / 100 * Real.sqrt (f '' (B : Set ℕ)).ncard at hlt
      rw [← himage, hc] at hlt
      exact hlt.not_ge hlarge
    _ ≤ (infiniteDeletionLaw delta).real E :=
      ENNReal.toReal_mono (measure_ne_top (infiniteDeletionLaw delta) E)
        ((measurePreserving_infiniteDeletionLaw_comp delta hf).measure_preimage_le E)
    _ < _ := prefix_target_prob_lt hM

/-- info: 'ErdosSwarm.Erdos530Gap93.ExceptionalWindow.exact_floor_bad_window_prob_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_floor_bad_window_prob_lt

end ErdosSwarm.Erdos530Gap93.ExceptionalWindow
