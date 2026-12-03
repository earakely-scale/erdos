import ErdosSwarm.Erdos530Gap.WindowMissing
import ErdosSwarm.Erdos530Gap.WindowTransport
import ErdosSwarm.Erdos530Gap.WindowIntegrals

/-!
# Smoothing the score with its boundary cross term

Each one-sided kernel is a bounded monotone profile minus a step of the
same height. This accounts for the value zero at the query point. The two
endpoint ramps are monotone after clipping their arguments at zero.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open MeasureTheory Finset WindowQuadrature

noncomputable section

/-- The local kernel with the two boundary ramps subtracted at coefficient `κ / 48`. -/
def correctedKernel (τ κ z y : ℝ) : ℝ :=
  Row.localKernel τ z y - κ / 48 * boundary τ y

private lemma weight_antitone : Antitone Row.weight := by
  intro x y h
  unfold Row.weight Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  gcongr

private lemma envelope_le_term {w : ℝ} (hw : 0 ≤ w) (j : ℕ) :
    Row.envelope w ≤ (j : ℝ) + w / (j + 1) :=
  ciInf_le (show BddBelow (Set.range (fun j : ℕ => (j : ℝ) + w / (j + 1))) from
    ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩) j

private lemma envelope_mono {w v : ℝ} (hw : 0 ≤ w) (h : w ≤ v) :
    Row.envelope w ≤ Row.envelope v :=
  le_ciInf fun j => (envelope_le_term hw j).trans (by gcongr)

private lemma forward_antitone : Antitone Row.forward := fun _ _ h =>
  envelope_mono (weight_nonneg _) (weight_antitone h)

private lemma backward_antitone : Antitone Row.backward := fun _ _ h =>
  envelope_mono (mul_nonneg (by norm_num [Row.beta]) (weight_nonneg _))
    (mul_le_mul_of_nonneg_left (weight_antitone h) (by norm_num [Row.beta]))

private lemma forward_peak : Row.forward 0 ≤ Row.peak := by
  apply (envelope_le_term (weight_nonneg 0) 9).trans
  norm_num [Row.peak, Row.weight, Row.windows]

private lemma backward_peak : Row.backward 0 ≤ Row.peak := by
  apply (envelope_le_term (mul_nonneg (by norm_num [Row.beta]) (weight_nonneg 0)) 9).trans
  norm_num [Row.peak, Row.weight, Row.windows, Row.beta]

/-- Sum the movement costs while keeping essential boundedness for the integrals. -/
private structure Movement (M : ℕ) (S : Finset ℕ) (l e : ℝ) (F : ℝ → ℝ) (V : ℝ) : Prop where
  mem : MemLp F ⊤ unitVolume
  bound : |bias M S l F| ≤ V * e

private lemma Movement.add {M S l e F G U V} (hf : Movement M S l e F U)
    (hg : Movement M S l e G V) : Movement M S l e (fun y => F y + G y) (U + V) := by
  refine ⟨hf.mem.add hg.mem, ?_⟩
  rw [bias_add _ _ _ hf.mem hg.mem, add_mul]
  exact (abs_add_le ..).trans (add_le_add hf.bound hg.bound)

private lemma Movement.sub {M S l e F G U V} (hf : Movement M S l e F U)
    (hg : Movement M S l e G V) : Movement M S l e (fun y => F y - G y) (U + V) := by
  refine ⟨hf.mem.sub hg.mem, ?_⟩
  rw [bias_sub _ _ _ hf.mem hg.mem, add_mul]
  exact (abs_sub ..).trans (add_le_add hf.bound hg.bound)

private lemma Movement.mul {M S l e F V} (hf : Movement M S l e F V) {c : ℝ} (hc : 0 ≤ c) :
    Movement M S l e (fun y => c * F y) (c * V) := by
  refine ⟨hf.mem.const_mul c, ?_⟩
  rw [bias_scale, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hf.bound hc

private lemma Movement.congr {M S l e F G V} (hf : Movement M S l e F V)
    (hS : S ⊆ host M) (h : Set.EqOn F G (Set.Icc 0 1)) : Movement M S l e G V := by
  refine ⟨(memLp_congr_ae ?_).mp hf.mem, (bias_congr hS l h) ▸ hf.bound⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
  exact h (Set.Ioc_subset_Icc_self hy)

private def half (g : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then g x else 0

/-- A monotone profile supported on one side of zero is the difference of two
monotone functions. The second accounts for the jump at zero. -/
private lemma half_movement {M S l e} (hS : S ⊆ host M)
    (test : ∀ (g : ℝ → ℝ) (V : ℝ), (Monotone g ∨ Antitone g) →
      (∀ y, 0 ≤ g y ∧ g y ≤ V) → Movement M S l e g V)
    {g q : ℝ → ℝ} (hg : Antitone g) (hn : ∀ y, 0 ≤ g y) {V : ℝ} (hp : g 0 ≤ V)
    (hq : Monotone q ∨ Antitone q) :
    Movement M S l e (fun y => half g (q y)) (V + V) := by
  let A (y : ℝ) := g (max y 0)
  let J (y : ℝ) := if y ≤ 0 then g 0 else 0
  have hA : Antitone A := fun _ _ h => hg (max_le_max_right _ h)
  have hJ : Antitone J := by
    intro x y h
    dsimp only [J]
    split_ifs <;> first | exact le_rfl | exact hn 0 | linarith
  have comp {f : ℝ → ℝ} (hf : Antitone f) : Monotone (f ∘ q) ∨ Antitone (f ∘ q) := by
    rcases hq with h | h
    · exact Or.inr fun _ _ hab => hf (h hab)
    · exact Or.inl fun _ _ hab => hf (h hab)
  have a := test (A ∘ q) V (comp hA) (fun y => ⟨hn _, (hg (le_max_right _ _)).trans hp⟩)
  have j := test (J ∘ q) V (comp hJ) (by
    intro y
    dsimp only [Function.comp_apply, J]
    split_ifs
    · exact ⟨hn _, hp⟩
    · exact ⟨le_rfl, (hn 0).trans hp⟩)
  apply (a.sub j).congr hS
  intro y _
  dsimp only [Function.comp_apply, A, J, half]
  rcases le_or_gt (q y) 0 with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h, max_eq_left h.le]

theorem correctedKernel_movement {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {τ κ z : ℝ}
    (hτ : 0 < τ) (hκ : κ = S.card / Real.sqrt M) (hκ' : κ ≤ 1)
    (hE : (∫ v, (density M S (τ / 10 ^ 10) v - κ) ^ 2 ∂unitVolume) ≤ (2001 / 1000) * τ) :
    MemLp (correctedKernel τ κ z) ⊤ unitVolume ∧
    |bias M S (τ / 10 ^ 10) (correctedKernel τ κ z)| ≤
      (4 * Row.peak + 2 * Row.ramp 0 / 48) * (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) * τ := by
  let e := (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) * τ
  let l := τ / 10 ^ 10
  have test (g : ℝ → ℝ) (V : ℝ) (h : Monotone g ∨ Antitone g) (hb : ∀ y, 0 ≤ g y ∧ g y ≤ V) :
      Movement M S l e g V := by
    subst κ
    rcases h with h | h
    · exact ⟨bounded_mem h.measurable hb, by simpa only [e, ← mul_assoc] using bias_monotone hS hτ hκ' h hb hE⟩
    · exact ⟨bounded_mem h.measurable hb, by simpa only [e, ← mul_assoc] using bias_antitone hS hτ hκ' h hb hE⟩
  let plus (y : ℝ) := (y - z) / τ
  let minus (y : ℝ) := (z - y) / τ
  have f := half_movement hS test forward_antitone forward_nonneg forward_peak
    (q := plus) (.inl fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) hτ.le)
  have b := half_movement hS test backward_antitone backward_nonneg backward_peak
    (q := minus) (.inr fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_left h _) hτ.le)
  let P (y : ℝ) := Row.ramp (max (y / τ) 0)
  let Q (y : ℝ) := P (1 - y)
  have hP : Antitone P := fun _ _ h => ramp_antitone (max_le_max_right _ (div_le_div_of_nonneg_right h hτ.le))
  have hQ : Monotone Q := fun _ _ h => hP (sub_le_sub_left h _)
  have bounds (y : ℝ) : 0 ≤ P y ∧ P y ≤ Row.ramp 0 := ⟨ramp_nonneg _, ramp_antitone (le_max_right _ _)⟩
  have p := test P _ (.inr hP) bounds
  have q := test Q _ (.inl hQ) (fun y => bounds (1 - y))
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  have combined := (f.add b).sub ((p.add q).mul (show 0 ≤ κ / 48 by positivity))
  have realProfile := combined.congr (G := correctedKernel τ κ z) hS (by
    intro y hy
    dsimp only [correctedKernel, boundary, P, Q, plus, minus, half, Row.localKernel]
    rw [max_eq_left (div_nonneg hy.1 hτ.le), max_eq_left (div_nonneg (sub_nonneg.mpr hy.2) hτ.le)]
    rcases lt_trichotomy y z with h | rfl | h
    · simp [h, not_lt.mpr h.le, div_pos (sub_pos.mpr h) hτ,
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hτ.le)]
    · simp
    · simp [h, div_pos (sub_pos.mpr h) hτ,
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hτ.le)])
  refine ⟨realProfile.mem, realProfile.bound.trans ?_⟩
  rw [mul_assoc (4 * Row.peak + _)]
  apply mul_le_mul_of_nonneg_right _ (by dsimp [e]; positivity)
  linarith only [mul_le_mul_of_nonneg_right hκ' (ramp_nonneg 0)]

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis
