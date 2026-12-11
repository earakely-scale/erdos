import ErdosSwarm.Erdos530Gap93.DensitySet
import ErdosSwarm.Erdos530PrimeField

/-!
# The 93/100 Sidon bound on every arithmetic progression of one set

Sampling an independent Bernoulli mask at the distinct sites `a + d*i` preserves its law.
The density and Sidon estimates for ordinary prefixes therefore hold on each progression
with positive step. There are countably many pairs `(a,d)`, so one mask works for all of
them. The length threshold may depend on the pair.

The probability input is the 93/100 row in §6 of `experiments/erdos530/upper-slope2/NOTES.md`,
built on the random deletion argument of
[Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-- The first `M` sites of the progression `a+d, a+2d, …`. -/
def progressionPrefix (a d M : ℕ) : Set ℕ :=
  (fun i => a + d * i) '' Set.Icc 1 M

/-- Sampling a Bernoulli mask at any sequence of distinct sites preserves its full law. -/
theorem measurePreserving_infiniteDeletionLaw_comp (p : unitInterval) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    MeasurePreserving (fun ω : ℕ → Bool => ω ∘ f) (infiniteDeletionLaw p) (infiniteDeletionLaw p) :=
  ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (f i),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bernoulliMeasure true false p) hf⟩

/-- The actual survivors on a progression are the affine image of its sampled prefix. -/
theorem survivorSet_inter_progressionPrefix (ω : ℕ → Bool) (a : ℕ) {d : ℕ} (hd : 0 < d)
    (M : ℕ) :
    survivorSet ω ∩ progressionPrefix a d M =
      (fun i => a + d * i) '' (prefixSurvivors M (ω ∘ fun i => a + d * i) : Set ℕ) := by
  rw [← survivorSet_inter_Icc]
  ext x
  constructor
  · rintro ⟨hx, i, hi, rfl⟩
    exact ⟨i, ⟨⟨hi.1, hx.2⟩, hi⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hI⟩, rfl⟩
    exact ⟨⟨(Nat.mul_pos hd hI.1).trans_le (Nat.le_add_left _ _), hi.2⟩, i, hI, rfl⟩

private theorem affine_injective (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : ℕ => a + d * i) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

/-- A bound for all Sidon subsets of a finite set transfers to every positive-step affine image. -/
theorem sidon_bound_affine_image (a : ℕ) {d : ℕ} (hd : 0 < d) (B : Finset ℕ)
    (hB : ∀ T ⊆ B, IsSidon (T : Set ℕ) → (T.card : ℝ) < 93 / 100 * Real.sqrt B.card)
    (S : Set ℕ) (hSB : S ⊆ (fun i => a + d * i) '' (B : Set ℕ)) (hS : IsSidon S) :
    (S.ncard : ℝ) < 93 / 100 * Real.sqrt ((fun i => a + d * i) '' (B : Set ℕ)).ncard := by
  classical
  let f (i : ℕ) := a + d * i
  have hfin := (B.finite_toSet.image f).subset hSB
  have hsub : hfin.toFinset ⊆ B.image f := by
    simpa only [← Finset.coe_subset, Set.Finite.coe_toFinset, Finset.coe_image] using hSB
  obtain ⟨T, hTB, hT, hcard⟩ := Erdos530PrimeField.exists_sidon_of_image_sidon B f
    (by
      intro i _ j _ k _ l _ h
      simp only [f, add_add_add_comm a _ a _, ← Nat.mul_add, h])
    hfin.toFinset hsub (by simpa only [Set.Finite.coe_toFinset] using hS)
  rw [Set.ncard_image_of_injective _ (affine_injective a hd), Set.ncard_coe_finset,
    Set.ncard_eq_toFinset_card S hfin, ← hcard]
  exact hB T hTB hT

/-- Almost every mask has relative density `q` and the eventual 93/100 Sidon bound
simultaneously on every fixed positive-step arithmetic progression. -/
theorem ae_density_and_sidon_bound_on_progressions :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ a d : ℕ, 0 < d →
      Tendsto (fun M : ℕ => ((survivorSet ω ∩ progressionPrefix a d M).ncard : ℝ) / M)
        atTop (𝓝 q) ∧
      ∀ᶠ M : ℕ in atTop, ∀ S ⊆ survivorSet ω ∩ progressionPrefix a d M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a d M).ncard := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun d => ae_all_iff.2 fun hd => ?_
  have hp := measurePreserving_infiniteDeletionLaw_comp delta (affine_injective a hd)
  filter_upwards [hp.quasiMeasurePreserving.tendsto_ae ae_density_and_sidon_bound] with ω hω
  obtain ⟨hdensity, hbounds⟩ := hω
  refine ⟨?_, ?_⟩
  · simpa only [survivorSet_inter_progressionPrefix ω a hd,
      Set.ncard_image_of_injective _ (affine_injective a hd), Set.ncard_coe_finset] using hdensity
  · filter_upwards [hbounds] with M hM
    rw [survivorSet_inter_progressionPrefix ω a hd]
    exact sidon_bound_affine_image a hd _ hM

/-- One set of positive integers has density `186757/216000` along every progression
and the 93/100 bound for all Sidon subsets of every sufficiently long progression prefix. -/
theorem exists_density_set_sidon_bound_on_progressions :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ∀ a d : ℕ, 0 < d →
      Tendsto (fun M : ℕ => ((A ∩ progressionPrefix a d M).ncard : ℝ) / M)
        atTop (𝓝 (186757 / 216000)) ∧
      ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ progressionPrefix a d M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix a d M).ncard := by
  obtain ⟨ω, hω⟩ := ae_density_and_sidon_bound_on_progressions.exists
  exact ⟨survivorSet ω, fun _ hi => hi.1, by simpa only [q_eq] using hω⟩

end ErdosSwarm.Erdos530Gap93
