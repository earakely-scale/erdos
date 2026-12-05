import ErdosSwarm.Erdos530ParabolaPreimage
import ErdosSwarm.Erdos530SidonTranslate
import ErdosSwarm.Erdos530Spread

/-!
# Simultaneous concentration for translated Sidon templates

A list of size-`p` templates may depend on the plane map. All its members
use the same subsequent uniform shift. The union bound costs the list size
only for translation fluctuations. The image and the kernel depend on the
map alone and control every integer maximum at once.
-/

namespace ErdosSwarm.Erdos530TemplateConcentration

open Filter Finset Erdos530DigitMoments Erdos530DigitTuple Erdos530KernelDifferences
  Erdos530ParabolaPreimage Erdos530ProjectionConcentration Erdos530SidonTranslate
open scoped BigOperators Pointwise Topology

abbrev Plane (p : ℕ) := ZMod p × ZMod p
abbrev PlaneMap (r p : ℕ) [Fact p.Prime] := (Fin r → ZMod p) →ₗ[ZMod p] Plane p

/-- Fraction of a finite sample space satisfying the event. -/
noncomputable def eventFraction {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical exact ((univ.filter P).card : ℝ) / Fintype.card Ω

section Events

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Counting form for any chosen decision procedure for the event. -/
theorem eventFraction_eq_card (P : Ω → Prop) [DecidablePred P] :
    eventFraction P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  apply congrArg (fun s : Finset Ω => (s.card : ℝ) / Fintype.card Ω)
  exact filter_congr_decidable _ _ _

/-- Event inclusion bounds probabilities, including for an index chosen after sampling. -/
theorem eventFraction_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    eventFraction P ≤ eventFraction Q := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right univ fun x _ hx => h x hx)

private theorem eventFraction_or_le (P Q : Ω → Prop) :
    eventFraction (fun x => P x ∨ Q x) ≤ eventFraction P + eventFraction Q := by
  classical
  simp only [eventFraction_eq_card]
  rw [filter_or, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_union_le _ _

private theorem eventFraction_exists_le {K : ℕ} (P : Fin K → Ω → Prop) :
    eventFraction (fun x => ∃ j, P j x) ≤ ∑ j, eventFraction (P j) := by
  classical
  have h : (univ.filter fun x => ∃ j, P j x) = univ.biUnion (fun j => univ.filter (P j)) := by
    ext x
    simp
  simp only [eventFraction_eq_card]
  rw [h, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_biUnion_le

private theorem eventFraction_eq_expect (P : Ω → Prop) [DecidablePred P] :
    eventFraction P = 𝔼 x, if P x then (1 : ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  exact eventFraction_eq_card P

private theorem eventFraction_product (P : Ω × Γ → Prop) :
    eventFraction P = 𝔼 x, eventFraction (fun y => P (x, y)) := by
  classical
  rw [eventFraction_eq_expect, ← univ_product_univ, expect_product]
  exact expect_congr rfl fun x _ => (eventFraction_eq_expect _).symm

private theorem eventFraction_fst [Nonempty Γ] (P : Ω → Prop) :
    eventFraction (fun u : Ω × Γ => P u.1) = eventFraction P := by
  classical
  rw [eventFraction_product, eventFraction_eq_expect P]
  apply expect_congr rfl
  intro x _
  by_cases hx : P x <;> simp [eventFraction_eq_card, hx]

end Events

variable {r p : ℕ} [hp : Fact p.Prime]

/-- Fraction of the plane occupied by the reduced sample. -/
noncomputable def imageDensity (X : Finset (Fin r → Fin 8)) (L : PlaneMap r p) : ℝ :=
  (((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2

/-- Half the distinct nonzero killed differences, normalized by the field size. -/
noncomputable def kernelFraction (X : Finset (Fin r → Fin 8)) (L : PlaneMap r p) : ℝ :=
  ((kernelDifferences (X.image (modRow p)) L.toAddMonoidHom).card : ℝ) / (2 * p)

/-- The largest strict Sidon subset among all encoded rows mapping to the translated template. -/
def integerMaximum (X : Finset (Fin r → Fin 8)) (L : PlaneMap r p) (z : Plane p)
    (T : Finset (Plane p)) : ℕ :=
  ((X.filter fun x => L (modRow p x) ∈ z +ᵥ T).image encodeRow).maxSidonSubsetCard

/-- One kernel controls the full integer preimage for every translate of every Sidon template. -/
theorem abs_maximum_sub_hits_le_kernel (hp14 : 14 < p)
    (X : Finset (Fin r → Fin 8)) (L : PlaneMap r p) (z : Plane p)
    (T : Finset (Plane p)) (hT : IsSidon (T : Set (Plane p))) :
    |(integerMaximum X L z T : ℝ) / p -
      (translateHits ((X.image (modRow p)).image L) T z : ℝ) / p| ≤ kernelFraction X L := by
  let A := X.image (modRow p)
  let U := z +ᵥ T
  let H := (A.image L ∩ U).card
  let M := integerMaximum X L z T
  let D := (kernelDifferences A L.toAddMonoidHom).card
  have hs : IsSidon (U : Set (Plane p)) := by
    simpa only [U, vadd_finset_def, coe_image, vadd_eq_add] using Erdos530.isSidon_image_add_left z hT
  have hM : M = (A.filter fun x => L x ∈ U).maxSidonSubsetCard := by
    dsimp only [M, integerMaximum, A, U]
    rw [maxSidonSubsetCard_encodeRow_eq hp14, filter_image]
  have hlo : H ≤ M := by
    rw [hM]
    exact occupied_le_maxSidonSubsetCard A L.toAddMonoidHom U (Set.IsSidon.subset hs inter_subset_right)
  have hhi : 2 * (M - H) ≤ D := by
    have h : M ≤ H + D / 2 := hM ▸ maxSidonSubsetCard_preimage_le A L.toAddMonoidHom U
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  change |(M : ℝ) / p - H / p| ≤ D / (2 * p)
  rw [← sub_div, ← Nat.cast_sub hlo, abs_of_nonneg (by positivity), ← div_div]
  apply div_le_div_of_nonneg_right _ hpR.le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [mul_comm]
  exact_mod_cast hhi

private theorem translate_deviation_le (I T : Finset (Plane p))
    (hT : IsSidon (T : Set (Plane p))) (ht : T.card = p) {η : ℝ} (hη : 0 < η) :
    eventFraction (fun z => η ≤ |(translateHits I T z : ℝ) / p - (I.card : ℝ) / (p : ℝ) ^ 2|) ≤
      ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2 * η ^ 2) := by
  let f (z : Plane p) := (translateHits I T z : ℝ) / p - (I.card : ℝ) / (p : ℝ) ^ 2
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsize : Fintype.card (Plane p) = p ^ 2 := by simp [Plane, sq]
  have hv := translateVariance_le_half_of_card_sq I T hT (hsize.trans (congrArg (· ^ 2) ht.symm))
  rw [ht] at hv
  have hsq : (𝔼 z, f z ^ 2) = translateVariance I T / (p : ℝ) ^ 2 := by
    rw [translateVariance, ht, hsize, Nat.cast_pow, expect_div]
    apply expect_congr rfl
    intro z _
    dsimp [f]
    field_simp
  have h := sq_mul_fraction_abs_ge_le_expect_sq f hη.le
  rw [hsq] at h
  change eventFraction (fun z => η ≤ |f z|) ≤ _
  calc
    _ ≤ (((p : ℝ) - 1) / 2 / (p : ℝ) ^ 2) / η ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hη)).2
      rw [mul_comm]
      exact h.trans (div_le_div_of_nonneg_right hv (sq_nonneg _))
    _ = _ := by rw [div_div, div_div, mul_assoc]

variable [Fintype (PlaneMap r p)]

/-- The kernel event is counted once over all maps, including maps of deficient rank. -/
theorem kernel_deviation_le (X : Finset (Fin r → Fin 8)) {η : ℝ} (hη : 0 < η) :
    eventFraction (fun L : PlaneMap r p => η ≤ kernelFraction X L) ≤
      ((15 : ℝ) ^ r - 1) / (2 * (p : ℝ) ^ 3 * η) := by
  let A := X.image (modRow p)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hn (L : PlaneMap r p) : 0 ≤ kernelFraction X L := by unfold kernelFraction; positivity
  have h := mul_fraction_ge_le_expect_abs (kernelFraction (p := p) X) η
  simp only [abs_of_nonneg (hn _)] at h
  have hcard : (((A - A).erase 0).card : ℝ) ≤ (15 : ℝ) ^ r - 1 := by
    have hn : ((A - A).erase 0).card ≤ 15 ^ r - 1 := card_nonzero_digit_differences_le (p := p) X
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show ((A - A).erase 0).card + 1 ≤ 15 ^ r by
      have := Nat.one_le_pow r 15 (by decide)
      omega)
  have hmean : (𝔼 L : PlaneMap r p, kernelFraction X L) =
      (((A - A).erase 0).card : ℝ) / (2 * (p : ℝ) ^ 3) := by
    unfold kernelFraction
    rw [← expect_div, expect_card_kernelDifferences (ZMod p)]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, A, div_div]
    ring
  rw [hmean] at h
  rw [← div_div]
  apply (le_div_iff₀ hη).2
  rw [mul_comm]
  exact h.trans (div_le_div_of_nonneg_right hcard (by positivity))

/-- With one shift shared by all templates, only the conditional hit-count deviation
incurs a factor of `K`. The center `a` is arbitrary and the family may be empty. -/
theorem simultaneous_deviation_le {K : ℕ} (hp14 : 14 < p) {η : ℝ} (hη : 0 < η)
    (X : Finset (Fin r → Fin 8)) (T : PlaneMap r p → Fin K → Finset (Plane p))
    (hT : ∀ L j, IsSidon (T L j : Set (Plane p))) (ht : ∀ L j, (T L j).card = p) (a : ℝ) :
    eventFraction (fun u : PlaneMap r p × Plane p => ∃ j : Fin K,
      3 * η ≤ |(integerMaximum X u.1 u.2 (T u.1 j) : ℝ) / p - a|) ≤
      (K : ℝ) * (p - 1 : ℝ) / (2 * (p : ℝ) ^ 2 * η ^ 2) +
        eventFraction (fun L : PlaneMap r p => η ≤ |imageDensity X L - a|) +
        eventFraction (fun L : PlaneMap r p => η ≤ kernelFraction X L) := by
  classical
  let H (u : PlaneMap r p × Plane p) (j : Fin K) : ℝ :=
    (translateHits ((X.image (modRow p)).image u.1) (T u.1 j) u.2 : ℝ) / p
  let badHits (u : PlaneMap r p × Plane p) := ∃ j, η ≤ |H u j - imageDensity X u.1|
  let badImage (L : PlaneMap r p) := η ≤ |imageDensity X L - a|
  let badKernel (L : PlaneMap r p) := η ≤ kernelFraction X L
  let b := (p - 1 : ℝ) / (2 * (p : ℝ) ^ 2 * η ^ 2)
  have hhit : eventFraction badHits ≤ (K : ℝ) * b := by
    rw [eventFraction_product, ← Fintype.expect_const ((K : ℝ) * b) (ι := PlaneMap r p)]
    apply expect_le_expect
    intro L _
    let P (j : Fin K) (z : Plane p) := η ≤ |H (L, z) j - imageDensity X L|
    calc
      _ ≤ ∑ j, eventFraction (P j) := eventFraction_exists_le P
      _ ≤ ∑ _j : Fin K, b := sum_le_sum fun j _ =>
        translate_deviation_le ((X.image (modRow p)).image L) (T L j) (hT L j) (ht L j) hη
      _ = _ := by simp
  have cover (u : PlaneMap r p × Plane p) :
      (∃ j, 3 * η ≤ |(integerMaximum X u.1 u.2 (T u.1 j) : ℝ) / p - a|) →
        (badHits u ∨ badImage u.1) ∨ badKernel u.1 := by
    rintro ⟨j, hj⟩
    by_contra h
    obtain ⟨hfirst, hk⟩ := not_or.mp h
    obtain ⟨hh, hi⟩ := not_or.mp hfirst
    let m := (integerMaximum X u.1 u.2 (T u.1 j) : ℝ) / p
    have h₁ : |m - H u j| ≤ kernelFraction X u.1 :=
      abs_maximum_sub_hits_le_kernel hp14 X u.1 u.2 (T u.1 j) (hT u.1 j)
    have h₂ : |H u j - imageDensity X u.1| < η := lt_of_not_ge fun hj => hh ⟨j, hj⟩
    have h₃ : |imageDensity X u.1 - a| < η := lt_of_not_ge hi
    have h₄ : kernelFraction X u.1 < η := lt_of_not_ge hk
    change 3 * η ≤ |m - a| at hj
    linarith only [hj, h₁, h₂, h₃, h₄, abs_sub_le m (H u j) a, abs_sub_le (H u j) (imageDensity X u.1) a]
  calc
    _ ≤ eventFraction (fun u => (badHits u ∨ badImage u.1) ∨ badKernel u.1) := eventFraction_mono cover
    _ ≤ (eventFraction badHits + eventFraction (fun u : PlaneMap r p × Plane p => badImage u.1)) +
        eventFraction (fun u : PlaneMap r p × Plane p => badKernel u.1) :=
      (eventFraction_or_le _ _).trans (add_le_add_left (eventFraction_or_le _ _) _)
    _ ≤ _ := by
      rw [eventFraction_fst, eventFraction_fst, mul_div_assoc]
      exact add_le_add_left (add_le_add_left hhit _) _

/-- One dimension threshold controls every eligible prime, digit sample, and map-dependent
list of at most `k p` templates whenever `k p / p → 0`. The bad event is existential
in the template index and is measured over a uniform map and a single uniform shift. -/
theorem eventually_simultaneous_concentration (k : ℕ → ℕ)
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 0))
    {B δ ε : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] [Fintype (PlaneMap r p)]
      (X : Finset (Fin r → Fin 8)), 8 ^ r ≤ (49 * r + 1) * X.card →
      (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B → ∀ (K : ℕ), K ≤ k p →
      ∀ (T : PlaneMap r p → Fin K → Finset (Plane p)),
      (∀ L j, IsSidon (T L j : Set (Plane p))) → (∀ L j, (T L j).card = p) →
      let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
      eventFraction (fun u : PlaneMap r p × Plane p => ∃ j : Fin K,
        δ ≤ |(integerMaximum X u.1 u.2 (T u.1 j) : ℝ) / p - a|) < ε := by
  let η := δ / 3
  let s := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨P, hP⟩ := eventually_atTop.1
    (hk.eventually_lt_const (show 0 < s * (2 * η ^ 2) by positivity))
  filter_upwards [eventually_lt_prime (max P 14) hB, eventually_emptyFraction_concentration hB hs hη,
    eventually_digit_difference_bound_lt hB (mul_pos hs hη)] with
    r hprime himage hdiff p hp maps X hX hρ K hK T hT ht
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpLarge := hprime p X hX hρ
  have hp14 : 14 < p := (le_max_right P 14).trans_lt hpLarge
  let e := Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
  let a := 1 - e
  have hcost : (K : ℝ) * (p - 1 : ℝ) / (2 * (p : ℝ) ^ 2 * η ^ 2) < s := calc
    _ ≤ (k p : ℝ) * p / (2 * (p : ℝ) ^ 2 * η ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg K)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hpR.le)
    _ = ((k p : ℝ) / p) / (2 * η ^ 2) := by field_simp
    _ < s := (div_lt_iff₀ (by positivity)).2 (hP p ((le_max_left P 14).trans hpLarge.le))
  have hflip (L : PlaneMap r p) : |imageDensity X L - a| = |emptyFraction p X L - e| := by
    rw [← abs_neg (emptyFraction p X L - e)]
    congr 1
    unfold imageDensity emptyFraction
    dsimp only [a]
    ring
  have hI : eventFraction (fun L : PlaneMap r p => η ≤ |imageDensity X L - a|) < s := by
    simp_rw [hflip]
    rw [eventFraction_eq_card]
    exact (himage p X hX hρ).2
  have hD : eventFraction (fun L : PlaneMap r p => η ≤ kernelFraction X L) < s := calc
    _ ≤ _ := kernel_deviation_le X hη
    _ ≤ (15 : ℝ) ^ r / (2 * (p : ℝ) ^ 3) / η := by
      rw [div_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ < s := (div_lt_iff₀ hη).2 (hdiff p X hX hρ)
  have h := simultaneous_deviation_le hp14 hη X T hT ht a
  rw [show 3 * η = δ by dsimp [η]; ring] at h
  exact h.trans_lt ((add_lt_add (add_lt_add hcost hI) hD).trans_eq (by dsimp [s]; ring))

end ErdosSwarm.Erdos530TemplateConcentration
