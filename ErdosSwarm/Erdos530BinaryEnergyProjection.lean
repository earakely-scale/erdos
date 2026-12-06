import ErdosSwarm.Erdos530BinaryDensity
import ErdosSwarm.Erdos530DigitEnergy
import ErdosSwarm.Erdos530WeightedPairs

/-!
# Improving a binary projection using the additive energy of its labels

All counts concern ordered pairs, including repeated points. The accompanying
note is in the binary-projection experiment for Erdős problem 530.
-/

namespace ErdosSwarm.Erdos530BinaryEnergyProjection

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Choosing one representative per image loses at most four times the number
of discarded points times the square of the original size in ordered energy. -/
theorem energy_le_image_add_loss [DecidableEq V] [DecidableEq W]
    (X : Finset V) (P : V →+ W) :
    X.addEnergy X ≤ (X.image P).addEnergy (X.image P) +
      4 * (X.card - (X.image P).card) * X.card ^ 2 := by
  obtain ⟨S, hSX, hinj, hSimg⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := P) (X : Set V) (X.image P) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have hsub : S ⊆ X := hSX
  have hcard : S.card = (X.image P).card :=
    (card_image_of_injOn hinj).symm.trans (congrArg card hSimg)
  have hloss := Erdos530DigitEnergy.addEnergy_union_le S (X \ S)
  rw [union_sdiff_of_subset hsub, card_sdiff_of_subset hsub, hcard] at hloss
  apply hloss.trans
  apply Nat.add_le_add_right
  rw [← hSimg]
  unfold Finset.addEnergy
  apply card_le_card_of_injOn (fun p => ((P p.1.1, P p.1.2), (P p.2.1, P p.2.2)))
  · rintro ⟨⟨a, b⟩, c, d⟩ hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := by simpa only [mem_product] using hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,
      mem_image_of_mem _ hb⟩, mem_product.mpr ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hd⟩⟩,
      by simpa only [map_add] using congrArg P he⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ hp ⟨⟨a', b'⟩, c', d'⟩ hp' he
    have hp := (mem_filter.mp hp).1
    have hp' := (mem_filter.mp hp').1
    simp only [mem_product] at hp hp'
    change ((P a, P b), P c, P d) = ((P a', P b'), P c', P d') at he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨⟨hinj hp.1.1 hp'.1.1 he.1.1, hinj hp.1.2 hp'.1.2 he.1.2⟩,
      hinj hp.2.1 hp'.2.1 he.2.1, hinj hp.2.2 hp'.2.2 he.2.2⟩

/-- Number of ordered pairs with sum equal to a specified vector. -/
def pairCount [DecidableEq V] (X : Finset V) (z : V) : ℕ :=
  ((X ×ˢ X).filter fun p => p.1 + p.2 = z).card

variable [DecidableEq V] [Fintype V] [Module (ZMod 2) V]

omit [Fintype V] [Module (ZMod 2) V] in
private theorem pairCount_le (X : Finset V) (z : V) : pairCount X z ≤ X.card := by
  apply card_le_card_of_injOn Prod.fst (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
  change a = a' at he
  subst a'
  exact Prod.ext rfl (add_left_cancel ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm))

omit [Fintype V] in
private theorem pairCount_zero (X : Finset V) : pairCount X (0 : V) = X.card := by
  have same : (X ×ˢ X).filter (fun p => p.1 + p.2 = 0) = X.diag := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_diag, ← ZModModule.sub_eq_add, sub_eq_zero]
    aesop
  rw [pairCount, same, diag_card]

omit [Module (ZMod 2) V] in
private theorem sum_pairCount (X : Finset V) : ∑ w, pairCount X w = X.card ^ 2 := by
  unfold pairCount
  rw [sum_card_fiberwise_eq_card_filter]
  simp [sq]

/-- A nonzero direction with few overlaps. The right side of the inequality
decreases as the energy increases at fixed size. -/
theorem exists_low_overlap_direction (X : Finset V) (hne : X.Nonempty)
    (hlt : X.card < Fintype.card V) :
    ∃ z : V, z ≠ 0 ∧ pairCount X z * X.card * (Fintype.card V - X.card) +
      X.addEnergy X ≤ X.card ^ 3 := by
  obtain ⟨z, _, hmin⟩ := exists_min_image (univ : Finset V) (pairCount X) univ_nonempty
  have hsum := sum_pairCount X
  have hpos := hne.card_pos
  have hz : z ≠ 0 := by
    rintro rfl
    have h := sum_le_sum (s := (univ : Finset V)) (fun w _ => hmin w (mem_univ w))
    rw [pairCount_zero, sum_const, card_univ, smul_eq_mul, hsum] at h
    nlinarith only [Nat.mul_lt_mul_of_pos_right hlt hpos, h]
  refine ⟨z, hz, ?_⟩
  have step (w : V) : pairCount X w ^ 2 + pairCount X z * X.card ≤
      X.card * pairCount X w + pairCount X z * pairCount X w := by
    have h₁ := hmin w (mem_univ w)
    have h₂ := pairCount_le X w
    zify at h₁ h₂ ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have h := sum_le_sum (s := (univ : Finset V)) (fun w _ => step w)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, hsum] at h
  rw [Finset.addEnergy_eq_sum_sq]
  change pairCount X z * X.card * (Fintype.card V - X.card) +
    (∑ w, pairCount X w ^ 2) ≤ X.card ^ 3
  zify [hlt.le] at h ⊢
  linarith only [h]

omit [Fintype V] in
/-- Projection along a nonzero direction merges half the ordered pairs with
that sum. -/
theorem card_image_quotient_line (X : Finset V) {z : V} (hz : z ≠ 0) :
    2 * (X.image (Submodule.span (ZMod 2) {z}).mkQ).card + pairCount X z = 2 * X.card := by
  classical
  let K := Submodule.span (ZMod 2) ({z} : Set V)
  let P := K.mkQ
  have eq_image (a b : V) : P a = P b ↔ a = b ∨ a + b = z := by
    change Submodule.Quotient.mk a = (Submodule.Quotient.mk b : V ⧸ K) ↔ _
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      fin_cases c
      · left
        change (0 : ZMod 2) • z = a - b at hc
        exact sub_eq_zero.mp (by simpa using hc.symm)
      · right
        change (1 : ZMod 2) • z = a - b at hc
        simpa [ZModModule.sub_eq_add] using hc.symm
    · rintro (rfl | he)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simpa [ZModModule.sub_eq_add] using he.symm⟩
  let pairs := X.offDiag.filter fun p => P p.1 = P p.2
  let fiber (y : V ⧸ K) := X.filter fun x => P x = y
  have hcoll : pairs.card = pairCount X z := by
    apply congrArg card
    ext ⟨a, b⟩
    simp only [pairs, mem_filter, mem_offDiag, mem_product, eq_image]
    have : a + b = z → a ≠ b := by
      rintro he rfl
      exact hz (he.symm.trans (ZModModule.add_self a))
    tauto
  have in_fiber (y : V ⧸ K) :
      pairs.filter (fun p => P p.1 = y) = (fiber y).offDiag := by
    ext p
    simp only [pairs, fiber, mem_filter, mem_offDiag]
    grind
  have hcount := card_eq_sum_card_fiberwise (s := pairs) (t := X.image P)
    (f := fun p => P p.1) (fun p hp =>
      mem_image_of_mem P (mem_offDiag.mp (mem_filter.mp hp).1).1)
  simp_rw [in_fiber, offDiag_card, ← Nat.mul_sub_one] at hcount
  have step (y) (hy : y ∈ X.image P) :
      2 + (fiber y).card * ((fiber y).card - 1) = 2 * (fiber y).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hpos : 0 < (fiber (P a)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
    have hsub : fiber (P a) ⊆ {a, z + a} := by
      intro x hx
      rcases (eq_image x a).mp (mem_filter.mp hx).2 with h | h
      · simp [h]
      · have : x = z + a := by rw [← h, add_assoc, ZModModule.add_self, add_zero]
        simp [this]
    have hle : (fiber (P a)).card ≤ 2 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    rcases (show (fiber (P a)).card = 1 ∨ (fiber (P a)).card = 2 by omega) with h | h <;> simp [h]
  change 2 * (X.image P).card + pairCount X z = 2 * X.card
  rw [← hcoll, hcount]
  calc
    _ = ∑ y ∈ X.image P, (2 + (fiber y).card * ((fiber y).card - 1)) := by
      simp [sum_add_distrib, mul_comm]
    _ = ∑ y ∈ X.image P, 2 * (fiber y).card := sum_congr rfl step
    _ = _ := by rw [← mul_sum, card_eq_sum_card_image P X]

private theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hn : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith only [sq_nonneg (t - 1)]
  have h := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ht) hn
  nlinarith only [h, sq_nonneg (t ^ 2)]

-- All counts in this estimate have been divided by the intermediate space
-- size to their degree: a=h/v, p=k/v, d=n(z)/v and E=E(Y)/v³.
private theorem improved_fold {a p d E η : ℝ} (ha : 0 < a) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hscale : 6 * a ≤ η) (hscale' : η ≤ 12 * a) (hpa : p ≤ a)
    (hp : 1 - Real.exp (-a) ≤ p)
    (hloss : η * a ^ 3 ≤ E + 4 * (a - p) * a ^ 2) (hdir : d * p * (1 - p) + E ≤ p ^ 3) :
    1 - 2 * p + d ≤ Real.exp (-(2 * a) * (1 + η ^ 2 / 64)) := by
  have hsmall : a - p ≤ η * a / 12 := by
    nlinarith only [hp, exp_neg_le_quadratic ha.le, mul_le_mul_of_nonneg_right hscale ha.le]
  have hkeep : 7 / 8 * a ≤ p := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hη₁ ha.le, ha]
  have hpp : 0 < p := by linarith
  have hp₁ : p < 1 := by linarith
  have henergy : 2 * η / 3 * p ^ 3 ≤ E := by
    nlinarith only [hloss, mul_le_mul_of_nonneg_right hsmall (sq_nonneg a),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpp.le hpa 3) hη.le]
  have hgap : d * (1 - p) ≤ (1 - 2 * η / 3) * p ^ 2 := (mul_le_mul_iff_right₀ hpp).mp (by
    nlinarith only [henergy, hdir])
  have hr : 1 - 2 * η / 3 ≤ (1 - η / 2) * (1 - p) := by
    nlinarith only [hscale, hpa, mul_nonneg hη.le hpp.le]
  have hd : d ≤ (1 - η / 2) * p ^ 2 := (mul_le_mul_iff_left₀ (sub_pos.mpr hp₁)).mp (by
    nlinarith only [hgap, mul_le_mul_of_nonneg_right hr (sq_nonneg p)])
  have hsaving : 2 * a * (η ^ 2 / 64) ≤ η * p ^ 2 / 2 := by
    have h : a * η ≤ 16 * p ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hkeep 2,
        mul_le_mul_of_nonneg_left hscale' ha.le, sq_nonneg a]
    nlinarith only [mul_le_mul_of_nonneg_left h hη.le]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hp₁.le) (show 1 - p ≤ Real.exp (-a) by linarith) 2
  rw [← Real.exp_nat_mul] at hsq
  push_cast at hsq
  have ht : 0 ≤ η * p ^ 2 / 2 := by positivity
  have he₁ : Real.exp (2 * (-a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    1 - 2 * p + d ≤ Real.exp (2 * (-a)) - η * p ^ 2 / 2 := by nlinarith only [hd, hsq]
    _ ≤ Real.exp (2 * (-a)) * (1 - η * p ^ 2 / 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right he₁ ht]
    _ ≤ Real.exp (2 * (-a)) * Real.exp (-(η * p ^ 2 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (-(η * p ^ 2 / 2))]
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hsaving])

omit [Module (ZMod 2) V] in
private theorem energy_le_cube (X : Finset V) : X.addEnergy X ≤ X.card ^ 3 := by
  rw [Finset.addEnergy_eq_sum_sq]
  calc
    (∑ w, pairCount X w ^ 2) ≤ ∑ w, X.card * pairCount X w := by
      apply sum_le_sum
      intro w _
      simpa [sq] using Nat.mul_le_mul_right (pairCount X w) (pairCount_le X w)
    _ = _ := by rw [← mul_sum, sum_pairCount]; ring

variable [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- Every eligible binary target admits a projection with the stronger
occupancy exponent whenever the normalized additive energy is at least η. -/
theorem exists_projection_of_energy (X : Finset V) (hne : X.Nonempty) {η : ℝ} (hη : 0 < η)
    (hE : η * (X.card : ℝ) ^ 3 ≤ X.addEnergy X) (hm : η * Fintype.card W ≤ 3 * X.card) :
    ∃ L : V →ₗ[ZMod 2] W, (Fintype.card W : ℝ) *
      (1 - Real.exp (-((1 + η ^ 2 / 64) * X.card / Fintype.card W))) ≤ (X.image L).card := by
  classical
  let h : ℝ := X.card
  have hh₁ : 1 ≤ h := by dsimp [h]; exact_mod_cast hne.card_pos
  have hh : 0 < h := by linarith
  have hcub : (X.addEnergy X : ℝ) ≤ h ^ 3 := by dsimp [h]; exact_mod_cast energy_le_cube X
  have hη₁ : η ≤ 1 := (mul_le_mul_iff_left₀ (pow_pos hh 3)).mp (by
    linarith only [hE.trans hcub] : η * h ^ 3 ≤ 1 * h ^ 3)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
    (show 1 ≤ 6 * h / η from (le_div_iff₀ hη).mpr (by linarith)) (by norm_num : (1 : ℝ) < 2)
  let U := Fin (j + 1) → ZMod 2
  let v : ℝ := Fintype.card U
  have hvpow : v = (2 : ℝ) ^ (j + 1) := by simp [v, U, Fintype.card_fin, ZMod.card]
  have hv : 0 < v := by rw [hvpow]; positivity
  have hvlo : 6 * h ≤ η * v := by
    rw [hvpow, mul_comm η]
    exact (div_le_iff₀ hη).mp hj'.le
  have hvhi : η * v ≤ 12 * h := by
    rw [hvpow, pow_succ]
    linarith only [(le_div_iff₀ hη).mp hj]
  obtain ⟨P, hP⟩ := Erdos530BinaryProjection.exists_projection (W := U) X
  let Y := X.image P
  let k : ℝ := Y.card
  have hk : 0 < k := Nat.cast_pos.mpr (hne.image P).card_pos
  have hkh : k ≤ h := Nat.cast_le.mpr card_image_le
  have hkv : Y.card < Fintype.card U := by
    have : k < v := by nlinarith only [hkh, hh, hvlo, mul_le_mul_of_nonneg_right hη₁ hv.le]
    exact Nat.cast_lt.mp this
  have hmiss : 1 - Real.exp (-(h / v)) ≤ k / v := by
    apply (le_div_iff₀ hv).mpr
    simpa only [mul_comm, neg_div, h, v, Y, k] using hP
  obtain ⟨z, hz, hdir⟩ := exists_low_overlap_direction Y (hne.image P) hkv
  let d : ℝ := pairCount Y z
  let E : ℝ := Y.addEnergy Y
  have hD : d * k * (v - k) + E ≤ k ^ 3 := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hdir
    push_cast [Nat.cast_sub hkv.le] at hc
    exact hc
  have hLoss : η * h ^ 3 ≤ E + 4 * (h - k) * h ^ 2 := by
    apply hE.trans
    have hl := energy_le_image_add_loss X P.toAddMonoidHom
    have hsub : (X.image P.toAddMonoidHom).card ≤ X.card := card_image_le
    have hc := (Nat.cast_le (α := ℝ)).mpr hl
    push_cast [Nat.cast_sub hsub] at hc
    exact hc
  have hnormLoss : η * (h / v) ^ 3 ≤ E / v ^ 3 + 4 * (h / v - k / v) * (h / v) ^ 2 := calc
    _ = (η * h ^ 3) / v ^ 3 := by ring
    _ ≤ (E + 4 * (h - k) * h ^ 2) / v ^ 3 := div_le_div_of_nonneg_right hLoss (pow_nonneg hv.le 3)
    _ = _ := by ring
  have hnormDir : d / v * (k / v) * (1 - k / v) + E / v ^ 3 ≤ (k / v) ^ 3 := calc
    _ = (d * k * (v - k) + E) / v ^ 3 := by field_simp
    _ ≤ k ^ 3 / v ^ 3 := div_le_div_of_nonneg_right hD (pow_nonneg hv.le 3)
    _ = _ := (div_pow ..).symm
  have hsave := improved_fold (a := h / v) (p := k / v) (d := d / v) (E := E / v ^ 3)
    (div_pos hh hv) hη hη₁
    (by rw [← mul_div_assoc]; exact (div_le_iff₀ hv).mpr hvlo)
    (by rw [← mul_div_assoc]; exact (le_div_iff₀ hv).mpr hvhi)
    (div_le_div_of_nonneg_right hkh hv.le) hmiss hnormLoss hnormDir
  let K := Submodule.span (ZMod 2) ({z} : Set U)
  let Q := U ⧸ K
  let : Fintype Q := Fintype.ofFinite _
  let Z := Y.image K.mkQ
  have hQdim : Module.finrank (ZMod 2) Q = j := by
    have hdim := K.finrank_quotient_add_finrank
    have hline : Module.finrank (ZMod 2) K = 1 := finrank_span_singleton hz
    have hUdim : Module.finrank (ZMod 2) U = j + 1 := Module.finrank_fin_fun ..
    dsimp only [Q]
    omega
  have hQsize : v = 2 * (Fintype.card Q : ℝ) := by
    rw [hvpow, Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), hQdim, ZMod.card]
    push_cast
    ring
  have hfold : 1 - (Z.card : ℝ) / Fintype.card Q ≤
      Real.exp (-(2 * (h / v)) * (1 + η ^ 2 / 64)) := by
    apply le_trans _ hsave
    have heq : 2 * (Z.card : ℝ) + d = 2 * k := by
      dsimp only [Z, d, k, K]
      exact_mod_cast card_image_quotient_line Y hz
    rw [hQsize]
    have hq₀ : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hq₀]
    linarith only [heq]
  have hWcard : Fintype.card W ≤ Fintype.card Q := by
    have h : η * (Fintype.card W : ℝ) ≤ η * Fintype.card Q := by
      rw [hQsize] at hvlo
      linarith only [hm, hvlo]
    exact_mod_cast (mul_le_mul_iff_right₀ hη).mp h
  have hdim : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) Q := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card] at hWcard
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hWcard
  obtain ⟨R, _, hR⟩ := Erdos530BinaryProjection.exists_surjective_projection (W := W) Z hdim
  let n := 2 ^ (Module.finrank (ZMod 2) Q - Module.finrank (ZMod 2) W)
  have hcard : Fintype.card Q = n * Fintype.card W := by
    dsimp only [n]
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, ← pow_add,
      Nat.sub_add_cancel hdim]
  have hbase : 0 ≤ 1 - (Z.card : ℝ) / Fintype.card Q := sub_nonneg.mpr
    ((div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (Nat.cast_le.mpr (card_le_univ Z)))
  have hbound := hR.trans (pow_le_pow_left₀ hbase hfold n)
  rw [← Real.exp_nat_mul] at hbound
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hm₀ : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : (n : ℝ) * (-(2 * (h / v)) * (1 + η ^ 2 / 64)) =
      -((1 + η ^ 2 / 64) * h / Fintype.card W) := by
    rw [hQsize, hcard, Nat.cast_mul]
    field_simp
  rw [hexp] at hbound
  refine ⟨R.comp (K.mkQ.comp P), ?_⟩
  have himage : X.image (R.comp (K.mkQ.comp P)) = Z.image R := by
    dsimp only [Z, Y]
    rw [image_image, image_image]
    rfl
  rw [himage]
  apply (le_div_iff₀' hm₀).mp
  linarith only [hbound]

/-- Ordered additive energy divided by the cube of the number of distinct
labels. The empty set has normalized energy zero. -/
noncomputable def normalizedEnergy (X : Finset W) : ℝ :=
  (X.addEnergy X : ℝ) / (X.card : ℝ) ^ 3

open Erdos530SymbolSpace Erdos530BinaryRestriction

/-- The energy-dependent finite Sidon bound on any source with injective
doubling. Repeated labels are counted once in both the energy and the size. -/
theorem exists_sidon_subset_of_label_energy {α : Type*} [AddCommMonoid α]
    (hdbl : Function.Injective fun x : α => x + x) (B : Finset α)
    (f : B → V) (hf : PreservesSums B f) :
    let X := univ.image f
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      coefficient * Real.sqrt ((1 + (normalizedEnergy X) ^ 2 / 64) * X.card) ≤ S.card := by
  classical
  let X := univ.image f
  let η := normalizedEnergy X
  let H : ℝ := (1 + η ^ 2 / 64) * X.card
  change ∃ S ⊆ B, IsSidon (S : Set α) ∧ coefficient * Real.sqrt H ≤ S.card
  rcases X.eq_empty_or_nonempty with hx | hx
  · exact ⟨∅, empty_subset _, by simp [IsSidon], by simp [H, hx]⟩
  have hxpos : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hx.card_pos
  have hE : η * (X.card : ℝ) ^ 3 = X.addEnergy X := div_mul_cancel₀ _ (pow_ne_zero _ hxpos.ne')
  have hη : 0 < η := div_pos (Nat.cast_pos.mpr (Finset.addEnergy_self_pos_iff.mpr hx))
    (pow_pos hxpos 3)
  have hη₁ : η ≤ 1 := (div_le_one (pow_pos hxpos 3)).mpr (by exact_mod_cast energy_le_cube X)
  have hreal : (1 : ℝ) ≤ X.card := by exact_mod_cast hx.card_pos
  have hH : 1 ≤ H := by
    dsimp only [H]
    nlinarith only [hreal, mul_nonneg (sq_nonneg η) hxpos.le]
  obtain ⟨a, hsize, hcoeff⟩ := exists_dyadic_scale_of_one_le hH
  by_cases ha : a = 0
  · subst a
    obtain ⟨_, hy⟩ := hx
    obtain ⟨b, _, _⟩ := mem_image.mp hy
    refine ⟨{b.1}, singleton_subset_iff.mpr b.2, by simp [IsSidon], ?_⟩
    simp only [pow_zero, one_pow, div_one, one_mul] at hcoeff
    simp only [card_singleton, Nat.cast_one]
    linarith only [hcoeff, Real.exp_pos (-H)]
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a ha
  have hm : η * Fintype.card (F × F) ≤ 3 * (X.card : ℝ) := by
    rw [Fintype.card_prod, hF]
    push_cast
    rw [← sq]
    have hu := mul_le_mul_of_nonneg_right hη₁ (sq_nonneg ((2 : ℝ) ^ a))
    dsimp only [H] at hsize
    have he₂ : η ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hη.le hη₁ 2
    nlinarith only [hu, hsize, mul_le_mul_of_nonneg_right he₂ hxpos.le, hxpos]
  obtain ⟨L, hL⟩ := exists_projection_of_energy (W := F × F) X hx hη hE.le hm
  let g (b : B) := L (f b)
  have hg : PreservesSums B g := fun b c d e he =>
    by simpa only [g, ← map_add] using congrArg L (hf b c d e he)
  obtain ⟨S, hSB, hs, hcard⟩ := Erdos530BinaryCubic.exists_sidon_subset_of_plane_labels hdbl B g hg
  have himg : X.image L = univ.image g := image_image
  rw [himg, Fintype.card_prod, hF] at hL
  push_cast at hL
  rw [hF] at hcard
  have hc : ((univ.image g).card : ℝ) ≤ (2 : ℝ) ^ a * S.card := by exact_mod_cast hcard
  have hq : (0 : ℝ) < 2 ^ a := by positivity
  refine ⟨S, hSB, hs, hcoeff.trans ((mul_le_mul_iff_right₀ hq).mp ?_)⟩
  rw [← mul_assoc, ← sq]
  simpa only [H, sq, neg_div] using hL.trans hc

/-- A certified lower bound on the energy of distinct labels suffices to
extract the larger Sidon set inside the chosen real section. -/
theorem exists_sidon_subset_of_energy_lower_bound (C : Finset ℝ) (hne : C.Nonempty)
    (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f) {η : ℝ} (hη : 0 ≤ η)
    (hE : η * (C.card : ℝ) ^ 3 ≤ (univ.image f).addEnergy (univ.image f)) :
    ∃ S ⊆ C, IsSidon (S : Set ℝ) ∧
      coefficient * Real.sqrt ((1 + η ^ 2 / 64) * C.card) ≤ S.card := by
  let X := univ.image f
  have hX : X.card = C.card := (card_image_of_injective _ hi).trans (by simp)
  have he : η ≤ normalizedEnergy X := by
    rw [normalizedEnergy, hX]
    exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hne.card_pos) 3)).mpr hE
  obtain ⟨S, hSC, hs, hsize⟩ := exists_sidon_subset_of_label_energy
    (fun a b h => by linarith) C f hf
  change coefficient * Real.sqrt ((1 + (normalizedEnergy X) ^ 2 / 64) * X.card) ≤ _ at hsize
  rw [hX] at hsize
  refine ⟨S, hSC, hs, le_trans ?_ hsize⟩
  gcongr
  exact coefficient_pos.le

/-- Apply the bound to the distinct symbols computed on the actual restriction. -/
theorem exists_sidon_subset_of_binary_class_energy {α : Type*} [AddCommMonoid α]
    (hdbl : Function.Injective fun x : α => x + x) (B : Finset α) :
    let X := univ.image (symbol (ZMod 2) B)
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      coefficient * Real.sqrt ((1 + (normalizedEnergy X) ^ 2 / 64) * classCount (ZMod 2) B) ≤ S.card := by
  classical
  have : Finite (SymbolSpace (ZMod 2) B) := Module.finite_of_finite (ZMod 2)
  let : Fintype (SymbolSpace (ZMod 2) B) := Fintype.ofFinite _
  exact exists_sidon_subset_of_label_energy hdbl B (symbol (ZMod 2) B) (symbol_preservesSums _ _)

open scoped Pointwise in
omit [Fintype V] [Module (ZMod 2) V] in
/-- For an injective labelling the weighted-pair theorem's label energy is the
ordinary additive energy of the occupied label set. -/
theorem labelEnergy_eq_addEnergy (C : Finset ℝ) (f : C → V) (hi : Function.Injective f) :
    Erdos530WeightedPairs.labelEnergy C f = (univ.image f).addEnergy (univ.image f) := by
  classical
  let X := univ.image f
  let label (p : C × C) := f p.1 + f p.2
  have hs : univ.image label = X + X := by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_add, X, label, Prod.exists]
    aesop
  rw [Erdos530WeightedPairs.labelEnergy, Finset.addEnergy_eq_sum_sq']
  dsimp only
  rw [show (univ.image f) + (univ.image f) = univ.image label from hs.symm]
  apply sum_congr (by ext w; simp [label])
  intro w _
  apply congrArg (· ^ 2)
  apply card_bij (fun p _ => (f p.1, f p.2))
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _)⟩, hp⟩
  · intro p _ q _ he
    exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, he⟩ := mem_filter.mp hp
    obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_product.mp hab).1
    obtain ⟨d, _, rfl⟩ := mem_image.mp (mem_product.mp hab).2
    exact ⟨(c, d), by simpa only [mem_filter, mem_univ, true_and] using he, rfl⟩

/-- The intrinsic sextuple count can supply the energy parameter of a section. -/
theorem exists_sidon_subset_of_sextuple_count (C : Finset ℝ) (f : C → V)
    (hf : PreservesSums C f) (hi : Function.Injective f) :
    let e := ((Erdos530WeightedPairs.sextuples C).card : ℝ) / (C.card : ℝ) ^ 3
    ∃ S ⊆ C, IsSidon (S : Set ℝ) ∧ coefficient * Real.sqrt ((1 + e ^ 2 / 64) * C.card) ≤ S.card := by
  let X := univ.image f
  have hX : X.card = C.card := (card_image_of_injective _ hi).trans (by simp)
  have hcount := Erdos530WeightedPairs.card_sextuples_le_labelEnergy f hf
  rw [labelEnergy_eq_addEnergy C f hi] at hcount
  have he : ((Erdos530WeightedPairs.sextuples C).card : ℝ) / (C.card : ℝ) ^ 3 ≤ normalizedEnergy X := by
    rw [normalizedEnergy, hX]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)
  obtain ⟨S, hSC, hs, hsize⟩ := exists_sidon_subset_of_label_energy (fun a b h => by linarith) C f hf
  change coefficient * Real.sqrt ((1 + (normalizedEnergy X) ^ 2 / 64) * X.card) ≤ _ at hsize
  rw [hX] at hsize
  refine ⟨S, hSC, hs, le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) coefficient_pos.le) hsize⟩
  exact mul_le_mul_of_nonneg_right (add_le_add_right (by gcongr) 1) (Nat.cast_nonneg _)

/-- Label count multiplied by the energy factor in the squared extraction bound. -/
noncomputable def energyWeightedCard (X : Finset W) : ℝ :=
  (1 + (normalizedEnergy X) ^ 2 / 64) * X.card

/-- Pointwise comparison with the ambient Sidon maximum. The map and the
labels are chosen on the restriction, and the denominator can be zero. -/
theorem energyWeightedCard_div_card_le {A B : Finset ℝ} (hBA : B ⊆ A)
    (f : B → V) (hf : PreservesSums B f) :
    energyWeightedCard (univ.image f) / A.card ≤
      ((A.maxSidonSubsetCard : ℝ) / Real.sqrt A.card) ^ 2 / coefficient ^ 2 := by
  have hdbl : Function.Injective fun x : ℝ => x + x := fun _ _ he => by linarith
  obtain ⟨S, hSB, hsid, hc⟩ := exists_sidon_subset_of_label_energy hdbl B f hf
  have hS : S.card ≤ A.maxSidonSubsetCard :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (hSB.trans hBA), hsid⟩)
  have hn : 0 ≤ energyWeightedCard (univ.image f) := by unfold energyWeightedCard; positivity
  have hs := pow_le_pow_left₀ (mul_nonneg coefficient_pos.le (Real.sqrt_nonneg _))
    (hc.trans (Nat.cast_le.mpr hS)) 2
  change (coefficient * Real.sqrt (energyWeightedCard (univ.image f))) ^ 2 ≤ _ at hs
  rw [mul_pow, Real.sq_sqrt hn] at hs
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (sq_pos_of_pos coefficient_pos)).mpr hs)
    (Nat.cast_nonneg _)

open Filter
open scoped Topology

section Sequences

variable {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, Module (ZMod 2) (T n)]
  [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
  (A B : ℕ → Finset ℝ) (hBA : ∀ n, B n ⊆ A n)
  (f : ∀ n, B n → T n) (hf : ∀ n, PreservesSums (B n) (f n))

private theorem tendsto_squared_sidon_ratio
    (hs : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3)))) :
    Tendsto (fun n => (((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card) ^ 2 / coefficient ^ 2)
      atTop (𝓝 (4 / (27 * coefficient ^ 2))) := by
  have he : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  simpa only [he, div_div] using (hs.pow 2).div_const (coefficient ^ 2)

include hBA hf in
/-- The joint limsup cap holds for varying restriction and label space. -/
theorem limsup_energyWeightedCard_div_card_le
    (hs : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3)))) :
    limsup (fun n => energyWeightedCard (univ.image (f n)) / (A n).card) atTop ≤
      4 / (27 * coefficient ^ 2) := by
  have hlim := tendsto_squared_sidon_ratio A hs
  have hle := Eventually.of_forall (f := atTop)
    (fun n => energyWeightedCard_div_card_le (hBA n) (f n) (hf n))
  have hlow := isCoboundedUnder_le_of_le atTop (x := 0) (fun n =>
    show 0 ≤ energyWeightedCard (univ.image (f n)) / (A n).card by unfold energyWeightedCard; positivity)
  exact (limsup_le_limsup hle hlow hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

include hBA hf in
/-- Saturating the binary class-density cap forces the additive energy of
the chosen labels, divided by the cube of their size, to tend to zero. -/
theorem tendsto_normalizedEnergy_of_density_cap
    (hs : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3))))
    (hd : Tendsto (fun n => ((univ.image (f n)).card : ℝ) / (A n).card) atTop
      (𝓝 (4 / (27 * coefficient ^ 2)))) :
    Tendsto (fun n => normalizedEnergy (univ.image (f n))) atTop (𝓝 0) := by
  let D (n : ℕ) := ((univ.image (f n)).card : ℝ) / (A n).card
  let Wt (n : ℕ) := energyWeightedCard (univ.image (f n)) / (A n).card
  let e (n : ℕ) := normalizedEnergy (univ.image (f n))
  change Tendsto D atTop (𝓝 (4 / (27 * coefficient ^ 2))) at hd
  have he (n) : Wt n = (1 + (e n) ^ 2 / 64) * D n := by
    dsimp only [Wt, energyWeightedCard, e, D]
    ring
  have hle (n) : D n ≤ Wt n := by
    rw [he]
    have hn : 0 ≤ D n := by dsimp [D]; positivity
    nlinarith only [mul_nonneg (sq_nonneg (e n)) hn]
  have hw : Tendsto Wt atTop (𝓝 (4 / (27 * coefficient ^ 2))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hd (tendsto_squared_sidon_ratio A hs) hle
      (fun n => energyWeightedCard_div_card_le (hBA n) (f n) (hf n))
  have hcap : 0 < 4 / (27 * coefficient ^ 2) := by positivity [coefficient_pos]
  have hpos : ∀ᶠ n in atTop, 0 < D n := hd.eventually (eventually_gt_nhds hcap)
  have hratio : Tendsto (fun n => Wt n / D n) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_self hcap.ne'] using hw.div hd hcap.ne'
  have hsquare : Tendsto (fun n => (e n) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 64 * (Wt n / D n - 1)) atTop (𝓝 0) := by
      simpa using (hratio.sub_const 1).const_mul (64 : ℝ)
    apply hlim.congr'
    filter_upwards [hpos] with n hn
    rw [he, mul_div_cancel_right₀ _ hn.ne']
    ring
  have hn (n) : 0 ≤ e n := by dsimp [e, normalizedEnergy]; positivity
  simpa only [Real.sqrt_zero, Real.sqrt_sq (hn _)] using hsquare.sqrt

end Sequences

end ErdosSwarm.Erdos530BinaryEnergyProjection
