import ErdosSwarm.Erdos30AffineCover
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Singer's cyclic Sidon construction

For a cubic extension of a finite field of order `q`, the quotient of the two unit
groups is cyclic of order `q² + q + 1`. The projective line spanned by `1` and a
primitive element supplies `q + 1` Sidon points. We represent its points by the
monic polynomials `1` and `X - a` and compare their products before evaluation.

Taking the cubic extension of the field with `q` elements gives the construction for
every prime power `q`. This is Singer's 1938 construction, also used in the Singer
covering lemma of Bailleul and Riblet (arXiv:2605.03181).

We also prove a lower bound for a family of translates that misses exactly
one residue. Take one covering line as the line at infinity. In the resulting
affine plane, every point except one lies on one of the remaining lines,
so the punctured affine plane bound gives at least `2 * (q - 1)` more lines.
This is a finite step toward a lower bound in Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Polynomial Finset

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private noncomputable def lineFactor : Option F → F[X]
  | none => 1
  | some a => X - C a

private theorem lineFactor_monic (a : Option F) : (lineFactor a).Monic := by
  cases a with
  | none => exact monic_one
  | some a => exact monic_X_sub_C a

private theorem lineFactor_degree (a : Option F) : (lineFactor a).natDegree ≤ 1 := by
  cases a <;> simp [lineFactor]

/-- The roots of a product recover its two labels, with `none` filling unused slots. -/
private theorem lineFactor_pair {a b c d : Option F}
    (h : lineFactor a * lineFactor b = lineFactor c * lineFactor d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hr := congrArg Polynomial.roots h
  rw [roots_mul ((lineFactor_monic a).mul (lineFactor_monic b)).ne_zero,
    roots_mul ((lineFactor_monic c).mul (lineFactor_monic d)).ne_zero] at hr
  have hc := congrArg Multiset.card hr
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [lineFactor, Multiset.singleton_add, Multiset.cons_eq_cons] at hc hr ⊢ <;> grind

private theorem lineFactor_eval_ne_zero (B : PowerBasis F E) (hB : B.dim = 3)
    (a : Option F) : aeval B.gen (lineFactor a) ≠ 0 := by
  intro h
  have := B.dim_le_natDegree_of_root (lineFactor_monic a).ne_zero h
  have := lineFactor_degree a
  omega

/-- Proportional products in the extension already agree as monic polynomials. -/
private theorem lineFactor_pair_of_eval (B : PowerBasis F E) (hB : B.dim = 3)
    (a b c d : Option F) (r : F)
    (he : aeval B.gen (lineFactor a * lineFactor b) =
      algebraMap F E r * aeval B.gen (lineFactor c * lineFactor d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let P := lineFactor a * lineFactor b
  let Q := lineFactor c * lineFactor d
  have hroot : aeval B.gen (P - C r * Q) = 0 := by
    simpa only [map_sub, map_mul, aeval_C, sub_eq_zero, P, Q] using he
  have hpq : P = C r * Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hl := B.dim_le_natDegree_of_root hn hroot
    have upper (i j : Option F) : (lineFactor i * lineFactor j).natDegree ≤ 2 :=
      natDegree_mul_le.trans (Nat.add_le_add (lineFactor_degree i) (lineFactor_degree j))
    have hu : (P - C r * Q).natDegree ≤ 2 :=
      (natDegree_sub_le ..).trans (max_le (upper a b) ((natDegree_C_mul_le r Q).trans (upper c d)))
    omega
  have hP : P.Monic := (lineFactor_monic a).mul (lineFactor_monic b)
  have hQ : Q.Monic := (lineFactor_monic c).mul (lineFactor_monic d)
  have hr := congrArg Polynomial.leadingCoeff hpq
  rw [hP.leadingCoeff, hQ.leadingCoeff_C_mul] at hr
  exact lineFactor_pair (by simpa only [← hr, C_1, one_mul] using hpq)

/-- The quotient of the two unit groups has order `q² + q + 1`. -/
private theorem cubic_units_quotient_card [Finite F] [Finite E]
    (hdeg : Module.finrank F E = 3) :
    let f := Units.map (algebraMap F E).toMonoidHom
    Nat.card (Eˣ ⧸ f.range) = Nat.card F ^ 2 + Nat.card F + 1 := by
  intro f
  have hi : Function.Injective f := Units.map_injective (algebraMap F E).injective
  have hf : Nat.card f.range = Nat.card Fˣ := (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
  have hc := f.range.card_eq_card_quotient_mul_card_subgroup
  rw [hf, Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E),
    hdeg] at hc
  have hq := Finite.one_lt_card (α := F)
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq)
  rw [← hc]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card F ≠ 0 by omega)
  rw [hn, Nat.succ_sub_one]
  apply Nat.sub_eq_of_eq_add
  simp only [Nat.succ_eq_add_one]
  ring

/-- Work in the affine chart obtained by deleting one of the covering lines.
The two directions are the first two vectors of the basis, and the last
coordinate is constant and nonzero throughout this chart. -/
private theorem chart_cover_bound [Fintype F] {m : ℕ} [Nontrivial (ZMod m)]
    (B : Module.Basis (Fin 3) F E) (p : Eˣ → ZMod m)
    (surj : Function.Surjective p) (mul : ∀ a b, p (a * b) = p a + p b)
    (eq : ∀ a b, p a = p b ↔ ∃ r : F, (a : E) = r • (b : E))
    (S : Finset (ZMod m)) (line : ∀ a, p a ∈ S ↔ B.coord 2 (a : E) = 0)
    (T : Finset (ZMod m)) (z : ZMod m)
    (hz : ∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) :
    2 * Fintype.card F ≤ T.card + 1 := by
  classical
  have hit (x : ZMod m) (hx : x ≠ z) : ∃ t ∈ T, x + t ∈ S := by
    by_contra! h
    exact hx ((hz x).mp h)
  obtain ⟨x, hx⟩ := exists_ne z
  obtain ⟨t₀, ht₀, -⟩ := hit x hx
  obtain ⟨v, hv⟩ := surj (z + t₀)
  have hv₂ : B.coord 2 (v : E) ≠ 0 := by
    rw [Ne, ← line, hv]
    exact (hz z).mpr rfl t₀ ht₀
  choose u hu using fun t : ZMod m => surj (t - t₀)
  let L (t : ZMod m) := (B.coord 2).comp (LinearMap.mulLeft F (u t : E))
  have hL (t : ZMod m) (w : Eˣ) : p w - t₀ + t ∈ S ↔ L t w = 0 := by
    rw [show p w - t₀ + t = p (u t * w) by rw [mul, hu]; abel, line]
    rfl
  have hne (t) (ht : t ∈ T.erase t₀) : L t v ≠ 0 := by
    rw [Ne, ← hL, hv, add_sub_cancel_right]
    exact (hz z).mpr rfl t (mem_of_mem_erase ht)
  have he := affine_cover_card_le (T.erase t₀) (fun t => L t (B 0))
      (fun t => L t (B 1)) (fun t => L t v) hne
  suffices h : 2 * (Fintype.card F - 1) ≤ (T.erase t₀).card by
    rw [card_erase_of_mem ht₀] at h
    have := card_pos.mpr (show T.Nonempty from ⟨t₀, ht₀⟩)
    omega
  apply he
  intro a b hab
  let W : E := a • B 0 + b • B 1 + (v : E)
  have hw₂ : B.coord 2 W = B.coord 2 (v : E) := by
    simp [W, Module.Basis.coord_apply]
  have hw : W ≠ 0 := by
    intro h
    exact hv₂ (hw₂.symm.trans (by rw [h, map_zero]))
  let w := Units.mk0 W hw
  have hneq : p w - t₀ ≠ z := by
    intro h
    obtain ⟨r, hr⟩ := (eq w v).mp ((sub_eq_iff_eq_add.mp h).trans hv.symm)
    change W = r • (v : E) at hr
    have hr' : r = 1 := by
      rw [hr, map_smul, smul_eq_mul] at hw₂
      exact mul_right_cancel₀ hv₂ (hw₂.trans (one_mul _).symm)
    rw [hr', one_smul] at hr
    have hzero : a • B 0 + b • B 1 = 0 := add_right_cancel (hr.trans (zero_add _).symm)
    have ha := congrArg (B.coord 0) hzero
    have hb := congrArg (B.coord 1) hzero
    simp [Module.Basis.coord_apply] at ha hb
    exact hab.elim (fun h => h ha) (fun h => h hb)
  obtain ⟨t, ht, htw⟩ := hit _ hneq
  have hdiff : t ≠ t₀ := by
    rintro rfl
    rw [sub_add_cancel, line] at htw
    exact hv₂ (hw₂.symm.trans htw)
  refine ⟨t, mem_erase.mpr ⟨hdiff, ht⟩, ?_⟩
  have h := (hL t w).mp htw
  change L t W = 0 at h
  simpa only [W, map_add, map_smul, smul_eq_mul, mul_comm a, mul_comm b] using h

/-- The monic representatives used in Singer's construction give all projective
points in the kernel of the coefficient of the quadratic term. -/
private theorem singer_line_iff {m : ℕ} (B : PowerBasis F E) (hB : B.dim = 3)
    (p : Eˣ → ZMod m)
    (eq : ∀ a b, p a = p b ↔ ∃ r : F, (a : E) = r • (b : E))
    (u : Option F → Eˣ) (hu : ∀ a, (u a : E) = aeval B.gen (lineFactor a))
    [Fintype F] (w : Eˣ) :
    p w ∈ univ.image (fun a => p (u a)) ↔
      (B.basis.reindex (finCongr hB)).coord 2 (w : E) = 0 := by
  let D := B.basis.reindex (finCongr hB)
  have d0 : D 0 = 1 := by
    unfold D
    rw [Module.Basis.reindex_apply, B.basis_eq_pow]
    exact pow_zero _
  have d1 : D 1 = B.gen := by
    unfold D
    rw [Module.Basis.reindex_apply, B.basis_eq_pow]
    exact pow_one _
  have un : (u none : E) = D 0 := by simp [hu, lineFactor, d0]
  have us (a : F) : (u (some a) : E) = D 1 - a • D 0 := by
    simp [hu, lineFactor, d0, d1, Algebra.smul_def]
  change _ ↔ D.coord 2 (w : E) = 0
  constructor
  · intro hw
    obtain ⟨a, -, ha⟩ := mem_image.mp hw
    obtain ⟨r, hr⟩ := (eq w (u a)).mp ha.symm
    rw [hr, map_smul]
    cases a with
    | none => simp [un, Module.Basis.coord_apply]
    | some a => simp [us, Module.Basis.coord_apply]
  · intro hw
    rw [Module.Basis.coord_apply] at hw
    have h := D.sum_repr (w : E)
    rw [Fin.sum_univ_three, hw, zero_smul, add_zero] at h
    let x := D.repr (w : E) 0
    let y := D.repr (w : E) 1
    change x • D 0 + y • D 1 = (w : E) at h
    by_cases hy : y = 0
    · refine mem_image.mpr ⟨none, mem_univ _, ((eq w (u none)).mpr ⟨x, ?_⟩).symm⟩
      rw [un, ← h, hy, zero_smul, add_zero]
    · refine mem_image.mpr ⟨some (-(x / y)), mem_univ _,
        ((eq w (u _)).mpr ⟨y, ?_⟩).symm⟩
      rw [us, smul_sub, smul_smul, mul_neg, mul_div_cancel₀ _ hy, neg_smul, sub_neg_eq_add,
        add_comm, h]

/-- A Singer set with the one-point omission bound, in a cubic extension. -/
theorem exists_singer_sidon_cover_of_finrank_three (F E : Type*) [Field F] [Field E]
    [Finite F] [Finite E] [Algebra F E] (hdeg : Module.finrank F E = 3) :
    let q := Nat.card F
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) ∧
      ∀ (T : Finset (ZMod (q ^ 2 + q + 1))) (z : ZMod (q ^ 2 + q + 1)),
        (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2 * q ≤ T.card + 1 := by
  classical
  dsimp only
  let := Fintype.ofFinite F
  let B := Field.powerBasisOfFiniteOfSeparable F E
  have hB : B.dim = 3 := B.finrank.symm.trans hdeg
  let u (a : Option F) := Units.mk0 (aeval B.gen (lineFactor a)) (lineFactor_eval_ne_zero B hB a)
  let f := Units.map (algebraMap F E).toMonoidHom
  let G := Eˣ ⧸ f.range
  have hcyc : IsCyclic G := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective f.range)
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.mpr hcyc)).symm.trans
    (ZMod.ringEquivCongr (cubic_units_quotient_card hdeg)).toAddEquiv
  let point (a : Option F) := e (Additive.ofMul (QuotientGroup.mk (s := f.range) (u a)))
  have hpair (a b c d) (h : point a + point b = point c + point d) :
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    unfold point at h
    rw [← e.map_add, ← e.map_add, e.injective.eq_iff] at h
    change (u a : G) * (u b : G) = (u c : G) * (u d : G) at h
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem] at h
    obtain ⟨r, hr⟩ := h
    have he : f r * (u c * u d) = u a * u b := by rw [hr, div_mul_cancel]
    apply lineFactor_pair_of_eval B hB a b c d (r : F)
    simp only [map_mul]
    exact congrArg Units.val he.symm
  have hinj : Function.Injective point := by
    intro a b h
    rcases hpair a a b b (by rw [h]) with h | h <;> exact h.1
  refine ⟨univ.image point, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_option, Nat.card_eq_fintype_card]
  · intro x hx y hy z hz w hw h
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hz
    obtain ⟨d, _, rfl⟩ := mem_image.mp hw
    rcases hpair a c b d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro T z hz
    let p (w : Eˣ) := e (Additive.ofMul (QuotientGroup.mk (s := f.range) w))
    have surj : Function.Surjective p := by
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective f.range y.toMul
      exact ⟨w, congrArg e (congrArg Additive.ofMul hw)⟩
    have mul (a b : Eˣ) : p (a * b) = p a + p b := by
      unfold p
      rw [QuotientGroup.mk_mul]
      exact e.map_add _ _
    have eq (a b : Eˣ) : p a = p b ↔ ∃ r : F, (a : E) = r • (b : E) := by
      unfold p
      rw [e.injective.eq_iff]
      change (a : G) = (b : G) ↔ _
      rw [QuotientGroup.eq_iff_div_mem]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [Algebra.smul_def]
        have he : a = f r * b := by rw [hr, div_mul_cancel]
        exact congrArg Units.val he
      · rintro ⟨r, hr⟩
        have hn : r ≠ 0 := fun h => a.ne_zero (by rw [hr, h, zero_smul])
        refine ⟨Units.mk0 r hn, ?_⟩
        refine mul_right_cancel (show _ * b = _ * b from ?_)
        rw [div_mul_cancel]
        apply Units.ext
        rw [Algebra.smul_def] at hr
        exact hr.symm
    have hq := Finite.one_lt_card (α := F)
    have : Fact (1 < Nat.card F ^ 2 + Nat.card F + 1) := ⟨by omega⟩
    have bound := chart_cover_bound (B.basis.reindex (finCongr hB)) p surj mul eq
      (univ.image point) (singer_line_iff B hB p eq u (fun _ => rfl)) T z hz
    simpa only [Nat.card_eq_fintype_card] using bound

/-- A finite field `F` of order `q` and any cubic extension of it give a Sidon set
of size `q + 1` in the cyclic group of order `q² + q + 1` (Singer, 1938). -/
theorem exists_singer_sidon_of_finrank_three (F E : Type*) [Field F] [Field E]
    [Finite F] [Finite E] [Algebra F E] (hdeg : Module.finrank F E = 3) :
    let q := Nat.card F
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) := by
  obtain ⟨S, hc, hs, -⟩ := exists_singer_sidon_cover_of_finrank_three F E hdeg
  exact ⟨S, hc, hs⟩

/-- If translates of this Singer set cover all residues except one, there
must be at least `2*q - 1` translates. -/
theorem exists_singer_sidon_cover (q : ℕ) (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) ∧
      ∀ (T : Finset (ZMod (q ^ 2 + q + 1))) (z : ZMod (q ^ 2 + q + 1)),
        (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2 * q ≤ T.card + 1 := by
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  have hF : Nat.card F = p ^ r := GaloisField.card p r hr.ne'
  rw [← hF]
  exact exists_singer_sidon_cover_of_finrank_three F
    (FiniteField.Extension F p 3) (FiniteField.finrank_extension F p 3)

/-- For every prime power `q`, Singer's construction gives a cyclic Sidon set of size
`q + 1` modulo `q^2 + q + 1`. -/
theorem exists_singer_sidon (q : ℕ) (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) := by
  obtain ⟨S, hc, hs, -⟩ := exists_singer_sidon_cover q hq
  exact ⟨S, hc, hs⟩

example : ∃ S : Finset (ZMod 7), S.card = 3 ∧ IsSidon (S : Set (ZMod 7)) :=
  exists_singer_sidon 2 (by decide)

example : ∃ S : Finset (ZMod 21), S.card = 5 ∧ IsSidon (S : Set (ZMod 21)) :=
  exists_singer_sidon 4 (by decide)

end ErdosSwarm.Erdos30
