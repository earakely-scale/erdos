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

/-- A finite field `F` of order `q` and any cubic extension of it give a Sidon set
of size `q + 1` in the cyclic group of order `q² + q + 1` (Singer, 1938). -/
theorem exists_singer_sidon_of_finrank_three (F E : Type*) [Field F] [Field E]
    [Finite F] [Finite E] [Algebra F E] (hdeg : Module.finrank F E = 3) :
    let q := Nat.card F
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) := by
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
  refine ⟨univ.image point, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_option, Nat.card_eq_fintype_card]
  · intro x hx y hy z hz w hw h
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hz
    obtain ⟨d, _, rfl⟩ := mem_image.mp hw
    rcases hpair a c b d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- For every prime power `q`, Singer's construction gives a cyclic Sidon set of size
`q + 1` modulo `q^2 + q + 1`. -/
theorem exists_singer_sidon (q : ℕ) (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      S.card = q + 1 ∧ IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) := by
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  have hF : Nat.card F = p ^ r := GaloisField.card p r hr.ne'
  rw [← hF]
  exact exists_singer_sidon_of_finrank_three F
    (FiniteField.Extension F p 3) (FiniteField.finrank_extension F p 3)

example : ∃ S : Finset (ZMod 7), S.card = 3 ∧ IsSidon (S : Set (ZMod 7)) :=
  exists_singer_sidon 2 (by decide)

example : ∃ S : Finset (ZMod 21), S.card = 5 ∧ IsSidon (S : Set (ZMod 21)) :=
  exists_singer_sidon 4 (by decide)

end ErdosSwarm.Erdos30
