import ErdosSwarm.Erdos530RankMoments
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.GroupTheory.Index

/-!
# Affine projections into a finite target set

Choose a linear map and a translation independently and uniformly. Evaluation on
an affinely independent source set is uniform over all assignments of target values. An
affine basis therefore bounds the probability of landing in a prescribed set
for source sets of every rank. Summing by rank controls the binomial moments
of the number of source points received by the target set.

The October 2026 sidon-palomar construction uses a random linear map for
Sidon extraction. Its single-pair probability is the first rank count. Here
the independent translation also randomizes the value at one source point.
[October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794)
-/

namespace ErdosSwarm.Erdos530AffineMask

open Finset Erdos530RankMoments
open scoped BigOperators Classical

variable (F : Type*) {V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

private def evaluation (T : Finset V) :
    ((V →ₗ[F] W) × W) →+ (T → W) where
  toFun a x := a.1 x + a.2
  map_zero' := by
    ext
    simp
  map_add' a b := by
    ext x
    change (a.1 x + b.1 x) + (a.2 + b.2) = (a.1 x + a.2) + (b.1 x + b.2)
    abel

variable [DecidableEq W] [Fintype W] [Fintype (V →ₗ[F] W)]

/-- Probability that all points of `T` land in `B` under a uniform affine map. -/
noncomputable def maskProbability (T : Finset V) (B : Finset W) : ℝ :=
  ((univ.filter fun a : (V →ₗ[F] W) × W => ∀ x ∈ T, a.1 x + a.2 ∈ B).card : ℝ) /
    Fintype.card ((V →ₗ[F] W) × W)

variable {F}

private theorem card_zero_evaluation {T : Finset V} (hT : T.Nonempty) :
    (univ.filter fun a => evaluation (W := W) F T a = 0).card =
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card := by
  obtain ⟨x, hx⟩ := hT
  have hmono (L : V →ₗ[F] W) : (T.image L).card = 1 ↔ ∀ t ∈ T, L t = L x := by
    constructor
    · intro h t ht
      exact card_le_one_iff.mp h.le (mem_image_of_mem L ht) (mem_image_of_mem L hx)
    · intro h
      rw [T.image_congr h, image_const ⟨x, hx⟩, card_singleton]
  have hzero (a : (V →ₗ[F] W) × W) : evaluation F T a = 0 ↔ ∀ t ∈ T, a.1 t + a.2 = 0 := by
    simp only [funext_iff, evaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      Subtype.forall]
  refine card_bij' (fun a _ => a.1) (fun L _ => (L, -L x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, (hmono a.1).2 ?_⟩
    have h := (hzero a).1 (mem_filter.mp ha).2
    exact fun t ht => add_right_cancel ((h t ht).trans (h x hx).symm)
  · intro L hL
    refine mem_filter.mpr ⟨mem_univ _, (hzero (L, -L x)).2 ?_⟩
    intro t ht
    simp [(hmono L).1 (mem_filter.mp hL).2 t ht]
  · intro a ha
    have h := (hzero a).1 (mem_filter.mp ha).2 x hx
    exact Prod.ext rfl (eq_neg_of_add_eq_zero_right h).symm

private theorem pow_mul_card_zero {T : Finset V} (hT : T.Nonempty) :
    Fintype.card W ^ (affineRank F T + 1) *
        (univ.filter fun a => evaluation (W := W) F T a = 0).card =
      Fintype.card ((V →ₗ[F] W) × W) := by
  rw [card_zero_evaluation hT, Fintype.card_prod, pow_succ, mul_right_comm,
    pow_mul_card_colliding_maps F W hT]

/-- For a single prescribed target value, the rank bound is exact for every
nonempty source, including affinely dependent sets. -/
theorem maskProbability_singleton {T : Finset V} (hT : T.Nonempty) (w : W) :
    maskProbability F T {w} = 1 / (Fintype.card W : ℝ) ^ (affineRank F T + 1) := by
  let e := evaluation (W := W) F T
  let g : T → W := fun _ => w
  have hg : g ∈ Set.range e := ⟨(0, w), by ext x; change 0 + w = w; simp⟩
  have hf := AddMonoidHom.card_fiber_eq_of_mem_range e hg (y := 0) ⟨0, e.map_zero⟩
  have hevent : (univ.filter fun a : (V →ₗ[F] W) × W => ∀ t ∈ T, a.1 t + a.2 ∈ ({w} : Finset W)) =
      univ.filter fun a => e a = g := by
    apply filter_congr
    intro a _
    simp [e, evaluation, g, funext_iff, Subtype.forall]
  rw [maskProbability, hevent, hf, div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), one_mul, mul_comm]
  exact_mod_cast pow_mul_card_zero (F := F) (W := W) hT

/-- At full affine rank every assignment of values has the same number of preimages. -/
theorem card_affine_assignment {T : Finset V} (hT : T.card = affineRank F T + 1) (g : T → W) :
    Fintype.card W ^ T.card *
      (univ.filter fun a : (V →ₗ[F] W) × W => ∀ x : T, a.1 x + a.2 = g x).card =
        Fintype.card ((V →ₗ[F] W) × W) := by
  let e := evaluation (W := W) F T
  have hz := pow_mul_card_zero (W := W) (F := F) (T := T) (card_pos.mp (by omega))
  rw [← hT] at hz
  have hsurj : Function.Surjective e := by
    apply AddMonoidHom.surjective_of_card_ker_le_div
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype]
    apply (Nat.le_div_iff_mul_le (pow_pos Fintype.card_pos _)).2
    simpa only [AddMonoidHom.mem_ker, e, mul_comm] using hz.le
  have hf := AddMonoidHom.card_fiber_eq_of_mem_range e (hsurj g) (hsurj 0)
  have hcard : (univ.filter fun a : (V →ₗ[F] W) × W => ∀ x : T, a.1 x + a.2 = g x).card =
      (univ.filter fun a => e a = g).card := by
    apply congrArg card
    exact filter_congr fun a _ => (funext_iff ..).symm
  rw [hcard, hf]
  exact hz

/-- If the source points are affinely independent, their affine images hit the
target set with the usual product probability. -/
theorem maskProbability_eq_pow {T : Finset V} (hT : T.card = affineRank F T + 1) (B : Finset W) :
    maskProbability F T B = ((B.card : ℝ) / Fintype.card W) ^ T.card := by
  let e := evaluation (W := W) F T
  let labels := Fintype.piFinset fun _ : T => B
  have hlabels : labels.card = B.card ^ T.card := by simp [labels]
  have hin : (univ.filter fun a : (V →ₗ[F] W) × W => ∀ x ∈ T, a.1 x + a.2 ∈ B) =
      univ.filter fun a => e a ∈ labels := by
    apply filter_congr
    intro a _
    simp [labels, Fintype.mem_piFinset, e, evaluation, Subtype.forall]
  have hcount : Fintype.card W ^ T.card *
      (univ.filter fun a => e a ∈ labels).card =
        B.card ^ T.card * Fintype.card ((V →ₗ[F] W) × W) := by
    rw [← sum_card_fiberwise_eq_card_filter univ labels e, mul_sum, ← hlabels, ← Nat.nsmul_eq_mul,
      ← sum_const]
    apply sum_congr rfl
    intro g _
    simpa only [e, funext_iff, evaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      card_affine_assignment hT g
  unfold maskProbability
  rw [hin, div_pow, div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  exact_mod_cast (by simpa only [mul_comm] using hcount)

/-- Asking the map to send a larger source set into the mask can only decrease
the probability. -/
theorem maskProbability_anti {S T : Finset V} (hST : S ⊆ T) (B : Finset W) :
    maskProbability F T B ≤ maskProbability F S B := by
  unfold maskProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp ha).2 x (hST hx)⟩

/-- Containment of the source requires all points of an affine basis to land in the mask. -/
theorem maskProbability_le_rank_pow {T : Finset V} (hT : T.Nonempty) (B : Finset W) :
    maskProbability F T B ≤ ((B.card : ℝ) / Fintype.card W) ^ (affineRank F T + 1) := by
  obtain ⟨s, hs, hspan, hind⟩ := exists_affineIndependent F V (T : Set V)
  let U := (T.finite_toSet.subset hs).toFinset
  have hU : (U : Set V) = s := Set.Finite.coe_toFinset _
  have hsub : U ⊆ T := by rwa [← coe_subset, hU]
  have hsne : s.Nonempty := (affineSpan_nonempty F).mp
    (hspan.symm ▸ (coe_nonempty.mpr hT).affineSpan F)
  let : Fintype s := (T.finite_toSet.subset hs).fintype
  let : Nonempty s := hsne.to_subtype
  have hrank : affineRank F U = affineRank F T := by
    unfold affineRank
    rw [hU, ← direction_affineSpan, hspan, direction_affineSpan]
  have hsize := hind.finrank_vectorSpan_add_one
  rw [Subtype.range_coe] at hsize
  have hcard : U.card = affineRank F U + 1 := by
    calc
      U.card = Fintype.card s := by rw [← Set.ncard_coe_finset, hU, Set.fintypeCard_eq_ncard]
      _ = affineRank F U + 1 := by rw [← hsize, affineRank, hU]
  exact (maskProbability_anti (F := F) hsub B).trans_eq
    ((maskProbability_eq_pow hcard B).trans (by rw [hcard, hrank]))

/-- Count source points, including distinct points receiving the same affine image. -/
def hitCount (X : Finset V) (B : Finset W) (a : (V →ₗ[F] W) × W) : ℕ :=
  (X.filter fun x => a.1 x + a.2 ∈ B).card

/-- Count the unordered source subsets in a mask, then average over all affine maps. -/
theorem expect_choose_hitCount (X : Finset V) (B : Finset W) (j : ℕ) :
    (𝔼 a : (V →ₗ[F] W) × W, ((hitCount X B a).choose j : ℝ)) =
      ∑ T ∈ X.powersetCard j, maskProbability F T B := by
  have per (a : (V →ₗ[F] W) × W) : ((hitCount X B a).choose j : ℝ) =
      ∑ T ∈ X.powersetCard j, if ∀ t ∈ T, a.1 t + a.2 ∈ B then (1 : ℝ) else 0 := by
    let Y := X.filter fun x => a.1 x + a.2 ∈ B
    have sets : Y.powersetCard j =
        (X.powersetCard j).filter (fun T => ∀ t ∈ T, a.1 t + a.2 ∈ B) := by
      ext T
      simp only [mem_powersetCard, mem_filter, Y]
      constructor
      · rintro ⟨h, hj⟩
        exact ⟨⟨fun t ht => (mem_filter.mp (h ht)).1, hj⟩, fun t ht => (mem_filter.mp (h ht)).2⟩
      · rintro ⟨⟨h, hj⟩, hm⟩
        exact ⟨fun t ht => mem_filter.mpr ⟨h ht, hm t ht⟩, hj⟩
    change (Y.card.choose j : ℝ) = _
    rw [← card_powersetCard, sets, sum_boole]
  simp_rw [per, expect_sum_comm, Fintype.expect_eq_sum_div_card, sum_boole, maskProbability]

/-- The error in the binomial moment comes entirely from subsets of deficient
affine rank. The bound holds for arbitrary finite target sets and source sets. -/
theorem abs_expect_choose_hitCount_sub_le (X : Finset V) (B : Finset W) {j : ℕ} (hj : 0 < j) :
    let s := (B.card : ℝ) / Fintype.card W
    |(𝔼 a : (V →ₗ[F] W) × W, ((hitCount X B a).choose j : ℝ)) - X.card.choose j * s ^ j| ≤
      ∑ d ∈ range (j - 1), (rankCount F X j d : ℝ) * s ^ (d + 1) := by
  let s := (B.card : ℝ) / Fintype.card W
  change |_ - _ * s ^ j| ≤ _
  let error (d : ℕ) := if d + 1 < j then s ^ (d + 1) else 0
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs1 : s ≤ 1 := (div_le_one (by exact_mod_cast Fintype.card_pos (α := W))).2
    (by exact_mod_cast B.card_le_univ)
  have bound (T : Finset V) (hT : T ∈ X.powersetCard j) :
      |maskProbability F T B - s ^ j| ≤ error (affineRank F T) := by
    have hsize := (mem_powersetCard.mp hT).2
    have hne := card_pos.mp (hsize.symm ▸ hj)
    have hlt := affineRank_lt_card F hne
    by_cases hd : affineRank F T + 1 < j
    · rw [show error (affineRank F T) = s ^ (affineRank F T + 1) by simp [error, hd], abs_le]
      have hP : 0 ≤ maskProbability F T B := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hbase : s ^ j ≤ s ^ (affineRank F T + 1) := pow_le_pow_of_le_one hs hs1 hd.le
      have hupper : maskProbability F T B ≤ s ^ (affineRank F T + 1) :=
        maskProbability_le_rank_pow hne B
      constructor <;> linarith [pow_nonneg hs j]
    · have heq : T.card = affineRank F T + 1 := by omega
      simp [error, hd, maskProbability_eq_pow heq B, hsize, s]
  rw [expect_choose_hitCount]
  calc
    _ = |∑ T ∈ X.powersetCard j, (maskProbability F T B - s ^ j)| := by
      simp [sum_sub_distrib]
    _ ≤ ∑ T ∈ X.powersetCard j, error (affineRank F T) :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum bound)
    _ = ∑ d ∈ range j, (rankCount F X j d : ℝ) * error d :=
      (sum_rankCount_mul F X hj error).symm
    _ = ∑ d ∈ range (j - 1), (rankCount F X j d : ℝ) * s ^ (d + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [sum_range_succ]
      simp only [error, lt_self_iff_false, if_false, mul_zero, add_zero, Nat.succ_sub_one]
      apply sum_congr rfl
      intro d hd
      simp [mem_range.mp hd]

/-- The expected number of hits is the source size times the target density. -/
theorem expect_hitCount (X : Finset V) (B : Finset W) :
    (𝔼 a : (V →ₗ[F] W) × W, (hitCount X B a : ℝ)) =
      X.card * ((B.card : ℝ) / Fintype.card W) := by
  simpa [sub_eq_zero] using abs_expect_choose_hitCount_sub_le (F := F) X B (j := 1) (by decide)

/-- Each unordered pair of distinct source points hits the target with probability
equal to the square of its density. -/
theorem expect_choose_two_hitCount (X : Finset V) (B : Finset W) :
    (𝔼 a : (V →ₗ[F] W) × W, ((hitCount X B a).choose 2 : ℝ)) =
      X.card.choose 2 * ((B.card : ℝ) / Fintype.card W) ^ 2 := by
  simpa [sub_eq_zero, rankCount_zero_of_one_lt F X (show 1 < 2 by decide)] using
    abs_expect_choose_hitCount_sub_le (F := F) X B (j := 2) (by decide)

end ErdosSwarm.Erdos530AffineMask
