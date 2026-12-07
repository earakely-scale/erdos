import FormalConjectures.ErdosProblems.«670»
import ErdosSwarm.Erdos670Separated

/-!
# Erdős #670: separated distances force diameter at least `C(n, 2)`

The textbook statement `Erdos670.erdos_670.variants.choose_two` of Formal Conjectures
(`FormalConjectures/ErdosProblems/670.lean`): if a set `A` of `n ≠ 2` points has *separated
distances* (any two distinct unordered pairs of distinct points have distances at least `1`
apart), then its diameter is at least `C(n, 2)`.

We prove it in any metric space (`choose_two_le_diam`) and specialize to `ℝ^d`
(`choose_two_le_diam_euclidean`), following the proof in the FC docstring:

* `n ≤ 1`: `C(n, 2) = 0 ≤ diam A`.
* `n ≥ 3`, step 1 (`one_le_dist_of_separated`): for distinct `a, b ∈ A` take a third point
  `c ∈ A`. The pairs `{a, c}` and `{b, c}` differ, so
  `1 ≤ |dist a c - dist b c| ≤ dist a b`.
* Step 2: the distance map on the unordered pairs of distinct points of `A` is injective (equal
  distances of distinct pairs would contradict separation), so the set `D` of distances has
  `C(n, 2)` elements, each at least `1` (step 1) and pairwise at least `1` apart.
* Step 3: the starter `ErdosSwarm.Erdos670.card_le_max'_of_separated` gives
  `C(n, 2) ≤ max' D`, and `max' D` is the distance of two points of `A`, hence at most `diam A`.
-/

namespace ErdosSwarm.Erdos670

open Finset

variable {X : Type*} [MetricSpace X]

/-- The distance of an unordered pair. -/
noncomputable def pairDist : Sym2 X → ℝ :=
  Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩

@[simp] lemma pairDist_mk (a b : X) : pairDist s(a, b) = dist a b := rfl

/-- Step 1: in a set of at least three points with separated distances, every two distinct
points are at distance at least `1`. -/
theorem one_le_dist_of_separated {A : Finset X} (hA : _root_.Erdos670.HasSeparatedDistances A)
    (h3 : 3 ≤ A.card) {a b : X} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : 1 ≤ dist a b := by
  classical
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have hsub : A ⊆ {a, b} := by
      intro c hc
      by_cases hca : c = a
      · simp [hca]
      · simp [h c hc hca]
    have h1 := card_le_card hsub
    have h2 : ({a, b} : Finset X).card ≤ 2 := card_le_two
    omega
  have hs : s(a, c) ≠ s(b, c) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hca h1.symm
  have key := hA a ha c hc b hb c hc (Ne.symm hca) (Ne.symm hcb) hs
  linarith [abs_dist_sub_le a b c]

omit [MetricSpace X] in
/-- The unordered pairs of distinct points of `A`. -/
private lemma mem_pairs [DecidableEq X] {A : Finset X} {z : Sym2 X} :
    z ∈ A.offDiag.image Sym2.mk.uncurry ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ z = s(a, b) := by
  simp only [mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

/-- Erdős #670, the trivial lower bound in any metric space: a set of `n ≠ 2` points with
separated distances has diameter at least `C(n, 2)`. -/
theorem choose_two_le_diam (A : Finset X) (hA : _root_.Erdos670.HasSeparatedDistances A)
    (hn : A.card ≠ 2) : (A.card.choose 2 : ℝ) ≤ Metric.diam (A : Set X) := by
  classical
  rcases Nat.lt_or_ge A.card 3 with hlt | h3
  · have h0 : A.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, Nat.cast_zero]
    exact Metric.diam_nonneg
  set P := A.offDiag.image Sym2.mk.uncurry with hP
  set D := P.image pairDist with hD
  -- Distinct pairs have distinct distances.
  have hinj : Set.InjOn pairDist (P : Set (Sym2 X)) := by
    intro z hz w hw hzw
    rw [mem_coe, mem_pairs] at hz hw
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hz
    obtain ⟨c, hc, e, he, hce, rfl⟩ := hw
    by_contra hne
    have key := hA a ha b hb c hc e he hab hce hne
    simp only [pairDist_mk] at hzw
    rw [hzw, sub_self, abs_zero] at key
    linarith
  have hcardD : D.card = A.card.choose 2 := by
    rw [hD, card_image_of_injOn hinj, hP, Sym2.card_image_offDiag]
  -- Every distance in `D` is the distance of two distinct points of `A`.
  have hmemD : ∀ x ∈ D, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = dist a b := by
    intro x hx
    rw [hD, mem_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_pairs] at hz
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hz
    exact ⟨a, ha, b, hb, hab, rfl⟩
  have hDne : D.Nonempty := by
    rw [← card_pos, hcardD]
    exact Nat.choose_pos (by omega)
  have h1 : ∀ x ∈ D, 1 ≤ x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hmemD x hx
    exact one_le_dist_of_separated hA h3 ha hb hab
  have hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hmemD x hx
    obtain ⟨c, hc, e, he, hce, rfl⟩ := hmemD y hy
    refine hA a ha b hb c hc e he hab hce ?_
    intro h
    apply hxy
    rw [← pairDist_mk, h, pairDist_mk]
  have hmax := card_le_max'_of_separated D hDne h1 hsep
  rw [hcardD] at hmax
  obtain ⟨a, ha, b, hb, -, hab⟩ := hmemD _ (D.max'_mem hDne)
  rw [hab] at hmax
  exact hmax.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb)

/-- Erdős #670 (`Erdos670.erdos_670.variants.choose_two`) in `ℝ^d`. -/
theorem choose_two_le_diam_euclidean (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : _root_.Erdos670.HasSeparatedDistances A) (hn : A.card ≠ 2) :
    (A.card.choose 2 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) :=
  choose_two_le_diam A hA hn

end ErdosSwarm.Erdos670
