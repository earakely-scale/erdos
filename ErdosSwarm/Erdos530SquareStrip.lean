import ErdosSwarm.Erdos530ParabolaSlice
import ErdosSwarm.Erdos530TemplateConcentration

/-!
# Exact shared-shift tails for a parabola over the squares

In a finite field of odd characteristic, take the plane set consisting of
all points with square ordinate, including zero. A vertically translated
parabola lies entirely in this set at one height. At every other height it
has one of two consecutive intersection sizes. A common shift of a family
of such parabolas therefore realizes a union of disjoint deviation events.
-/

namespace ErdosSwarm.Erdos530SquareStrip

open Finset Erdos530SidonTranslate
open scoped BigOperators Pointwise

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The square ordinates, including zero. -/
def squareValues : Finset F := univ.image fun u : F => u ^ 2

/-- The plane subset with arbitrary abscissa and square ordinate. -/
def squareStrip : Finset (F × F) := univ ×ˢ squareValues F

variable {F}

/-- The graph of the quadratic profile with vertical offset `d`. -/
def verticalParabola (d : F) : Finset (F × F) := univ.image fun u : F => (u, u ^ 2 + d)

theorem card_verticalParabola (d : F) : (verticalParabola d).card = Fintype.card F := by
  rw [verticalParabola, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ]

theorem isSidon_verticalParabola (h2 : (2 : F) ≠ 0) (d : F) :
    IsSidon (verticalParabola d : Set (F × F)) := by
  have h : verticalParabola d = Erdos530ParabolaSlice.graphSlice univ (fun u : F => u ^ 2) (0, d) := by
    ext ⟨x, y⟩
    simp [verticalParabola, Erdos530ParabolaSlice.graphSlice, eq_comm]
  rw [h]
  exact Erdos530ParabolaSlice.isSidon_parabolaSlice h2 _ _

private def roots (a : F) : Finset F := univ.filter fun u => u ^ 2 = a

/-- Doubling the indicator for a square accounts for both roots, with one
extra at zero. -/
private theorem roots_count (h2 : (2 : F) ≠ 0) (a : F) :
    (roots a).card + (if a = 0 then 1 else 0) = if a ∈ squareValues F then 2 else 0 := by
  by_cases ha : a = 0
  · subst a
    have hz : (0 : F) ∈ squareValues F := mem_image.mpr ⟨0, mem_univ _, by simp⟩
    have hr : roots (0 : F) = {0} := by ext u; simp [roots]
    simp [hr, hz]
  by_cases hs : a ∈ squareValues F
  · obtain ⟨u, _, hu⟩ := mem_image.mp hs
    have hu0 : u ≠ 0 := by rintro rfl; simp_all
    have hp : u ≠ -u := by
      intro e
      apply (mul_ne_zero h2 hu0)
      linear_combination e
    have hr : roots a = {u, -u} := by
      ext v
      simp [roots, ← hu, sq_eq_sq_iff_eq_or_eq_neg]
    simp [ha, hs, hr, hp]
  · have hr : roots a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hs (mem_image.mpr ⟨u, mem_univ _, (mem_filter.mp hu).2⟩)
    simp [ha, hs, hr]

private theorem sum_two_indicators {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ x : α, if P x then 2 else 0) = 2 * (univ.filter P).card := by
  rw [← sum_filter]
  simp [Nat.mul_comm]

/-- Twice the number of square ordinates is one more than the order of the field. -/
theorem twice_card_squareValues (h2 : (2 : F) ≠ 0) :
    2 * (squareValues F).card = Fintype.card F + 1 := by
  have hs := sum_congr (s₁ := (univ : Finset F)) rfl (fun a _ => roots_count h2 a)
  rw [sum_add_distrib, sum_two_indicators] at hs
  have hr : (∑ a : F, (roots a).card) = Fintype.card F := by
    simpa [roots] using sum_card_fiberwise_eq_card_filter (univ : Finset F) univ (fun u => u ^ 2)
  simpa [hr] using hs.symm

theorem twice_card_squareStrip (h2 : (2 : F) ≠ 0) :
    2 * (squareStrip F).card = Fintype.card F * (Fintype.card F + 1) := by
  rw [squareStrip, card_product, card_univ, ← twice_card_squareValues h2]
  ring

theorem card_squareStrip (h2 : (2 : F) ≠ 0) :
    (squareStrip F).card = Fintype.card F * (Fintype.card F + 1) / 2 := by
  rw [← twice_card_squareStrip h2]
  omega

private theorem hits_eq_card (d : F) (z : F × F) :
    translateHits (squareStrip F) (verticalParabola d) z =
      (univ.filter fun u : F => u ^ 2 + (z.2 + d) ∈ squareValues F).card := by
  rw [translateHits_eq_card_filter, verticalParabola, filter_image,
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp [squareStrip, add_left_comm]

/-- At the single cancelling vertical displacement every parabola point is retained. -/
theorem translateHits_of_zero (d : F) (z : F × F) (hb : z.2 + d = 0) :
    translateHits (squareStrip F) (verticalParabola d) z = Fintype.card F := by
  have hs (u : F) : u ^ 2 ∈ squareValues F := mem_image_of_mem _ (mem_univ u)
  simp [hits_eq_card, hb, hs]

/-- The pairs with `v² = u² + b` are parametrized by the nonzero field
element `v-u`. The other factor `v+u` must equal `b/(v-u)`. -/
private theorem sum_roots_shift (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) :
    (∑ u : F, (roots (u ^ 2 + b)).card) = Fintype.card F - 1 := by
  let pairs := (univ : Finset (F × F)).filter fun w => w.2 ^ 2 = w.1 ^ 2 + b
  have ht {u v : F} (h : v ^ 2 = u ^ 2 + b) : v - u ≠ 0 := by
    rintro e
    obtain rfl := sub_eq_zero.mp e
    exact hb (by linear_combination -h)
  have hc : pairs.card = (univ.erase (0 : F)).card := by
    apply card_bij' (fun w _ => w.2 - w.1) (fun t _ => ((b / t - t) / 2, (b / t + t) / 2))
    · intro w hw
      exact mem_erase.mpr ⟨ht (mem_filter.mp hw).2, mem_univ _⟩
    · intro t ht'
      have ht0 := (mem_erase.mp ht').1
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      dsimp
      field_simp [ht0, h2]
      ring
    · rintro ⟨u, v⟩ hw
      have h : v ^ 2 = u ^ 2 + b := (mem_filter.mp hw).2
      have hdiv : b / (v - u) = v + u :=
        (div_eq_iff (ht h)).mpr (by linear_combination -h)
      apply Prod.ext <;> dsimp <;> rw [hdiv] <;> field_simp [h2] <;> ring
    · intro t ht'
      have ht0 := (mem_erase.mp ht').1
      dsimp
      field_simp [h2, ht0]
      ring
  have hs : pairs.card = ∑ u : F, (roots (u ^ 2 + b)).card := by
    simp only [pairs, roots, card_filter, Fintype.sum_prod_type]
  simpa only [card_erase_of_mem (mem_univ _), card_univ] using hs.symm.trans hc

/-- At a noncancelling displacement the correction counts exactly the
abscissas on which the square ordinate is zero. -/
theorem twice_translateHits_of_ne_zero (h2 : (2 : F) ≠ 0) (d : F) (z : F × F)
    (hb : z.2 + d ≠ 0) :
    2 * translateHits (squareStrip F) (verticalParabola d) z =
      Fintype.card F - 1 + (univ.filter fun u : F => u ^ 2 = -(z.2 + d)).card := by
  have hs := sum_congr (s₁ := (univ : Finset F)) rfl (fun u _ => roots_count h2 (u ^ 2 + (z.2 + d)))
  rw [sum_add_distrib, sum_roots_shift h2 hb, sum_two_indicators] at hs
  simpa only [hits_eq_card, add_eq_zero_iff_eq_neg, sum_boole, Nat.cast_id] using hs.symm

private theorem root_card_le_two (h2 : (2 : F) ≠ 0) (a : F) : (roots a).card ≤ 2 := by
  have h := roots_count h2 a
  split_ifs at h <;> omega

/-- At tolerance one quarter the large deviation occurs exactly at the
cancelling height. The center is the actual density of the plane subset. -/
theorem quarter_deviation_iff (h2 : (2 : F) ≠ 0) (hq : 5 ≤ Fintype.card F)
    (d : F) (z : F × F) :
    (1 / 4 : ℝ) ≤ |(translateHits (squareStrip F) (verticalParabola d) z : ℝ) / Fintype.card F -
      ((squareStrip F).card : ℝ) / (Fintype.card F : ℝ) ^ 2| ↔ z.2 + d = 0 := by
  have hqR : (5 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hpos : (0 : ℝ) < Fintype.card F := by linarith
  have hsq : 2 * ((squareValues F).card : ℝ) = Fintype.card F + 1 := by
    exact_mod_cast twice_card_squareValues h2
  have hdens : ((squareStrip F).card : ℝ) / (Fintype.card F : ℝ) ^ 2 =
      ((Fintype.card F + 1 : ℝ) / 2) / Fintype.card F := by
    rw [squareStrip, card_product, card_univ, Nat.cast_mul]
    field_simp
    linarith
  rw [hdens, ← sub_div, abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
  by_cases hb : z.2 + d = 0
  · rw [translateHits_of_zero _ _ hb, abs_of_nonneg (by linarith)]
    exact iff_of_true (by linarith) hb
  · have hc := twice_translateHits_of_ne_zero h2 d z hb
    have hr := root_card_le_two h2 (-(z.2 + d))
    change (univ.filter fun u : F => u ^ 2 = -(z.2 + d)).card ≤ 2 at hr
    let H := translateHits (squareStrip F) (verticalParabola d) z
    have hlo : Fintype.card F ≤ 2 * H + 1 := by dsimp [H]; omega
    have hhi : 2 * H ≤ Fintype.card F + 1 := by dsimp [H]; omega
    have hloR : (Fintype.card F : ℝ) ≤ 2 * (H : ℝ) + 1 := by exact_mod_cast hlo
    have hhiR : 2 * (H : ℝ) ≤ Fintype.card F + 1 := by exact_mod_cast hhi
    change ((1 / 4 : ℝ) * Fintype.card F ≤ |(H : ℝ) - (Fintype.card F + 1) / 2|) ↔ _
    rw [abs_of_nonpos (by linarith)]
    exact iff_of_false (by linarith) hb

/-- After observing the shift, an exceptional offset can be chosen precisely
when the negative of its vertical coordinate belongs to the allowed family. -/
theorem exists_quarter_deviation_iff (h2 : (2 : F) ≠ 0) (hq : 5 ≤ Fintype.card F)
    (D : Finset F) (z : F × F) :
    (∃ d ∈ D, (1 / 4 : ℝ) ≤ |(translateHits (squareStrip F) (verticalParabola d) z : ℝ) /
      Fintype.card F - ((squareStrip F).card : ℝ) / (Fintype.card F : ℝ) ^ 2|) ↔ -z.2 ∈ D := by
  simp_rw [quarter_deviation_iff h2 hq]
  constructor
  · rintro ⟨d, hd, e⟩
    rwa [eq_neg_of_add_eq_zero_right e] at hd
  · intro hd
    exact ⟨-z.2, hd, add_neg_cancel _⟩

open Classical in
/-- For any list of distinct offsets, the fraction of shared shifts with
at least one large deviation is exactly its cardinality divided by the
field order. This counts the empty family and the entire field as well. -/
theorem card_shared_quarter_deviations (h2 : (2 : F) ≠ 0) (hq : 5 ≤ Fintype.card F)
    (D : Finset F) :
    (univ.filter fun z : F × F => ∃ d ∈ D,
      (1 / 4 : ℝ) ≤ |(translateHits (squareStrip F) (verticalParabola d) z : ℝ) / Fintype.card F -
        ((squareStrip F).card : ℝ) / (Fintype.card F : ℝ) ^ 2|).card = Fintype.card F * D.card := by
  calc
    _ = (univ ×ˢ (-D) : Finset (F × F)).card := by
      apply congrArg Finset.card
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_neg']
      exact exists_quarter_deviation_iff h2 hq D z
    _ = _ := by simp

/-- Probability form for the same shared shift of the entire offset family. -/
theorem shared_quarter_deviation_fraction (h2 : (2 : F) ≠ 0) (hq : 5 ≤ Fintype.card F)
    (D : Finset F) :
    Erdos530TemplateConcentration.eventFraction (fun z : F × F => ∃ d ∈ D,
      (1 / 4 : ℝ) ≤ |(translateHits (squareStrip F) (verticalParabola d) z : ℝ) / Fintype.card F -
        ((squareStrip F).card : ℝ) / (Fintype.card F : ℝ) ^ 2|) =
      (D.card : ℝ) / Fintype.card F := by
  classical
  rw [Erdos530TemplateConcentration.eventFraction_eq_card, card_shared_quarter_deviations h2 hq,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp

end ErdosSwarm.Erdos530SquareStrip
