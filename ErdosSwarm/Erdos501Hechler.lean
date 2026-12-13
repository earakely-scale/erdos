import FormalConjectures.ErdosProblems.«501»

/-!
# Erdős Problem 501: Hechler's counterexample under the continuum hypothesis

We prove `Erdos501.erdos_501.variants.hechler_CH`: assuming `ℵ₁ = 𝔠`, there is a family
`A : ℝ → Set ℝ` of bounded sets with outer measure `< 1` that has no infinite independent set
(`X` is independent when `x ∉ A y` for distinct `x, y ∈ X`).

1. `exists_wellOrder_countable_segments`. Take a well-order `r` on `ℝ` of order type `ord #ℝ`
   (`Cardinal.exists_ord_eq`). Each initial segment `{y | r y x}` has cardinality `< #ℝ = 𝔠`,
   which is `ℵ₁` under CH, so it is countable.
2. `hechlerFamily r x = {y | r y x ∧ |y| ≤ |x| + 1}`: the earlier points of size at most
   `|x| + 1`. It is bounded, and countable (so null) when the initial segments are.
3. `hechlerFamily_no_infinite_indep` (for every well-order `r`, no CH needed). In an
   independent `X`, the `r`-least element `x₀` comes before every other `x ∈ X`, so
   `x₀ ∉ A x` forces `|x| + 1 < |x₀|`. Removing `x₀` leaves an infinite independent set, so
   induction on `n` gives an element with `n ≤ |x|` in every infinite independent set. That
   contradicts `|x| ≤ |x₀|` on `X`.
-/

namespace ErdosSwarm.Erdos501

universe u

open Set MeasureTheory
open scoped Cardinal

/-- CH in any universe gives CH for `Cardinal.{0}`, where `#ℝ` lives. -/
theorem aleph_one_eq_continuum_zero (hCH : (ℵ₁ : Cardinal.{u}) = 𝔠) :
    (ℵ₁ : Cardinal.{0}) = 𝔠 := by
  have h : Cardinal.lift.{u} (ℵ₁ : Cardinal.{0}) = Cardinal.lift.{u} (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.lift_continuum, Cardinal.lift_aleph, Ordinal.lift_one]
    exact hCH
  exact Cardinal.lift_inj.1 h

/-- Under CH, some well-order on `ℝ` has countable initial segments. -/
theorem exists_wellOrder_countable_segments (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ (r : ℝ → ℝ → Prop) (_ : IsWellOrder ℝ r), ∀ x, {y | r y x}.Countable := by
  obtain ⟨r, wo, h⟩ := Cardinal.exists_ord_eq ℝ
  refine ⟨r, wo, fun x => ?_⟩
  have h1 : #{y // r y x} < 𝔠 := Cardinal.mk_real ▸ Cardinal.card_typein_lt x h
  exact Cardinal.le_aleph0_iff_set_countable.1
    (Cardinal.lt_aleph_one_iff.1 (lt_of_lt_of_eq h1 hCH.symm))

/-- Hechler's family for a well-order `r`: the `r`-earlier points `y` with `|y| ≤ |x| + 1`. -/
def hechlerFamily (r : ℝ → ℝ → Prop) (x : ℝ) : Set ℝ :=
  {y | r y x ∧ |y| ≤ |x| + 1}

/-- The `r`-least element `x₀` of an independent set beats every other element in size:
`|x| + 1 < |x₀|`. -/
theorem abs_add_one_lt_of_min (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] {X : Set ℝ}
    (hind : X.Pairwise fun x y => x ∉ hechlerFamily r y) (hne : X.Nonempty) {x : ℝ}
    (hx : x ∈ X) (hx0 : x ≠ (IsWellFounded.wf (r := r)).min X hne) :
    |x| + 1 < |(IsWellFounded.wf (r := r)).min X hne| := by
  set x₀ := (IsWellFounded.wf (r := r)).min X hne with hx₀
  have hmem : x₀ ∈ X := WellFounded.min_mem _ _ _
  have hnot : ¬ r x x₀ := (IsWellFounded.wf (r := r)).not_lt_min X hx
  have hr : r x₀ x := by
    rcases trichotomous_of r x₀ x with h | h | h
    · exact h
    · exact absurd h.symm hx0
    · exact absurd h hnot
  have hnA : x₀ ∉ hechlerFamily r x := hind hmem hx (Ne.symm hx0)
  by_contra hle
  exact hnA ⟨hr, not_lt.1 hle⟩

/-- Every infinite independent set for Hechler's family has an element of size `≥ n`. -/
theorem exists_abs_ge (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] (n : ℕ) :
    ∀ X : Set ℝ, X.Infinite → (X.Pairwise fun x y => x ∉ hechlerFamily r y) →
      ∃ x ∈ X, (n : ℝ) ≤ |x| := by
  induction n with
  | zero =>
    intro X hX _
    obtain ⟨x, hx⟩ := hX.nonempty
    exact ⟨x, hx, by simp⟩
  | succ n ih =>
    intro X hX hind
    have hne : X.Nonempty := hX.nonempty
    set x₀ := (IsWellFounded.wf (r := r)).min X hne with hx₀
    have hmem : x₀ ∈ X := WellFounded.min_mem _ _ _
    obtain ⟨x, hx, hn⟩ := ih (X \ {x₀}) (hX.sdiff (finite_singleton x₀))
      (hind.mono sdiff_subset)
    have hlt := abs_add_one_lt_of_min r hind hne hx.1 hx.2
    refine ⟨x₀, hmem, ?_⟩
    push_cast
    linarith

/-- **No infinite independent set**, for any well-order `r` on `ℝ`. -/
theorem hechlerFamily_no_infinite_indep (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] :
    ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise fun x y => x ∉ hechlerFamily r y := by
  rintro ⟨X, hX, hind⟩
  have hne : X.Nonempty := hX.nonempty
  set x₀ := (IsWellFounded.wf (r := r)).min X hne with hx₀
  obtain ⟨n, hn⟩ := exists_nat_gt |x₀|
  obtain ⟨x, hx, hxn⟩ := exists_abs_ge r n X hX hind
  by_cases h : x = x₀
  · rw [h] at hxn
    linarith
  · have := abs_add_one_lt_of_min r hind hne hx h
    linarith

/-- Hechler's sets are bounded. -/
theorem hechlerFamily_isBounded (r : ℝ → ℝ → Prop) (x : ℝ) :
    Bornology.IsBounded (hechlerFamily r x) := by
  refine (Metric.isBounded_Icc (-(|x| + 1)) (|x| + 1)).subset ?_
  intro y hy
  exact abs_le.1 hy.2

/-- **Hechler (1972), under CH.** Some family of bounded sets with outer measure `< 1` has
no infinite independent set. -/
theorem hechler_CH : type_of% @Erdos501.erdos_501.variants.hechler_CH := by
  intro hCH
  obtain ⟨r, wo, hr⟩ :=
    exists_wellOrder_countable_segments (aleph_one_eq_continuum_zero hCH)
  refine ⟨hechlerFamily r, hechlerFamily_isBounded r, fun x => ?_,
    hechlerFamily_no_infinite_indep r⟩
  have hc : (hechlerFamily r x).Countable := (hr x).mono fun y hy => hy.1
  show volume (hechlerFamily r x) < 1
  rw [hc.measure_zero]
  exact zero_lt_one

end ErdosSwarm.Erdos501
