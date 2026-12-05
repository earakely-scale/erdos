import ErdosSwarm.Erdos530SquareStrip
import Mathlib.Data.Fintype.BigOperators

/-!
# Local vacancies and full parabolas in a finite plane

Choose an intercept for each slope, draw the corresponding affine graphs,
and add a common profile to their ordinates. Missing a prescribed set is
a separate restriction on the intercept for each slope. Also, exactly
one intercept at each slope gives a whole graph in the union.

For the quadratic profile these graphs are translates of the Sidon
parabola in odd characteristic. A list of vertical offsets therefore has
an exact probability of selecting a full template after a common shift.
The template is the parabola used in Proposition 7.2 of the October 2026
sidon-palomar report, with the graph and translation conventions of
`Erdos530ParabolaSlice` and `Erdos530SquareStrip`.
-/

namespace ErdosSwarm.Erdos530ParabolaUnion

open Finset Erdos530ParabolaSlice Erdos530SquareStrip Erdos530SidonTranslate
open scoped BigOperators Pointwise

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The union of slopes with prescribed intercepts `b m` and common profile `f`. -/
def graphUnion (f b : F → F) : Finset (F × F) :=
  univ.biUnion fun m => graphSlice univ f (m, b m)

theorem mem_graphUnion {f b : F → F} {z : F × F} :
    z ∈ graphUnion f b ↔ ∃ m, z.2 = f z.1 + m * z.1 + b m := by
  simp [graphUnion, graphSlice]

/-- The intercepts at which the slope-`m` graph meets the mask `B`. -/
def forbiddenIntercepts (f : F → F) (B : Finset (F × F)) (m : F) : Finset F :=
  B.image fun z => z.2 - f z.1 - m * z.1

theorem disjoint_graphUnion_iff (f b : F → F) (B : Finset (F × F)) :
    Disjoint B (graphUnion f b) ↔ ∀ m, b m ∉ forbiddenIntercepts f B m := by
  rw [disjoint_left]
  constructor
  · intro h m hm
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    exact h hz (mem_graphUnion.mpr ⟨m, by linear_combination he⟩)
  · intro h z hz hi
    obtain ⟨m, he⟩ := mem_graphUnion.mp hi
    exact h m (mem_image.mpr ⟨z, hz, by linear_combination he⟩)

/-- Count the intercept functions whose whole union misses a prescribed mask. -/
theorem card_disjoint_graphUnion (f : F → F) (B : Finset (F × F)) :
    (univ.filter fun b : F → F => Disjoint B (graphUnion f b)).card =
      ∏ m : F, (Fintype.card F - (forbiddenIntercepts f B m).card) := by
  have he : (univ.filter fun b : F → F => Disjoint B (graphUnion f b)) =
      Fintype.piFinset (fun m => (forbiddenIntercepts f B m)ᶜ) := by
    ext b
    simp [disjoint_graphUnion_iff, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset]
  simp only [card_compl]

/-- The other slopes cannot cover an entire unchosen graph. Each can cover
at most one abscissa, and there are fewer other slopes than abscissas. -/
theorem graphSlice_subset_graphUnion_iff (f b : F → F) (m c : F) :
    graphSlice univ f (m, c) ⊆ graphUnion f b ↔ c = b m := by
  constructor
  · intro hsub
    by_contra hne
    have hcover (x : F) : ∃ n : F, m * x + c = n * x + b n := by
      have hx : (x, f x + m * x + c) ∈ graphSlice univ f (m, c) := by simp [graphSlice]
      obtain ⟨n, he⟩ := mem_graphUnion.mp (hsub hx)
      exact ⟨n, by dsimp at he; linear_combination he⟩
    choose slope hmeet using hcover
    have hother (x : F) : slope x ≠ m := by
      intro hx
      exact hne (by simpa [hx] using hmeet x)
    have hinj : Function.Injective slope := by
      intro x y hxy
      have hy := hmeet y
      rw [← hxy] at hy
      have he : (m - slope x) * (x - y) = 0 := by linear_combination hmeet x - hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hother x).symm))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj m
    exact hother x hx
  · rintro rfl z hz
    exact mem_graphUnion.mpr ⟨m, (mem_filter.mp hz).2⟩

/-- A horizontal shift changes the slope of the quadratic graph. -/
theorem vadd_verticalParabola (d : F) (z : F × F) :
    z +ᵥ verticalParabola d =
      graphSlice univ (fun x => x ^ 2) (-(2 * z.1), z.1 ^ 2 + z.2 + d) := by
  rcases z with ⟨a, h⟩
  ext ⟨x, y⟩
  simp only [mem_vadd_finset, vadd_eq_add, verticalParabola, mem_image, mem_univ, true_and,
    graphSlice, mem_filter]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, he⟩
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy ⊢
    rw [← hx, ← hy]
    ring
  · intro he
    refine ⟨(x - a, (x - a) ^ 2 + d), ⟨x - a, rfl⟩, ?_⟩
    apply Prod.ext <;> dsimp
    · ring
    · rw [he]
      ring

/-- The vertical coordinate of the common shift that retains the whole template. -/
theorem vadd_verticalParabola_subset_iff (b : F → F) (d : F) (z : F × F) :
    z +ᵥ verticalParabola d ⊆ graphUnion (fun x => x ^ 2) b ↔
      z.2 = b (-(2 * z.1)) - z.1 ^ 2 - d := by
  rw [vadd_verticalParabola, graphSlice_subset_graphUnion_iff]
  constructor <;> intro he <;> linear_combination he

/-- The same shift criterion stated using the intersection count. -/
theorem translateHits_eq_full_iff (b : F → F) (d : F) (z : F × F) :
    translateHits (graphUnion (fun x => x ^ 2) b) (verticalParabola d) z = Fintype.card F ↔
      z.2 = b (-(2 * z.1)) - z.1 ^ 2 - d := by
  rw [← vadd_verticalParabola_subset_iff, ← card_verticalParabola d, translateHits_eq_card_filter,
    card_filter_eq_iff]
  constructor
  · intro h w hw
    obtain ⟨t, ht, rfl⟩ := mem_vadd_finset.mp hw
    exact h t ht
  · intro h t ht
    exact h (mem_vadd_finset.mpr ⟨t, ht, rfl⟩)

/-- Count common plane shifts with a full member among the prescribed
vertical offsets. In odd characteristic these are full Sidon templates. -/
theorem card_full_shifts (b : F → F) (D : Finset F) :
    (univ.filter fun z : F × F => ∃ d ∈ D,
      z +ᵥ verticalParabola d ⊆ graphUnion (fun x => x ^ 2) b).card = Fintype.card F * D.card := by
  calc
    _ = ((univ : Finset F) ×ˢ D).card := by
      apply card_equiv ((Equiv.refl F).prodShear fun a => Equiv.subLeft (b (-(2 * a)) - a ^ 2))
      rintro ⟨a, h⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, vadd_verticalParabola_subset_iff]
      change (∃ d ∈ D, h = b (-(2 * a)) - a ^ 2 - d) ↔ b (-(2 * a)) - a ^ 2 - h ∈ D
      constructor
      · rintro ⟨d, hd, he⟩
        rwa [show b (-(2 * a)) - a ^ 2 - h = d by linear_combination -he]
      · intro hd
        exact ⟨_, hd, by ring⟩
    _ = _ := by simp

end ErdosSwarm.Erdos530ParabolaUnion
