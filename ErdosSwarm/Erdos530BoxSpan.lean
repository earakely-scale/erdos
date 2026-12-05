import ErdosSwarm.Erdos530ProjectionMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine spans in coordinate boxes for Erdős problem 530

A finite set with at most `b` values in each coordinate has at most `b ^ d`
points in any affine subspace of dimension `d`. In particular the affine span
of a triple meets any subset of the eight-digit box in at most 64 points.
This is the geometric input to the box bound in §2 of
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530BoxSpan

open Finset Erdos530ProjectionMoments
open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The intersection of a coordinate box of width `b` with an affine
subspace of dimension `d` has at most `b ^ d` points. Each coordinate
may have a different set of allowed values. -/
theorem card_filter_affineSubspace_le (X : Finset (ι → F)) (P : AffineSubspace F (ι → F))
    {b : ℕ} (hb : 0 < b) (hX : ∀ i, (X.image fun x => x i).card ≤ b) :
    (X.filter fun x => x ∈ P).card ≤ b ^ Module.finrank F P.direction := by
  let coord (i : ι) : Module.Dual F P.direction := (LinearMap.proj i).domRestrict P.direction
  -- These coordinates span all the coordinate functionals on the direction space.
  obtain ⟨κ, j, hj, hspan, hli⟩ := exists_linearIndependent' F coord
  let : Finite κ := Finite.of_injective j hj
  let _ := Fintype.ofFinite κ
  have hrank : Fintype.card κ ≤ Module.finrank F P.direction :=
    hli.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq
  let points := X.filter fun x => x ∈ P
  let values (k : κ) := X.image fun x => x (j k)
  let restrict (x : points) (k : κ) : values k :=
    ⟨x.val (j k), mem_image_of_mem _ (mem_filter.mp x.property).1⟩
  have hinj : Function.Injective restrict := by
    intro x y h
    let z : P.direction := ⟨x.val - y.val, AffineSubspace.vsub_mem_direction
      (mem_filter.mp x.property).2 (mem_filter.mp y.property).2⟩
    -- If the selected coordinates vanish on the difference, every coordinate does.
    have hker : Submodule.span F (Set.range coord) ≤ (LinearMap.applyₗ z).ker := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun h k))
    apply Subtype.ext
    funext i
    exact sub_eq_zero.mp (hker (Submodule.subset_span (Set.mem_range_self i)))
  calc
    points.card ≤ Fintype.card ((k : κ) → values k) := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective restrict hinj
    _ = ∏ k : κ, (values k).card := by simp only [Fintype.card_pi, Fintype.card_coe]
    _ ≤ ∏ _k : κ, b := Finset.prod_le_prod' fun k _ => hX (j k)
    _ = b ^ Fintype.card κ := by simp
    _ ≤ b ^ Module.finrank F P.direction := Nat.pow_le_pow_right hb hrank

/-- The affine span of three points has dimension at most two, including
when the points are collinear. -/
theorem spanCount_le_sq_of_coord_card {X T : Finset (ι → F)} {b : ℕ}
    (hb : 0 < b) (hX : ∀ i, (X.image fun x => x i).card ≤ b) (hT : T ∈ X.powersetCard 3) :
    spanCount F X T ≤ b ^ 2 := by
  refine (card_filter_affineSubspace_le X (affineSpan F (T : Set (ι → F))) hb hX).trans
    (Nat.pow_le_pow_right hb ?_)
  rw [direction_affineSpan, ← @Subtype.range_coe _ (T : Set (ι → F))]
  apply finrank_vectorSpan_range_le
  calc
    _ = Fintype.card ↥T := Fintype.card_congr (Equiv.refl ↥T)
    _ = T.card := Fintype.card_coe T
    _ = 2 + 1 := (mem_powersetCard.mp hT).2

/-- In particular, the bound is 64 for any subset of the modular eight-digit
box in any finite number of coordinates. -/
theorem spanCount_le_64_of_digit_box {p : ℕ} [Fact p.Prime] {X T : Finset (ι → ZMod p)}
    (hbox : ∀ x ∈ X, ∀ i, (x i).val < 8) (hT : T ∈ X.powersetCard 3) :
    spanCount (ZMod p) X T ≤ 64 := by
  apply spanCount_le_sq_of_coord_card (b := 8) (by decide) _ hT
  intro i
  calc
    (X.image fun x => x i).card ≤ ((range 8).image fun n : ℕ => (n : ZMod p)).card := by
      apply card_le_card
      rintro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(x i).val, mem_range.mpr (hbox x hx i), ZMod.natCast_zmod_val _⟩
    _ ≤ (range 8).card := card_image_le
    _ = 8 := card_range _

end ErdosSwarm.Erdos530BoxSpan
