import ErdosSwarm

/-!
# Finite Sidon bound from the root import

The first example uses the affine-span cap directly. The second specializes
the theorem to a nine-point plane together with one point outside the plane.
-/

namespace Erdos530TripleSpanCheck

open Finset ErdosSwarm.Erdos530ProjectionMoments ErdosSwarm.Erdos530TripleSpan
open scoped Classical

example {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {α V : Type*} [AddCommMonoid α]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [DecidableEq V]
    (A : Finset α) (hn : 3 ≤ A.card) (f : α → V) (hinj : Set.InjOn f A)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d)
    (M : ℕ) (hM : ∀ T ∈ (A.image f).powersetCard 3,
      ((A.image f).filter fun x => x ∈ affineSpan (ZMod p) (T : Set V)).card ≤ M) :
    ∃ S ⊆ A, IsSidon (S : Set α) ∧
      (A.card : ℝ) - (A.card.choose 2 : ℝ) / (p : ℝ) ^ 2 +
        3 * (A.card.choose 3 : ℝ) / ((p : ℝ) ^ 4 * ((M : ℝ) + ((A.card : ℝ) - 3) / (p : ℝ) ^ 2)) ≤
        (p : ℝ) * S.card :=
  exists_sidon_subset_of_triple_span_bound hp A hn f hinj hf M fun T h => Nat.cast_le.mpr (hM T h)

private abbrev K := ZMod 3
private abbrev V := (K × K) × K

private def points : Finset V :=
  insert ((0, 0), 1) ((univ : Finset (K × K)) ×ˢ ({0} : Finset K))

private theorem card_points : points.card = 10 := by decide

/-- A triple spans at most a plane, whose direction has at most nine vectors. -/
private theorem span_cap {T : Finset V} (hT : T.card = 3) : spanCount K points T ≤ 9 := by
  let P := affineSpan K (T : Set V)
  let B := points.filter fun x => x ∈ P
  obtain ⟨a, ha⟩ : T.Nonempty := card_pos.mp (by omega)
  have haP : a ∈ P := mem_affineSpan K ha
  let g (x : B) : P.direction :=
    ⟨(x : V) - a, AffineSubspace.vsub_mem_direction (mem_filter.mp x.property).2 haP⟩
  have hg : Function.Injective g := fun x y h =>
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
  have hrank : Module.finrank K P.direction ≤ 2 := by
    dsimp only [P]
    rw [direction_affineSpan, ← @Subtype.range_coe _ (T : Set V)]
    apply finrank_vectorSpan_range_le
    calc
      _ = Fintype.card ↥T := Fintype.card_congr (Equiv.refl ↥T)
      _ = T.card := Fintype.card_coe T
      _ = 2 + 1 := hT
  calc
    spanCount K points T = B.card := rfl
    _ ≤ Fintype.card P.direction := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    _ = Fintype.card K ^ Module.finrank K P.direction := Module.card_eq_pow_finrank
    _ ≤ Fintype.card K ^ 2 := Nat.pow_le_pow_right Fintype.card_pos hrank
    _ = 9 := by norm_num [K, ZMod.card]

example : (9 + (10 - 3) / 3 ^ 2 : ℝ) = 88 / 9 ∧
    (0 : ℝ) < 3 ^ 4 * (9 + (10 - 3) / 3 ^ 2) := by norm_num

example : ∃ S ⊆ points, IsSidon (S : Set V) ∧ (60 : ℝ) / 11 ≤ 3 * S.card := by
  obtain ⟨S, hSA, hS, hcard⟩ := exists_sidon_subset_of_triple_span_bound (p := 3) (by decide)
    points (by norm_num [card_points]) id (Set.injOn_id _) (by simp) 9
    (by
      rw [image_id]
      intro T hT
      exact_mod_cast span_cap (mem_powersetCard.mp hT).2)
  refine ⟨S, hSA, hS, ?_⟩
  norm_num [card_points, Nat.choose] at hcard
  exact hcard

end Erdos530TripleSpanCheck
