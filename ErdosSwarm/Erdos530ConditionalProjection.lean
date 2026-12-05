import ErdosSwarm.Erdos530Monochromatic
import ErdosSwarm.Erdos530Projection
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Conditional collisions under a uniform linear projection for Erdős problem 530

For maps vanishing on a subspace, evaluation at a vector outside it is uniform in the target.
This extends the pair count in Proposition 7.2 of the October 2026 sidon-palomar report.
For a target plane over a field of order `p`, a collinear triple collides with probability
`1 / p²` and a noncollinear triple with probability `1 / p⁴`. A point outside the affine span
of a colliding set joins its fibre with conditional probability `1 / p²`.

These counts give the individual terms in equations (3) and (4) of
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`.
`Erdos530ProjectionMoments` checks the sums over all maps, and `Erdos530TripleSpan`
deduces the finite Sidon bound (1).
-/

namespace ErdosSwarm.Erdos530ConditionalProjection

open Finset Erdos530Monochromatic
open scoped Classical

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [DecidableEq W] [Fintype W] [Fintype (V →ₗ[F] W)]

/-- Evaluation at a vector outside `S` is uniform among maps killing `S`. -/
theorem card_eval_of_notMem (S : Submodule F V) {v : V} (hv : v ∉ S) (w : W)
    [DecidablePred fun L : V →ₗ[F] W => S ≤ L.ker] :
    Fintype.card W * (univ.filter fun L : V →ₗ[F] W => S ≤ L.ker ∧ L v = w).card =
      (univ.filter fun L : V →ₗ[F] W => S ≤ L.ker).card := by
  let K := univ.filter fun L : V →ₗ[F] W => S ≤ L.ker
  have hv' : S.mkQ v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F hv'
  -- A functional on V/S with value one at v supplies translations between any two fibres.
  let shift (u : W) := (φ.comp S.mkQ).smulRight u
  have hkill (u : W) {x : V} (hx : x ∈ S) : shift u x = 0 := by
    change φ (S.mkQ x) • u = 0
    rw [show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero, zero_smul]
  have heval (u : W) : shift u v = u := by
    change φ (S.mkQ v) • u = u
    rw [hφ, one_smul]
  have hle (u u' : W) :
      (K.filter fun L => L v = u).card ≤ (K.filter fun L => L v = u').card := by
    apply card_le_card_of_injOn (fun L => L + shift (u' - u))
    · intro L hL
      obtain ⟨hK, hLv⟩ := mem_filter.mp hL
      have hker : S ≤ L.ker := (mem_filter.mp hK).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro x hx
        change L x + shift (u' - u) x = 0
        rw [show L x = 0 from hker hx, hkill _ hx, add_zero]
      · change L v + shift (u' - u) v = u'
        rw [hLv, heval, add_sub_cancel]
    · exact fun _ _ _ _ h => add_right_cancel h
  calc
    _ = ∑ _ : W, (K.filter fun L => L v = w).card := by simp [K, filter_filter]
    _ = ∑ u : W, (K.filter fun L => L v = u).card :=
      sum_congr rfl fun u _ => le_antisymm (hle w u) (hle u w)
    _ = K.card := (card_eq_sum_card_fiberwise (fun L _ => mem_univ (L v))).symm

omit [Fintype W] in
/-- Inside `S`, imposing the value zero leaves every map killing `S`. -/
theorem filter_eval_of_mem (S : Submodule F V) {v : V} (hv : v ∈ S)
    [DecidablePred fun L : V →ₗ[F] W => S ≤ L.ker] :
    (univ.filter fun L : V →ₗ[F] W => S ≤ L.ker ∧ L v = 0) =
      (univ.filter fun L : V →ₗ[F] W => S ≤ L.ker) := by
  exact filter_congr fun L _ => ⟨And.left, fun h => ⟨h, h hv⟩⟩

omit [DecidableEq W] [Fintype W] [Fintype (V →ₗ[F] W)] in
private theorem map_sub_eq_zero_iff (L : V →ₗ[F] W) (a b : V) :
    L (b - a) = 0 ↔ L a = L b := by rw [map_sub, sub_eq_zero, eq_comm]

/-- The count of pair collisions is the unconditioned evaluation count. -/
theorem card_pair_collision {a b : V} (hab : a ≠ b) :
    Fintype.card W * (univ.filter fun L : V →ₗ[F] W => L a = L b).card =
      Fintype.card (V →ₗ[F] W) := by
  have hv : b - a ∉ (⊥ : Submodule F V) := by simpa using sub_ne_zero.mpr hab.symm
  simpa only [bot_le, true_and, map_sub_eq_zero_iff, filter_true, card_univ] using
    (card_eval_of_notMem (⊥ : Submodule F V) hv (0 : W))

/-- A triple on the line through two distinct points collides as often as those two points. -/
theorem card_triple_collision_of_mem {a b c : V} (hab : a ≠ b)
    (hc : c - a ∈ Submodule.span F {b - a}) :
    Fintype.card W *
      (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c).card =
      Fintype.card (V →ₗ[F] W) := by
  have h := filter_eval_of_mem (W := W) _ hc
  simp only [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, map_sub_eq_zero_iff] at h
  rw [h, card_pair_collision hab]

/-- An off-line third point costs a second factor of the target cardinality. -/
theorem card_triple_collision_of_notMem {a b c : V} (hab : a ≠ b)
    (hc : c - a ∉ Submodule.span F {b - a}) :
    Fintype.card W ^ 2 *
      (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c).card =
      Fintype.card (V →ₗ[F] W) := by
  have h := card_eval_of_notMem _ hc (0 : W)
  simp only [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, map_sub_eq_zero_iff] at h
  rw [sq, Nat.mul_assoc, h, card_pair_collision hab]

omit [DecidableEq W] [Fintype W] [Fintype (V →ₗ[F] W)] in
private theorem triple_span_le_ker (L : V →ₗ[F] W) (a b c : V) :
    Submodule.span F {b - a, c - a} ≤ L.ker ↔ L a = L b ∧ L a = L c := by
  simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    LinearMap.mem_ker, map_sub_eq_zero_iff]

omit [Fintype W] in
/-- Given a triple collision, every point in its affine span has the same image. -/
theorem filter_fourth_point_of_mem {a b c d : V}
    (hd : d - a ∈ Submodule.span F {b - a, c - a}) :
    (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c ∧ L a = L d) =
      (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c) := by
  simpa only [triple_span_le_ker, map_sub_eq_zero_iff, and_assoc] using
    (filter_eval_of_mem (W := W) _ hd)

/-- Given a triple collision, a fourth point outside its affine span joins the fibre with
probability exactly `1 / Fintype.card W`, expressed as a count without division. -/
theorem card_fourth_point_of_notMem {a b c d : V}
    (hd : d - a ∉ Submodule.span F {b - a, c - a}) :
    Fintype.card W *
      (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c ∧ L a = L d).card =
      (univ.filter fun L : V →ₗ[F] W => L a = L b ∧ L a = L c).card := by
  simpa only [triple_span_le_ker, map_sub_eq_zero_iff, and_assoc] using
    (card_eval_of_notMem _ hd (0 : W))

omit [Fintype W] [Fintype (V →ₗ[F] W)] in
/-- A nonempty finite set has a single image exactly when the map kills its direction space. -/
theorem vectorSpan_le_ker_iff_card_image_eq_one {T : Finset V} (hT : T.Nonempty)
    (L : V →ₗ[F] W) : vectorSpan F (T : Set V) ≤ L.ker ↔ (T.image L).card = 1 := by
  obtain ⟨a, ha⟩ := hT
  rw [vectorSpan_eq_span_vsub_set_right F (show a ∈ (T : Set V) from ha), Submodule.span_le]
  change (fun x => x - a) '' (T : Set V) ⊆ L.ker ↔ _
  rw [Set.image_subset_iff]
  constructor
  · intro h
    have hconst (x : V) (hx : x ∈ T) : L x = L a :=
      sub_eq_zero.mp ((map_sub L x a).symm.trans (h hx))
    rw [T.image_congr hconst, image_const ⟨a, ha⟩, card_singleton]
  · intro h x hx
    change L (x - a) = 0
    rw [map_sub, sub_eq_zero]
    exact card_le_one_iff.mp h.le (mem_image_of_mem L hx) (mem_image_of_mem L ha)

variable [DecidableEq V]

omit [Fintype W] in
/-- Inserting a point of the affine span keeps exactly the same monochromatic maps. -/
theorem filter_insert_collision_of_mem {T : Finset V} (hT : T.Nonempty) {x : V}
    (hx : x ∈ affineSpan F (T : Set V)) :
    (univ.filter fun L : V →ₗ[F] W => ((insert x T).image L).card = 1) =
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1) := by
  apply filter_congr
  intro L _
  simp only [← vectorSpan_le_ker_iff_card_image_eq_one (insert_nonempty x T),
    ← vectorSpan_le_ker_iff_card_image_eq_one hT, ← direction_affineSpan, coe_insert,
    affineSpan_insert_eq_affineSpan F hx]

/-- In the monochromatic-subset formulation, extending a nonempty collision to a point
outside its affine span costs precisely one factor of the target cardinality. -/
theorem card_insert_collision_of_notMem {T : Finset V} (hT : T.Nonempty) {x : V}
    (hx : x ∉ affineSpan F (T : Set V)) :
    Fintype.card W *
        (univ.filter fun L : V →ₗ[F] W => ((insert x T).image L).card = 1).card =
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card := by
  obtain ⟨a, ha⟩ := hT
  have hv : x - a ∉ vectorSpan F (T : Set V) := by
    rw [← direction_affineSpan]
    exact fun h => hx ((AffineSubspace.vsub_right_mem_direction_iff_mem
      (mem_affineSpan F (show a ∈ (T : Set V) from ha)) x).mp h)
  have extend (L : V →ₗ[F] W) :
      (T.image L).card = 1 ∧ L x = L a ↔ ((insert x T).image L).card = 1 := by
    rw [image_insert]
    constructor
    · rintro ⟨h, heq⟩
      rwa [heq, insert_eq_of_mem (mem_image_of_mem L ha)]
    · intro h
      have heq := card_le_one_iff.mp h.le (mem_insert_self _ _)
        (mem_insert_of_mem (mem_image_of_mem L ha))
      rw [heq, insert_eq_of_mem (mem_image_of_mem L ha)] at h
      exact ⟨h, heq⟩
  simpa only [vectorSpan_le_ker_iff_card_image_eq_one ⟨a, ha⟩, map_sub, sub_eq_zero, extend]
    using (card_eval_of_notMem _ hv (0 : W))

omit [Fintype W] [Fintype (V →ₗ[F] W)] in
private theorem insert_mem_monoSubsets_iff (A T : Finset V) (hTA : T ⊆ A) {x : V}
    (hxA : x ∈ A) (hxT : x ∉ T) (L : V →ₗ[F] W) :
    insert x T ∈ monoSubsets A L (T.card + 1) ↔ ((insert x T).image L).card = 1 := by
  simp only [mem_monoSubsets, insert_subset_iff.mpr ⟨hxA, hTA⟩, card_insert_of_notMem hxT,
    true_and, eq_self]

omit [Fintype W] in
/-- A fresh point inside the affine span preserves the maps counted by the marked-subset
identity, with the subset size increased by one. -/
theorem filter_mono_insert_of_mem (A T : Finset V) (hT : T.Nonempty) (hTA : T ⊆ A) {x : V}
    (hxA : x ∈ A) (hx : x ∈ affineSpan F (T : Set V)) (hxT : x ∉ T) :
    (univ.filter fun L : V →ₗ[F] W => insert x T ∈ monoSubsets A L (T.card + 1)) =
      (univ.filter fun L : V →ₗ[F] W => T ∈ monoSubsets A L T.card) := by
  simpa only [insert_mem_monoSubsets_iff A T hTA hxA hxT, mem_monoSubsets, hTA,
    eq_self, true_and] using (filter_insert_collision_of_mem (W := W) hT hx)

/-- For a point outside the affine span, the marked-subset count drops by a factor of
the target cardinality. -/
theorem card_mono_insert_of_notMem (A T : Finset V) (hT : T.Nonempty) (hTA : T ⊆ A) {x : V}
    (hxA : x ∈ A) (hx : x ∉ affineSpan F (T : Set V)) :
    Fintype.card W *
        (univ.filter fun L : V →ₗ[F] W => insert x T ∈ monoSubsets A L (T.card + 1)).card =
      (univ.filter fun L : V →ₗ[F] W => T ∈ monoSubsets A L T.card).card := by
  have hxT : x ∉ T := fun h => hx (mem_affineSpan F h)
  simpa only [insert_mem_monoSubsets_iff A T hTA hxA hxT, mem_monoSubsets, hTA,
    eq_self, true_and] using (card_insert_collision_of_notMem (W := W) hT hx)

end ErdosSwarm.Erdos530ConditionalProjection
