import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Linear projection into a finite field plane for Erdős problem 530

Lean checks the projection estimate in §4 of `experiments/erdos530/lower-middle-energy/NOTES.md`.
For a field of size `q`, two distinct points collide under a uniform linear map to the plane
with probability `1 / q²`. This gives the bound on image size used in Proposition 7.2
of the October 2026 sidon-palomar report.

Step B extracts a Sidon subset along a translate of the parabola and assembles inequality (8).
The consequence at the prime scale for a fraction `ρ > 1/2` of distinct labels has a paper
proof. Deriving the required separation or another fixed gain from popular differences remains open.
-/

namespace ErdosSwarm.Erdos530Projection

open Finset

/-- For a uniform linear map, a specified nonzero difference is uniform in the target. -/
private theorem card_mul_card_collision {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype W] [DecidableEq W] [Fintype (V →ₗ[F] W)] {x y : V} (hxy : x ≠ y) :
    Fintype.card W * (univ.filter fun L : V →ₗ[F] W => L x = L y).card =
      Fintype.card (V →ₗ[F] W) := by
  let ev : (V →ₗ[F] W) →ₗ[F] W := LinearMap.applyₗ (R := F) (x - y)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F (sub_ne_zero.mpr hxy)
  have onto : Function.Surjective ev := by
    intro w
    refine ⟨φ.smulRight w, ?_⟩
    change φ (x - y) • w = w
    rw [hφ, one_smul]
  have hzero : (univ.filter fun L : V →ₗ[F] W => L x = L y) =
      (univ.filter fun L => ev L = 0) := by
    apply filter_congr
    intro L _
    change L x = L y ↔ L (x - y) = 0
    rw [map_sub, sub_eq_zero]
  rw [hzero]
  calc
    _ = ∑ _ : W, (univ.filter fun L => ev L = 0).card := by simp
    _ = ∑ w : W, (univ.filter fun L => ev L = w).card :=
      sum_congr rfl fun w _ => AddMonoidHom.card_fiber_eq_of_mem_range ev (onto 0) (onto w)
    _ = _ := by
      rw [← card_eq_sum_card_fiberwise fun L _ => mem_univ (ev L), card_univ]

/-- Inserting a point loses its new image only if it collides with one of the old points. -/
private theorem exists_large_image {ι α β : Type*} [Fintype ι] [Nonempty ι] [DecidableEq β]
    (f : ι → α → β) (k : ℕ)
    (hpair : ∀ a b : α, a ≠ b →
      k * (univ.filter fun i => f i a = f i b).card ≤ Fintype.card ι)
    (B : Finset α) :
    ∃ i, k * B.card ≤ k * (B.image (f i)).card + B.card.choose 2 := by
  classical
  let loss (s : Finset α) (i : ι) := s.card - (s.image (f i)).card
  have total (s : Finset α) :
      k * ∑ i, loss s i ≤ Fintype.card ι * s.card.choose 2 := by
    induction s using Finset.induction_on with
    | empty => simp [loss]
    | @insert a s ha ih =>
      let bad (b : α) := univ.filter fun i => f i a = f i b
      have hbad : (univ.filter fun i => f i a ∈ s.image (f i)) = s.biUnion bad := by
        ext i
        simp [bad, eq_comm]
      have hcount : k * (s.biUnion bad).card ≤ Fintype.card ι * s.card := calc
        _ ≤ k * ∑ b ∈ s, (bad b).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ b ∈ s, k * (bad b).card := mul_sum _ _ _
        _ ≤ ∑ _b ∈ s, Fintype.card ι :=
          sum_le_sum fun b hb => hpair a b (fun h => ha (h ▸ hb))
        _ = _ := by simp [mul_comm]
      have hstep (i : ι) : loss (insert a s) i =
          loss s i + (if f i a ∈ s.image (f i) then 1 else 0) := by
        dsimp only [loss]
        rw [card_insert_of_notMem ha, image_insert]
        have hc : (s.image (f i)).card ≤ s.card := card_image_le
        split_ifs with h
        · rw [insert_eq_of_mem h]
          omega
        · rw [card_insert_of_notMem h]
          omega
      simp_rw [hstep]
      rw [sum_add_distrib, sum_boole, hbad, Nat.mul_add, card_insert_of_notMem ha,
        Nat.choose_succ_succ _ 1, Nat.choose_one_right, Nat.mul_add, add_comm (_ * s.card)]
      exact Nat.add_le_add ih hcount
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := fun i => k * loss B i)
    (g := fun _ => B.card.choose 2) univ_nonempty (by
      simpa [← mul_sum, nsmul_eq_mul] using total B)
  refine ⟨i, ?_⟩
  calc
    k * B.card = k * (B.image (f i)).card + k * loss B i := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (card_image_le (f := f i))]
    _ ≤ _ := Nat.add_le_add_left hi _

/-- Some linear projection into the field plane loses at most one point per
`(Fintype.card F) ^ 2` unordered pairs, in the cleared form valid for every finite set. -/
theorem exists_plane_projection {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (B : Finset V) :
    ∃ L : V →ₗ[F] F × F, (Fintype.card F) ^ 2 * B.card ≤
      (Fintype.card F) ^ 2 * (B.image L).card + B.card.choose 2 := by
  classical
  have : Finite (V →ₗ[F] F × F) := Module.finite_of_finite F
  let _ := Fintype.ofFinite (V →ₗ[F] F × F)
  apply exists_large_image (fun (L : V →ₗ[F] F × F) x => L x)
  intro a b hab
  simpa only [Fintype.card_prod, sq] using (card_mul_card_collision (W := F × F) hab).le

end ErdosSwarm.Erdos530Projection
