import ErdosSwarm.Erdos530OccupancyMoments
import ErdosSwarm.Erdos530PrimeField
import ErdosSwarm.Erdos530ProjectionMoments
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A Sidon subset from bounded triple spans

Equation (1) of §1 in
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`.
The fourth-moment inequality bounds the mean occupancy surplus of a linear
projection. An odd-prime plane admits parabola extraction from its occupied
cells, as in Proposition 7.2 of the October 2026 sidon-palomar report.
-/

namespace ErdosSwarm.Erdos530TripleSpan

open Finset Erdos530Monochromatic Erdos530Occupancy Erdos530ProjectionMoments
open scoped BigOperators Classical

/-- The total surplus of the fibres is the number of occupied cells minus
the number of points, plus the number of colliding pairs. -/
private theorem sum_fibre_surplus {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    (X : Finset V) (f : V → W) :
    (∑ b, (surplus (fibre X f b).card : ℝ)) =
      ((X.image f).card : ℝ) - X.card + (monoSubsets X f 2).card := by
  have hsupport : (univ.filter fun b => 0 < (fibre X f b).card) = X.image f := by
    ext b
    simp [card_pos, fibre, filter_nonempty_iff, mem_image]
  have htotal : ∑ b, (fibre X f b).card = X.card :=
    (card_eq_sum_card_fiberwise fun a _ => mem_univ (f a)).symm
  have h := sum_surplus_eq univ (fun b => (fibre X f b).card)
  rw [hsupport, ← Nat.cast_sum, ← Nat.cast_sum, htotal,
    ← card_monoSubsets_univ X f (by decide : 0 < 2)] at h
  exact_mod_cast h

/-- A uniform cap on the number of points in each triple span gives a linear
map whose image attains the pair-count bound plus a positive triple term.
Here the target cardinality is `q`, and it is `p²` for a plane over `ZMod p`. -/
theorem exists_projection_of_triple_span_bound
    (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype W] [Fintype (V →ₗ[F] W)]
    [DecidableEq V] [DecidableEq W] (X : Finset V) (hn : 3 ≤ X.card) (M : ℝ)
    (hM : ∀ T ∈ X.powersetCard 3, (spanCount F X T : ℝ) ≤ M) :
    ∃ L : V →ₗ[F] W,
      (X.card : ℝ) - (X.card.choose 2 : ℝ) / Fintype.card W +
          3 * (X.card.choose 3 : ℝ) /
            ((Fintype.card W : ℝ) ^ 2 * (M + ((X.card : ℝ) - 3) / Fintype.card W)) ≤
        (X.image L).card := by
  let m (L : V →ₗ[F] W) (b : W) := (fibre X L b).card
  let U : ℝ := 𝔼 L : V →ₗ[F] W, ∑ b, (surplus (m L b) : ℝ)
  let D := M + ((X.card : ℝ) - 3) / Fintype.card W
  let T := meanCollisions F W X 3
  let Q := meanCollisions F W X 4
  have hU : 0 ≤ U := expect_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT : 0 < T := meanCollisions_three_pos F W hn
  have hQ : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcount {k : ℕ} (hk : 0 < k) : meanCollisions F W X k =
      (∑ L : V →ₗ[F] W, ∑ b, ((m L b).choose k : ℝ)) / Fintype.card (V →ₗ[F] W) := by
    simp only [meanCollisions, card_monoSubsets_univ X _ hk, Nat.cast_sum, m]
  have hmoment : 3 * T ^ 2 ≤ U * (3 * T + 4 * Q) := by
    dsimp only [T, Q, U]
    rw [hcount (by decide : 0 < 3), hcount (by decide : 0 < 4), Fintype.expect_eq_sum_div_card]
    simpa only [card_univ] using
      fibre_inequality_avg (univ : Finset (V →ₗ[F] W)) univ_nonempty univ m
  have hfactor : 3 * T + 4 * Q ≤ T * D := by
    have hcap := four_mul_meanCollisions_four_le F W X M hM
    dsimp only [T, Q, D]
    linarith only [hcap]
  have hD : 0 < D := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : 0 < 3 * T + 4 * Q) hfactor) hT.le
  have hcancel : 3 * T ≤ U * D := by
    apply (mul_le_mul_iff_left₀ hT).mp
    calc
      (3 * T) * T = 3 * T ^ 2 := by ring
      _ ≤ U * (3 * T + 4 * Q) := hmoment
      _ ≤ U * (T * D) := mul_le_mul_of_nonneg_left hfactor hU
      _ = (U * D) * T := by ring
  have hgain : 3 * (X.card.choose 3 : ℝ) / ((Fintype.card W : ℝ) ^ 2 * D) ≤ U := by
    rw [← div_div, div_le_iff₀ hD, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (meanCollisions_three_ge F W X) (by norm_num)).trans hcancel
  have hid : U = (𝔼 L : V →ₗ[F] W, ((X.image L).card : ℝ)) - X.card +
      meanCollisions F W X 2 := by
    unfold meanCollisions
    rw [← Fintype.expect_eq_sum_div_card]
    simp only [U, m, sum_fibre_surplus, expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
  obtain ⟨L, _, hL⟩ := exists_le_of_le_expect (f := fun L : V →ₗ[F] W => ((X.image L).card : ℝ))
    univ_nonempty le_rfl
  refine ⟨L, ?_⟩
  rw [hid, meanCollisions_two] at hgain
  dsimp only [D] at hgain
  linarith only [hgain, hL]

/-- Finite Sidon bound (1). The model is injective on `A` and carries every
equality of pair sums in `A` forward. The cap `M` counts model points in the
affine span of each triple of distinct model points. -/
theorem exists_sidon_subset_of_triple_span_bound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α V : Type*} [AddCommMonoid α] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] [DecidableEq V]
    (A : Finset α) (hn : 3 ≤ A.card) (f : α → V) (hinj : Set.InjOn f A)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d)
    (M : ℝ) (hM : ∀ T ∈ (A.image f).powersetCard 3, (spanCount (ZMod p) (A.image f) T : ℝ) ≤ M) :
    ∃ S ⊆ A, IsSidon (S : Set α) ∧
      (A.card : ℝ) - (A.card.choose 2 : ℝ) / (p : ℝ) ^ 2 +
          3 * (A.card.choose 3 : ℝ) / ((p : ℝ) ^ 4 * (M + ((A.card : ℝ) - 3) / (p : ℝ) ^ 2)) ≤
        (p : ℝ) * S.card := by
  classical
  let W := ZMod p × ZMod p
  have : Finite (V →ₗ[ZMod p] W) := Module.finite_of_finite (ZMod p)
  let _ := Fintype.ofFinite (V →ₗ[ZMod p] W)
  have hnX : (A.image f).card = A.card := card_image_of_injOn hinj
  obtain ⟨L, hL⟩ := exists_projection_of_triple_span_bound (ZMod p) W (A.image f)
    (hnX.symm ▸ hn) M hM
  have hq : (Fintype.card W : ℝ) = (p : ℝ) ^ 2 := by simp [W, Fintype.card_prod, ZMod.card, sq]
  rw [hnX, hq, show ((p : ℝ) ^ 2) ^ 2 = (p : ℝ) ^ 4 by ring] at hL
  obtain ⟨S, hSA, hS, hcard⟩ := Erdos530PrimeField.exists_sidon_subset_of_plane_map_zmod hp
    A (fun a => L (f a)) (by
      intro a ha b hb c hc d hd habcd
      rw [← map_add, ← map_add, hf a ha b hb c hc d hd habcd])
  refine ⟨S, hSA, hS, hL.trans ?_⟩
  rw [image_image]
  exact_mod_cast hcard

end ErdosSwarm.Erdos530TripleSpan
