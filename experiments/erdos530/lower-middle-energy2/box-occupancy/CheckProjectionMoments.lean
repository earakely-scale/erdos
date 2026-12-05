import ErdosSwarm

/-!
# Uniform projection moments from the root import

Equations (3) and (4) use the fraction of maps for which a given triple belongs to
`monoSubsets`. The examples spell out that fraction and the original mean. The
numerical example over the field of order three is enumerated in `check.py`.
-/

namespace Erdos530ProjectionMomentsCheck

open Finset ErdosSwarm.Erdos530Monochromatic ErdosSwarm.Erdos530ProjectionMoments
open scoped Classical

variable (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (V →ₗ[F] W)] [DecidableEq V] [DecidableEq W]

private noncomputable abbrev avg (A : Finset V) (k : ℕ) : ℝ :=
  (∑ L : V →ₗ[F] W, ((monoSubsets A L k).card : ℝ)) / Fintype.card (V →ₗ[F] W)

private noncomputable abbrev weight (A T : Finset V) : ℝ :=
  ((univ.filter fun L : V →ₗ[F] W => T ∈ monoSubsets A L 3).card : ℝ) /
    Fintype.card (V →ₗ[F] W)

private noncomputable abbrev m (A T : Finset V) : ℕ :=
  (A.filter fun x => x ∈ affineSpan F (T : Set V)).card

example (A : Finset V) : avg F W A 2 = (A.card.choose 2 : ℝ) / Fintype.card W :=
  meanCollisions_two F W A

example (A : Finset V) : avg F W A 3 = ∑ T ∈ A.powersetCard 3, weight F W A T :=
  (meanCollisions_eq_sum F W A 3).trans
    (sum_congr rfl fun _ h => collisionWeight_eq_monoSubsets F W h)

example (A : Finset V) : (A.card.choose 3 : ℝ) / (Fintype.card W : ℝ) ^ 2 ≤ avg F W A 3 :=
  meanCollisions_three_ge F W A

example (A : Finset V) (hn : 3 ≤ A.card) : 0 < avg F W A 3 :=
  meanCollisions_three_pos F W hn

example (A : Finset V) :
    4 * avg F W A 4 = ∑ T ∈ A.powersetCard 3, weight F W A T *
      ((m F A T : ℝ) - 3 + ((A.card : ℝ) - m F A T) / Fintype.card W) := by
  apply (four_mul_meanCollisions_four F W A).trans
  exact sum_congr rfl fun _ h => congrArg (· * _) (collisionWeight_eq_monoSubsets F W h)

example (A : Finset V) (M : ℕ) (hM : ∀ T ∈ A.powersetCard 3, m F A T ≤ M) :
    4 * avg F W A 4 ≤ avg F W A 3 * ((M : ℝ) - 3 + ((A.card : ℝ) - 3) / Fintype.card W) :=
  four_mul_meanCollisions_four_le F W A M fun T h => Nat.cast_le.mpr (hM T h)

omit [Fintype W] in
private theorem avg_zero_of_card_lt {A : Finset V} {k : ℕ} (h : A.card < k) : avg F W A k = 0 := by
  change meanCollisions F W A k = 0
  rw [meanCollisions_eq_sum, powersetCard_eq_empty.mpr h, sum_empty]

omit [Fintype W] in
example : avg F W (∅ : Finset V) 2 = 0 ∧ avg F W (∅ : Finset V) 3 = 0 ∧
    avg F W (∅ : Finset V) 4 = 0 :=
  ⟨avg_zero_of_card_lt F W (by simp), avg_zero_of_card_lt F W (by simp),
    avg_zero_of_card_lt F W (by simp)⟩

example (A : Finset V) (h : A.card = 3) : 0 < avg F W A 3 ∧ avg F W A 4 = 0 :=
  ⟨meanCollisions_three_pos F W h.ge, avg_zero_of_card_lt F W (by omega)⟩

end Erdos530ProjectionMomentsCheck
