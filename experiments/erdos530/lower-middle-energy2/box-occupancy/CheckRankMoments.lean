import ErdosSwarm

/-!
# Exact projection moments from the root import

The numerical check counts the monochromatic triples directly for all 81
maps of the ternary plane, then recovers the rank-one count using the
rank correction formula. Triples of rank one are exactly collinear triples.
-/

namespace CheckRankMoments

open Finset ErdosSwarm.Erdos530Monochromatic ErdosSwarm.Erdos530ProjectionMoments
  ErdosSwarm.Erdos530RankMoments

section

variable (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (V →ₗ[F] W)] [DecidableEq W]

example {T : Finset V} (hT : T.Nonempty) :
    Fintype.card W ^ Module.finrank F (vectorSpan F (T : Set V)) *
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card =
      Fintype.card (V →ₗ[F] W) :=
  pow_mul_card_colliding_maps F W hT

example (v : V) : collisionWeight F W ({v} : Finset V) = 1 := by
  rw [collisionWeight_eq_one_div_pow F W (singleton_nonempty v),
    (affineRank_eq_zero_iff F _).mpr (by simp)]
  simp

-- The full-rank probability for an affinely independent set of any positive size.
example {T : Finset V} (hT : T.Nonempty) (hi : AffineIndependent F (fun t : T => (t : V))) :
    collisionWeight F W T = 1 / (Fintype.card W : ℝ) ^ (T.card - 1) := by
  let : Nonempty T := hT.to_subtype
  have hr : Set.range (fun t : T => (t : V)) = (T : Set V) := Subtype.range_coe
  have hdim := hi.finrank_vectorSpan_add_one
  rw [hr, Fintype.card_coe] at hdim
  rw [collisionWeight_eq_one_div_pow F W hT, affineRank]
  congr 2
  omega

private theorem triple_rank_one_iff {T : Finset V} (hT : T.card = 3) :
    affineRank F T = 1 ↔ Collinear F (T : Set V) := by
  let : FiniteDimensional F (vectorSpan F (T : Set V)) :=
    finiteDimensional_vectorSpan_of_finite F T.finite_toSet
  have hzero : affineRank F T ≠ 0 := by simp [affineRank_eq_zero_iff, hT]
  rw [collinear_iff_finrank_le_one]
  change affineRank F T = 1 ↔ affineRank F T ≤ 1
  omega

example {T : Finset V} (hT : T.card = 3) (hc : Collinear F (T : Set V)) :
    collisionWeight F W T = 1 / (Fintype.card W : ℝ) := by
  rw [collisionWeight_eq_one_div_pow F W (card_pos.mp (by omega)),
    (triple_rank_one_iff F hT).mpr hc, pow_one]

variable [DecidableEq V]

example (A : Finset V) {j : ℕ} (hj : 0 < j) :
    meanCollisions F W A j / Fintype.card W =
      (A.card.choose j : ℝ) / (Fintype.card W : ℝ) ^ j +
        ∑ d ∈ range (j - 1), (rankCount F A j d : ℝ) *
          (1 / (Fintype.card W : ℝ) ^ (d + 1) - 1 / (Fintype.card W : ℝ) ^ j) :=
  meanCollisions_div_card_eq_correction F W A hj

example {A : Finset V} {j : ℕ} (hj : A.card < j) :
    meanCollisions F W A j / Fintype.card W = 0 ∧ ∀ d, rankCount F A j d = 0 := by
  have hcounts (d : ℕ) : rankCount F A j d = 0 := by
    simp [rankCount, powersetCard_eq_empty.mpr hj]
  refine ⟨?_, hcounts⟩
  rw [meanCollisions_div_card_eq_correction F W A (by omega : 0 < j)]
  simp [Nat.choose_eq_zero_of_lt hj, hcounts]

end

private abbrev K := ZMod 3
private abbrev Plane := K × K
private def sample : Finset Plane := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}

-- A map is specified by the images of the two coordinate vectors.
private def mapsByColumns : (Plane × Plane) ≃ (Plane →ₗ[K] Plane) :=
  let e := (LinearMap.ringLmapEquivSelf K K Plane).symm.toEquiv
  (e.prodCongr e).trans (LinearMap.coprodEquiv K).toEquiv

private instance : Fintype (Plane →ₗ[K] Plane) := Fintype.ofEquiv _ mapsByColumns

private theorem totalTriples :
    ∑ ab : Plane × Plane, (monoSubsets sample (mapsByColumns ab) 3).card = 44 := by
  change ∑ ab : Plane × Plane,
    (monoSubsets sample (fun v => v.1 • ab.1 + v.2 • ab.2) 3).card = 44
  decide +kernel

private theorem sample_mean : meanCollisions K Plane sample 3 = 44 / 81 := by
  unfold meanCollisions
  rw [← mapsByColumns.sum_comp, ← Nat.cast_sum, totalTriples, ← Fintype.card_congr mapsByColumns]
  norm_num [Fintype.card_prod, ZMod.card]

example : meanCollisions K Plane sample 3 / Fintype.card Plane = 44 / 729 := by
  rw [sample_mean, show Fintype.card Plane = 9 by decide]
  norm_num

private theorem sample_rank_one : rankCount K sample 3 1 = 3 := by
  have h := meanCollisions_div_card_eq_correction K Plane sample (by decide : 0 < 3)
  rw [sample_mean, show Fintype.card Plane = 9 by decide, show sample.card = 6 by decide] at h
  norm_num [sum_range_succ, rankCount_zero_of_one_lt K sample (by decide : 1 < 3),
    Nat.choose] at h
  exact_mod_cast (show (rankCount K sample 3 1 : ℝ) = 3 by linarith)

-- Each line triple collides for nine maps. Each full-rank triple collides
-- for the zero map alone, accounting for all 3·9 + 17 = 44 collisions.
example : rankCount K sample 3 1 = 3 ∧ rankCount K sample 3 2 = 17 ∧
    meanCollisions K Plane sample 3 = 44 / 81 := by
  refine ⟨sample_rank_one, ?_, sample_mean⟩
  have h := sum_rankCount_mul K sample (by decide : 0 < 3) (fun _ => 1)
  norm_num [sum_range_succ, rankCount_zero_of_one_lt K sample (by decide : 1 < 3),
    sample_rank_one, show sample.card = 6 by decide, Nat.choose] at h
  exact_mod_cast (show (rankCount K sample 3 2 : ℝ) = 17 by linarith)

end CheckRankMoments
