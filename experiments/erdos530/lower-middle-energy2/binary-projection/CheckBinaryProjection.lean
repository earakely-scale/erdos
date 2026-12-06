import ErdosSwarm

/-! # Finite examples for the binary projection estimates in Theorem 1 -/

namespace ErdosSwarm.Erdos530BinaryProjection.Fixture

open Finset

abbrev Cube (r : ℕ) := Fin r → ZMod 2

def quadric : Finset (Cube 6) :=
  univ.filter fun x => x 0 * x 1 + x 2 * x 3 + x 4 * x 5 = 1

-- This quadric has 28 points in 64 cells. The finite power bound guarantees
-- at least 15 occupied cells after projection to a four-dimensional target.
theorem quadric_card : quadric.card = 28 := by decide

private theorem fifteen_cells (X : Finset (Cube 6)) (hX : X.card = 28) :
    ∃ L : Cube 6 →ₗ[ZMod 2] Cube 4, Function.Surjective L ∧
      (58975 / 4096 : ℝ) ≤ (X.image L).card ∧ 15 ≤ (X.image L).card := by
  obtain ⟨L, hL, h⟩ := exists_surjective_projection (W := Cube 4) X (by simp [Cube])
  have hc₄ : Fintype.card (Cube 4) = 16 := by norm_num [Cube, ZMod.card]
  have hc₆ : Fintype.card (Cube 6) = 64 := by norm_num [Cube, ZMod.card]
  have hd : (2 ^ (Module.finrank (ZMod 2) (Cube 6) - Module.finrank (ZMod 2) (Cube 4)) : ℕ) = 4 :=
    by norm_num [Cube]
  rw [hc₄, hc₆, hd, hX] at h
  norm_num at h
  have hrat : (58975 / 4096 : ℝ) ≤ (X.image L).card := by linarith only [h]
  have hgt : (14 : ℝ) < (X.image L).card := lt_of_lt_of_le (by norm_num) hrat
  exact ⟨L, hL, hrat, Nat.succ_le_of_lt (by exact_mod_cast hgt)⟩

theorem quadric_projection : ∃ L : Cube 6 →ₗ[ZMod 2] Cube 4, Function.Surjective L ∧
    (58975 / 4096 : ℝ) ≤ (quadric.image L).card ∧ 15 ≤ (quadric.image L).card :=
  fifteen_cells quadric quadric_card

-- On this particular quadric, retaining the first four coordinates fills the target.
def firstFour : Cube 6 →ₗ[ZMod 2] Cube 4 where
  toFun x i := x (Fin.castLE (by decide) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem firstFour_image_card : (quadric.image firstFour).card = 16 := by decide

-- The exponent is one when source and target have equal dimension.
example (X : Finset (Cube 2)) : ∃ L : Cube 2 →ₗ[ZMod 2] Cube 2, Function.Surjective L ∧
    (X.image L).card = X.card := by
  obtain ⟨L, hL, h⟩ := exists_surjective_projection (W := Cube 2) X le_rfl
  have hc : Fintype.card (Cube 2) = 4 := by norm_num [Cube, ZMod.card]
  rw [Nat.sub_self, pow_zero, pow_one, hc] at h
  have hle : (X.card : ℝ) ≤ (X.image L).card := by norm_num at h; linarith
  exact ⟨L, hL, le_antisymm card_image_le (by exact_mod_cast hle)⟩

-- A singleton in dimension zero embeds into a larger target.
example : ∃ L : Cube 0 →ₗ[ZMod 2] Cube 2, 1 ≤ (univ.image L).card := by
  obtain ⟨L, h⟩ := exists_projection (W := Cube 2) (univ : Finset (Cube 0))
  have he : Real.exp (-(1 : ℝ) / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc₀ : Fintype.card (Cube 0) = 1 := by simp [Cube]
  have hc₂ : Fintype.card (Cube 2) = 4 := by norm_num [Cube, ZMod.card]
  rw [card_univ, hc₀, hc₂] at h
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h
  have hp : (0 : ℝ) < ((univ.image L).card : ℝ) := by linarith
  exact ⟨L, by exact_mod_cast hp⟩

-- The exact estimate includes an empty source set and a zero-dimensional target.
example : ∃ L : Cube 3 →ₗ[ZMod 2] Cube 0, Function.Surjective L ∧
    1 - (((∅ : Finset (Cube 3)).image L).card : ℝ) / Fintype.card (Cube 0) ≤
      (1 - ((∅ : Finset (Cube 3)).card : ℝ) / Fintype.card (Cube 3)) ^ (8 : ℕ) := by
  have hd : (2 ^ (Module.finrank (ZMod 2) (Cube 3) - Module.finrank (ZMod 2) (Cube 0)) : ℕ) = 8 :=
    by norm_num [Cube]
  simpa only [hd] using
    exists_surjective_projection (W := Cube 0) (∅ : Finset (Cube 3)) (by simp [Cube])

#print axioms quadric_card
#print axioms quadric_projection
#print axioms firstFour_image_card
#print axioms ErdosSwarm.Erdos530BinaryProjection.sum_card_missing_shear
#print axioms ErdosSwarm.Erdos530BinaryProjection.expect_shear_missing
#print axioms ErdosSwarm.Erdos530BinaryProjection.exists_shear
#print axioms ErdosSwarm.Erdos530BinaryProjection.exists_surjective_projection
#print axioms ErdosSwarm.Erdos530BinaryProjection.exists_projection

end ErdosSwarm.Erdos530BinaryProjection.Fixture
