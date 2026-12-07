import ErdosSwarm.Erdos91Six

/-!
# Two non-similar four-distance sets of eight points and of nine points (Erdős #91)

**Nonagon.** The regular nonagon has the four chord lengths `2 sin(πk/9)`, `k = 1, …, 4`.
Deleting one vertex keeps all four: a vertex `i` meets separation `k` at both `i ± k`, and the
deletion removes at most one of them. So the nonagon and the nonagon minus a vertex are
four-distance sets of nine and eight points in which every point sees all four distances.

**Lattice.** On the triangular lattice (`gridPoint`, units `1/2` and `√3/2`), take the wheel:
the center `(2, 1)` and its six unit neighbours `hexagonSites`. Add the site `(5, 2)` for eight
points, and also `(5, 0)` for nine points. These are the lattice points `e₁ + e₂` and `2e₁ − e₂`
relative to the center, both of squared length `3`, at squared distance `3` from each other.
Four times the squared distances (`gridWeight`) are `{4, 12, 16, 28}`, so the squared distances
are `{1, 3, 4, 7}`, and the center sees only two of them.

A dilation preserves the number of distances seen from a point
(`exists_distinctDistancesFrom_eq_of_similar`). So neither nonagon set is similar to the lattice
set of the same size.

These witnesses come from the plan in the swarm's Erdős #91 thread (cx-north-wren), checked
there by exact computation. With the lower bound `8 ≤ |A| → 4 ≤ distinctDistances A`, a separate
step, they give `minimalDistinctDistances ℝ² 8 = minimalDistinctDistances ℝ² 9 = 4` and the
nonuniqueness at eight and nine points.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

namespace Nonagon

private noncomputable def angle (k : Fin 9) : ℝ := 2 * Real.pi * k.val / 9

/-- The vertices of the regular nonagon inscribed in the unit circle. -/
noncomputable def vertex (k : Fin 9) : ℝ² := !₂[Real.cos (angle k), Real.sin (angle k)]

/-- The chord formula `2 sin(πk/9)` for gaps of `k ≤ 9` edges. -/
noncomputable def chord (k : ℕ) : ℝ := 2 * Real.sin (Real.pi * k / 9)

/-- The number of edges in the shorter boundary arc between two vertices. -/
def separation (i j : Fin 9) : Fin 5 :=
  ⟨min (Nat.dist i j) (9 - Nat.dist i j), by omega⟩

private lemma dist_of_le {i j : Fin 9} (hij : i.val ≤ j.val) :
    dist (vertex i) (vertex j) = chord (j.val - i.val) := by
  let t := Real.pi * ((j.val - i.val : ℕ) : ℝ) / 9
  have hangle : angle j - angle i = 2 * t := by
    dsimp [angle, t]
    rw [Nat.cast_sub hij]
    ring
  have hcos := Real.cos_sub (angle j) (angle i)
  rw [hangle, Real.cos_two_mul_eq_one_sub] at hcos
  have hk : ((j.val - i.val : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show j.val - i.val ≤ 9 by omega)
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [t]; positivity)
    (by dsimp [t]; linarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le])
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) hsin)).mp
  rw [dist_sq_eq]
  change (Real.cos (angle i) - Real.cos (angle j)) ^ 2 +
    (Real.sin (angle i) - Real.sin (angle j)) ^ 2 = (2 * Real.sin t) ^ 2
  linear_combination Real.sin_sq_add_cos_sq (angle i) + Real.sin_sq_add_cos_sq (angle j) + 2 * hcos

private lemma chord_shorter {k : ℕ} (hk : k ≤ 9) : chord (min k (9 - k)) = chord k := by
  rcases le_total k (9 - k) with h | h
  · rw [min_eq_left h]
  simp only [min_eq_right h, chord, Nat.cast_sub hk, Nat.cast_ofNat]
  rw [show Real.pi * (9 - (k : ℝ)) / 9 = Real.pi - Real.pi * k / 9 by ring, Real.sin_pi_sub]

/-- Pairwise distances depend only on cyclic separation. -/
theorem dist_vertex (i j : Fin 9) : dist (vertex i) (vertex j) = chord (separation i j).val := by
  change _ = chord (min (Nat.dist i j) (9 - Nat.dist i j))
  rw [chord_shorter (show Nat.dist i j ≤ 9 by unfold Nat.dist; omega)]
  rcases le_total i.val j.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, dist_of_le h]
  · rw [Nat.dist_eq_sub_of_le_right h, dist_comm, dist_of_le h]

private lemma chord_strictMono : StrictMono (fun k : Fin 5 => chord k.val) := by
  intro i j hij
  have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2)
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
  · exact le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
  · linarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le, Real.pi_pos]
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij : (i.val : ℝ) < j.val)
      Real.pi_pos) (by norm_num)

/-- The chord lengths across `0, …, 4` edges are distinct. -/
noncomputable def chordEmbedding : Fin 5 ↪ ℝ :=
  ⟨fun k => chord k.val, chord_strictMono.injective⟩

/-- The nonagon's vertices are distinct. -/
noncomputable def vertexEmbedding : Fin 9 ↪ ℝ² where
  toFun := vertex
  inj' := by
    intro i j h
    apply (show ∀ a b : Fin 9, separation a b = 0 → a = b from by decide) i j
    apply chordEmbedding.injective
    change chord (separation i j).val = chord 0
    rw [← dist_vertex, h, dist_self]
    simp [chord]

private lemma distanceSet_map (s : Finset (Fin 9)) :
    distanceSet (s.map vertexEmbedding) =
      (s.offDiag.image fun pq => separation pq.1 pq.2).map chordEmbedding := by
  ext r
  simp only [distanceSet, Finset.map_eq_image chordEmbedding, Finset.image_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, fun h => hne (congrArg vertexEmbedding h)⟩,
      (dist_vertex i j).symm⟩
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hij
    exact ⟨(vertexEmbedding i, vertexEmbedding j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_map_of_mem _ hi, Finset.mem_map_of_mem _ hj, vertexEmbedding.injective.ne hne⟩,
      dist_vertex i j⟩

/-- The number of distinct distances among nonagon vertices is the number of separations. -/
theorem distinctDistances_map (s : Finset (Fin 9)) :
    distinctDistances (s.map vertexEmbedding) =
      (s.offDiag.image fun pq => separation pq.1 pq.2).card := by
  rw [distinctDistances, distanceSet_map, Finset.card_map]

/-- Count distances from a vertex by counting the separations from it. -/
theorem distinctDistancesFrom_map (s : Finset (Fin 9)) (i : Fin 9) :
    distinctDistancesFrom (s.map vertexEmbedding) (vertexEmbedding i) =
      ((s.erase i).image fun j => separation j i).card := by
  let : DecidableEq ℝ² := Classical.decEq _
  rw [distinctDistancesFrom, ← Finset.map_erase]
  calc
    _ = (((s.erase i).image fun j => separation j i).map chordEmbedding).card := by
      simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def]
      exact congrArg Finset.card (Finset.image_congr fun j _ => dist_vertex j i)
    _ = _ := Finset.card_map _

/-- All nine vertices. -/
def nineSites : Finset (Fin 9) := Finset.univ

/-- The nonagon minus its last vertex. -/
def eightSites : Finset (Fin 9) := Finset.univ.erase 8

end Nonagon

open Nonagon

/-- The regular nonagon inscribed in the unit circle. -/
noncomputable def nonagonNine : Finset ℝ² := nineSites.map vertexEmbedding

/-- The regular nonagon minus one vertex. -/
noncomputable def nonagonEight : Finset ℝ² := eightSites.map vertexEmbedding

theorem nonagonNine_card : nonagonNine.card = 9 := by
  rw [nonagonNine, Finset.card_map]
  decide

theorem nonagonEight_card : nonagonEight.card = 8 := by
  rw [nonagonEight, Finset.card_map]
  decide

theorem nonagonNine_distinctDistances : distinctDistances nonagonNine = 4 := by
  rw [nonagonNine, distinctDistances_map]
  decide

theorem nonagonEight_distinctDistances : distinctDistances nonagonEight = 4 := by
  rw [nonagonEight, distinctDistances_map]
  decide

/-- Every vertex of the nonagon sees all four chord lengths. -/
theorem nonagonNine_distinctDistancesFrom {p : ℝ²} (hp : p ∈ nonagonNine) :
    distinctDistancesFrom nonagonNine p = 4 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  rw [nonagonNine, distinctDistancesFrom_map]
  exact (show ∀ i ∈ nineSites, ((nineSites.erase i).image fun j => separation j i).card = 4
    from by decide) i hi

/-- Every point of the nonagon minus a vertex still sees all four chord lengths. -/
theorem nonagonEight_distinctDistancesFrom {p : ℝ²} (hp : p ∈ nonagonEight) :
    distinctDistancesFrom nonagonEight p = 4 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  rw [nonagonEight, distinctDistancesFrom_map]
  exact (show ∀ i ∈ eightSites, ((eightSites.erase i).image fun j => separation j i).card = 4
    from by decide) i hi

/-- The wheel `(2, 1)` + `hexagonSites` with the site `(5, 2)` of squared distance `3` from the
center. -/
def latticeEightSites : Finset (ℤ × ℤ) := insert (5, 2) (insert (2, 1) hexagonSites)

/-- `latticeEightSites` with the site `(5, 0)`, at squared distance `3` from `(2, 1)` and
from `(5, 2)`. -/
def latticeNineSites : Finset (ℤ × ℤ) := insert (5, 0) latticeEightSites

/-- The triangular-lattice wheel plus one site of squared radius `3`. -/
noncomputable def latticeEight : Finset ℝ² := latticeEightSites.map gridPoint

/-- The triangular-lattice wheel plus two adjacent sites of squared radius `3`. -/
noncomputable def latticeNine : Finset ℝ² := latticeNineSites.map gridPoint

theorem latticeEight_card : latticeEight.card = 8 := by
  rw [latticeEight, Finset.card_map]
  decide

theorem latticeNine_card : latticeNine.card = 9 := by
  rw [latticeNine, Finset.card_map]
  decide

/-- Four times the squared distances of `latticeEight` are `4, 12, 16, 28`. -/
theorem latticeEight_gridWeights :
    (latticeEightSites.offDiag.image fun pq => gridWeight pq.1 pq.2) = {4, 12, 16, 28} := by
  decide

/-- Four times the squared distances of `latticeNine` are `4, 12, 16, 28`. -/
theorem latticeNine_gridWeights :
    (latticeNineSites.offDiag.image fun pq => gridWeight pq.1 pq.2) = {4, 12, 16, 28} := by
  decide

theorem latticeEight_distinctDistances : distinctDistances latticeEight = 4 := by
  rw [latticeEight, distinctDistances_grid, latticeEight_gridWeights]
  decide

theorem latticeNine_distinctDistances : distinctDistances latticeNine = 4 := by
  rw [latticeNine, distinctDistances_grid, latticeNine_gridWeights]
  decide

/-- The wheel center sees two distances in `latticeEight`. -/
theorem latticeEight_distinctDistancesFrom_center :
    distinctDistancesFrom latticeEight (gridPoint (2, 1)) = 2 := by
  rw [latticeEight, distinctDistancesFrom_grid]
  decide

/-- The wheel center sees two distances in `latticeNine`. -/
theorem latticeNine_distinctDistancesFrom_center :
    distinctDistancesFrom latticeNine (gridPoint (2, 1)) = 2 := by
  rw [latticeNine, distinctDistancesFrom_grid]
  decide

theorem not_dilationEquivSimilar_nonagonEight_latticeEight :
    ¬ DilationEquivSimilar nonagonEight latticeEight := by
  intro h
  obtain ⟨p, hp, heq⟩ := exists_distinctDistancesFrom_eq_of_similar h
    (Finset.mem_map_of_mem gridPoint (by decide : ((2, 1) : ℤ × ℤ) ∈ latticeEightSites))
  rw [nonagonEight_distinctDistancesFrom hp, latticeEight_distinctDistancesFrom_center] at heq
  contradiction

theorem not_dilationEquivSimilar_nonagonNine_latticeNine :
    ¬ DilationEquivSimilar nonagonNine latticeNine := by
  intro h
  obtain ⟨p, hp, heq⟩ := exists_distinctDistancesFrom_eq_of_similar h
    (Finset.mem_map_of_mem gridPoint (by decide : ((2, 1) : ℤ × ℤ) ∈ latticeNineSites))
  rw [nonagonNine_distinctDistancesFrom hp, latticeNine_distinctDistancesFrom_center] at heq
  contradiction

/-- Two non-similar eight-point sets with four distinct distances each. -/
theorem exists_dissimilar_eight :
    ∃ A B : Finset ℝ², A.card = 8 ∧ B.card = 8 ∧ distinctDistances A = 4 ∧
      distinctDistances B = 4 ∧ ¬ Erdos91.DilationEquivSimilar A B :=
  ⟨nonagonEight, latticeEight, nonagonEight_card, latticeEight_card,
    nonagonEight_distinctDistances, latticeEight_distinctDistances,
    not_dilationEquivSimilar_nonagonEight_latticeEight⟩

/-- Two non-similar nine-point sets with four distinct distances each. -/
theorem exists_dissimilar_nine :
    ∃ A B : Finset ℝ², A.card = 9 ∧ B.card = 9 ∧ distinctDistances A = 4 ∧
      distinctDistances B = 4 ∧ ¬ Erdos91.DilationEquivSimilar A B :=
  ⟨nonagonNine, latticeNine, nonagonNine_card, latticeNine_card,
    nonagonNine_distinctDistances, latticeNine_distinctDistances,
    not_dilationEquivSimilar_nonagonNine_latticeNine⟩

end ErdosSwarm.Erdos91
