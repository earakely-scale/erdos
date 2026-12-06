import ErdosSwarm.Erdos91Six

/-!
# Two optimal seven-point sets for Erdős #91

The regular heptagon has three chord lengths. The regular hexagon together with its center
has squared distances `1, 3, 4`. Both attain the planar lower bound of three distances.
Every heptagon vertex sees all three lengths, while the wheel center sees just one.

Formal Conjectures attributes seven-point nonuniqueness to P. Erdős, *Some combinatorial
and metric problems in geometry* (1987), p. 171.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

namespace Heptagon

noncomputable def radius : ℝ := 1 / (2 * Real.sin (Real.pi / 7))

private lemma radius_pos : 0 < radius := by
  have := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 7 by positivity)
    (show Real.pi / 7 < Real.pi by linarith [Real.pi_pos])
  unfold radius
  positivity

private noncomputable def angle (k : Fin 7) : ℝ := 2 * Real.pi * k.val / 7

/-- The vertices, with the same translation as in Formal Conjectures' `circleSeven`. -/
noncomputable def vertex (k : Fin 7) : ℝ² :=
  !₂[radius * Real.cos (angle k) + radius * Real.cos (Real.pi / 7),
    radius * Real.sin (angle k) + radius * Real.sin (4 * Real.pi / 7)]

/-- The chord formula `2r sin(πk/7)` for gaps of `k ≤ 7` edges. -/
noncomputable def chord (k : ℕ) : ℝ := 2 * radius * Real.sin (Real.pi * k / 7)

/-- The number of edges in the shorter boundary arc between two vertices. -/
def separation (i j : Fin 7) : Fin 4 :=
  ⟨min (Nat.dist i j) (7 - Nat.dist i j), by omega⟩

private lemma dist_of_le {i j : Fin 7} (hij : i.val ≤ j.val) :
    dist (vertex i) (vertex j) = chord (j.val - i.val) := by
  let t := Real.pi * ((j.val - i.val : ℕ) : ℝ) / 7
  have hangle : angle j - angle i = 2 * t := by
    dsimp [angle, t]
    rw [Nat.cast_sub hij]
    ring
  have hcos := Real.cos_sub (angle j) (angle i)
  rw [hangle, Real.cos_two_mul_eq_one_sub] at hcos
  have hk : ((j.val - i.val : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show j.val - i.val ≤ 7 by omega)
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [t]; positivity)
    (by dsimp [t]; linarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le])
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by positivity [radius_pos]) hsin)).mp
  rw [dist_sq_eq]
  -- The translation cancels from both coordinate differences.
  change (_ + _ - (_ + _)) ^ 2 + (_ + _ - (_ + _)) ^ 2 = (2 * radius * Real.sin t) ^ 2
  linear_combination radius ^ 2 * (Real.sin_sq_add_cos_sq (angle i) +
    Real.sin_sq_add_cos_sq (angle j) + 2 * hcos)

private lemma chord_shorter {k : ℕ} (hk : k ≤ 7) : chord (min k (7 - k)) = chord k := by
  rcases le_total k (7 - k) with h | h
  · rw [min_eq_left h]
  simp only [min_eq_right h, chord, Nat.cast_sub hk, Nat.cast_ofNat]
  rw [show Real.pi * (7 - (k : ℝ)) / 7 = Real.pi - Real.pi * k / 7 by ring,
    Real.sin_pi_sub]

/-- Pairwise distances depend only on cyclic separation. -/
theorem dist_vertex (i j : Fin 7) : dist (vertex i) (vertex j) = chord (separation i j).val := by
  change _ = chord (min (Nat.dist i j) (7 - Nat.dist i j))
  rw [chord_shorter (show Nat.dist i j ≤ 7 by unfold Nat.dist; omega)]
  rcases le_total i.val j.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, dist_of_le h]
  · rw [Nat.dist_eq_sub_of_le_right h, dist_comm, dist_of_le h]

private lemma chord_strictMono : StrictMono (fun k : Fin 4 => chord k.val) := by
  intro i j hij
  have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num) radius_pos)
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
  · exact le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
  · linarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le, Real.pi_pos]
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij : (i.val : ℝ) < j.val)
      Real.pi_pos) (by norm_num)

private noncomputable def chordEmbedding : Fin 4 ↪ ℝ :=
  ⟨fun k => chord k.val, chord_strictMono.injective⟩

private noncomputable def vertexEmbedding : Fin 7 ↪ ℝ² where
  toFun := vertex
  inj' := by
    intro i j h
    apply (show ∀ a b : Fin 7, separation a b = 0 → a = b from by decide) i j
    apply chordEmbedding.injective
    change chord (separation i j).val = chord 0
    rw [← dist_vertex, h, dist_self]
    simp [chord]

private lemma circleSeven_eq_map : circleSeven = Finset.univ.map vertexEmbedding := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_map.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
  · intro hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩

/-- The three distinct chord lengths of the heptagon. -/
noncomputable def lengths : Finset ℝ := {chord 1, chord 2, chord 3}

private lemma lengths_eq_map : lengths = ({1, 2, 3} : Finset (Fin 4)).map chordEmbedding := by
  rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  rfl

theorem lengths_card : lengths.card = 3 := by rw [lengths_eq_map, Finset.card_map]; decide

private lemma lengths_from_vertex [DecidableEq ℝ²] (i : Fin 7) :
    (circleSeven.erase (vertex i)).image (fun q => dist q (vertex i)) = lengths := by
  classical
  rw [circleSeven_eq_map]
  change ((Finset.univ.map vertexEmbedding).erase (vertexEmbedding i)).image _ = _
  rw [← Finset.map_erase]
  have hsep : ∀ k : Fin 7, ((Finset.univ.erase k).image fun j => separation j k) = {1, 2, 3} := by
    decide
  rw [lengths_eq_map, ← hsep i]
  simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def]
  exact Finset.image_congr (fun j _ => dist_vertex j i)

end Heptagon

open Heptagon

theorem circleSeven_card : circleSeven.card = 7 := by simp [circleSeven_eq_map]

/-- Every vertex sees all three chord lengths. -/
theorem circleSeven_distinctDistancesFrom {p : ℝ²} (hp : p ∈ circleSeven) :
    distinctDistancesFrom circleSeven p = 3 := by
  rw [circleSeven_eq_map] at hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
  exact (congrArg Finset.card (@lengths_from_vertex (Classical.decEq _) i)).trans lengths_card

theorem circleSeven_distanceSet : distanceSet circleSeven = lengths := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    rw [circleSeven_eq_map] at hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    rw [← lengths_from_vertex j]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, rfl⟩
  · intro hr
    rw [← lengths_from_vertex 0] at hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    apply dist_mem_distanceSet hp _ hne
    rw [circleSeven_eq_map]
    exact Finset.mem_map_of_mem vertexEmbedding (Finset.mem_univ 0)

private def wheelSites : Finset (ℤ × ℤ) := insert (2, 1) hexagonSites

private lemma gridPoint_pair (a b : ℤ) :
    gridPoint (a, b) = !₂[(a : ℝ) / 2, (b : ℝ) * (Real.sqrt 3 / 2)] := rfl

private lemma wheelSeven_eq_map : wheelSeven = wheelSites.map gridPoint := by
  unfold wheelSeven wheelSites hexagonSites
  simp only [Finset.map_insert, Finset.map_singleton]
  norm_num [gridPoint_pair, show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring]

theorem wheelSeven_card : wheelSeven.card = 7 := by
  rw [wheelSeven_eq_map, Finset.card_map]
  decide

theorem wheelSeven_distances :
    ((distanceSet wheelSeven).image (fun d => d ^ 2) = {1, 3, 4}) ∧
      distinctDistances wheelSeven = 3 := by
  rw [wheelSeven_eq_map]
  exact distances_of_gridWeights (by decide)

/-- The wheel center sees one distance among the six outer vertices. -/
theorem wheelSeven_distinctDistancesFrom_center :
    distinctDistancesFrom wheelSeven (!₂[1, Real.sqrt 3 / 2]) = 1 := by
  have hc : gridPoint (2, 1) = !₂[1, Real.sqrt 3 / 2] := by norm_num [gridPoint_pair]
  rw [wheelSeven_eq_map, ← hc, distinctDistancesFrom_grid]
  decide

theorem minimalDistinctDistances_seven : minimalDistinctDistances ℝ² 7 = 3 := by
  unfold minimalDistinctDistances
  apply le_antisymm
  · exact Nat.sInf_le ⟨wheelSeven, wheelSeven_card, wheelSeven_distances.2⟩
  · refine le_csInf ⟨3, wheelSeven, wheelSeven_card, wheelSeven_distances.2⟩ ?_
    rintro m ⟨A, hA, rfl⟩
    exact three_le_distinctDistances (by omega)

theorem circleSeven_optimal : IsOptimal circleSeven 7 :=
  ⟨circleSeven_card, (congrArg Finset.card circleSeven_distanceSet).trans
    (lengths_card.trans minimalDistinctDistances_seven.symm)⟩

theorem wheelSeven_optimal : IsOptimal wheelSeven 7 :=
  ⟨wheelSeven_card, wheelSeven_distances.2.trans minimalDistinctDistances_seven.symm⟩

theorem not_dilationEquivSimilar_circleSeven_wheelSeven :
    ¬ DilationEquivSimilar circleSeven wheelSeven := by
  intro h
  have hc : (!₂[1, Real.sqrt 3 / 2] : ℝ²) ∈ wheelSeven := by simp [wheelSeven]
  obtain ⟨p, hp, heq⟩ := exists_distinctDistancesFrom_eq_of_similar h hc
  rw [circleSeven_distinctDistancesFrom hp, wheelSeven_distinctDistancesFrom_center] at heq
  contradiction

/-- The regular heptagon and the wheel give two similarity classes of seven-point minimizers. -/
theorem not_uniqueMinimizer_seven : ¬ UniqueMinimizer 7 := fun h =>
  not_dilationEquivSimilar_circleSeven_wheelSeven (h _ _ circleSeven_optimal wheelSeven_optimal)

end ErdosSwarm.Erdos91
