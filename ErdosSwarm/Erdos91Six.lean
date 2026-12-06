import ErdosSwarm.Erdos91TwoDistances

/-!
# Two optimal six-point sets for Erdős #91

Replacing one vertex of a unit regular hexagon by its center gives a second six-point
set with the same squared distances `1, 3, 4`. Every vertex of the hexagon sees all three
distances. The center in the second set sees only one. A dilation preserves the number of
distances seen from a point.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Integer coordinates in units of `1/2` horizontally and `√3/2` vertically. -/
noncomputable def gridPoint : (ℤ × ℤ) ↪ ℝ² where
  toFun p := !₂[(p.1 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]
  inj' := by
    intro p q h
    have hx := congrArg (fun v : ℝ² => v 0) h
    have hy := congrArg (fun v : ℝ² => v 1) h
    apply Prod.ext
    · exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hx
    · exact_mod_cast mul_right_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0) hy

/-- Grid coordinates of the six vertices around the center `(2, 1)`. -/
def hexagonSites : Finset (ℤ × ℤ) :=
  {(4, 1), (3, 2), (1, 2), (0, 1), (1, 0), (3, 0)}

private def centeredSites : Finset (ℤ × ℤ) := insert (2, 1) (hexagonSites.erase (3, 0))

/-- The six vertices of a regular hexagon of side one. -/
noncomputable def hexagonSix : Finset ℝ² := hexagonSites.map gridPoint

/-- The center and five consecutive vertices of the same hexagon. -/
noncomputable def centeredSix : Finset ℝ² := centeredSites.map gridPoint

theorem hexagonSix_card : hexagonSix.card = 6 := by
  rw [hexagonSix, Finset.card_map]
  decide

theorem centeredSix_card : centeredSix.card = 6 := by
  rw [centeredSix, Finset.card_map]
  decide

/-- Four times the squared Euclidean distance, computed in integer coordinates. -/
def gridWeight (p q : ℤ × ℤ) : ℕ :=
  ((p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2).toNat

private noncomputable def gridLength : ℕ ↪ ℝ where
  toFun n := Real.sqrt ((n : ℝ) / 4)
  inj' := by
    intro m n h
    have eq := (Real.sqrt_inj (by positivity : 0 ≤ (m : ℝ) / 4) (by positivity)).mp h
    exact_mod_cast (div_left_inj' (by norm_num : (4 : ℝ) ≠ 0)).mp eq

private lemma dist_grid (p q : ℤ × ℤ) :
    dist (gridPoint p) (gridPoint q) = gridLength (gridWeight p q) := by
  have h : dist (gridPoint p) (gridPoint q) ^ 2 = (gridWeight p q : ℝ) / 4 := by
    rw [dist_sq_eq]
    change ((p.1 : ℝ) / 2 - (q.1 : ℝ) / 2) ^ 2 +
      ((p.2 : ℝ) * (Real.sqrt 3 / 2) - (q.2 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 = _
    unfold gridWeight
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by positivity)]
    push_cast
    linear_combination ((p.2 : ℝ) - q.2) ^ 2 / 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change _ = Real.sqrt _
  rw [← h, Real.sqrt_sq dist_nonneg]

private lemma distanceSet_grid (s : Finset (ℤ × ℤ)) :
    distanceSet (s.map gridPoint) =
      (s.offDiag.image fun pq => gridWeight pq.1 pq.2).map gridLength := by
  ext r
  simp only [distanceSet, Finset.map_eq_image gridLength, Finset.image_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, fun h => hne (congrArg gridPoint h)⟩,
      (dist_grid p q).symm⟩
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact ⟨(gridPoint p, gridPoint q), Finset.mem_offDiag.mpr
      ⟨Finset.mem_map_of_mem _ hp, Finset.mem_map_of_mem _ hq, gridPoint.injective.ne hne⟩,
      dist_grid p q⟩

/-- The number of distinct distances on the grid is the number of distinct integer weights. -/
theorem distinctDistances_grid (s : Finset (ℤ × ℤ)) :
    distinctDistances (s.map gridPoint) = (s.offDiag.image fun pq => gridWeight pq.1 pq.2).card := by
  rw [distinctDistances, distanceSet_grid, Finset.card_map]

/-- Grid weights `4, 12, 16` give exactly the three squared Euclidean distances `1, 3, 4`. -/
lemma distances_of_gridWeights {s : Finset (ℤ × ℤ)}
    (h : (s.offDiag.image fun pq => gridWeight pq.1 pq.2) = {4, 12, 16}) :
    ((distanceSet (s.map gridPoint)).image (fun d => d ^ 2) = {1, 3, 4}) ∧
      distinctDistances (s.map gridPoint) = 3 := by
  rw [distinctDistances, distanceSet_grid, h, Finset.card_map]
  constructor
  · norm_num [Finset.map_eq_image, gridLength, Finset.image_insert, Finset.image_singleton, div_pow]
  · decide

theorem hexagonSix_distances :
    ((distanceSet hexagonSix).image (fun d => d ^ 2) = {1, 3, 4}) ∧
      distinctDistances hexagonSix = 3 :=
  distances_of_gridWeights (s := hexagonSites) (by decide)

theorem centeredSix_distances :
    ((distanceSet centeredSix).image (fun d => d ^ 2) = {1, 3, 4}) ∧
      distinctDistances centeredSix = 3 :=
  distances_of_gridWeights (s := centeredSites) (by decide)

theorem minimalDistinctDistances_six : minimalDistinctDistances ℝ² 6 = 3 := by
  unfold minimalDistinctDistances
  apply le_antisymm
  · exact Nat.sInf_le ⟨hexagonSix, hexagonSix_card, hexagonSix_distances.2⟩
  · refine le_csInf ⟨3, hexagonSix, hexagonSix_card, hexagonSix_distances.2⟩ ?_
    rintro m ⟨A, hA, rfl⟩
    exact three_le_distinctDistances hA.ge

theorem hexagonSix_optimal : IsOptimal hexagonSix 6 :=
  ⟨hexagonSix_card, hexagonSix_distances.2.trans minimalDistinctDistances_six.symm⟩

theorem centeredSix_optimal : IsOptimal centeredSix 6 :=
  ⟨centeredSix_card, centeredSix_distances.2.trans minimalDistinctDistances_six.symm⟩

/-- Count distances from a grid point by counting the weights from its site. -/
lemma distinctDistancesFrom_grid (s : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    distinctDistancesFrom (s.map gridPoint) (gridPoint p) =
      ((s.erase p).image fun q => gridWeight q p).card := by
  let : DecidableEq ℝ² := Classical.decEq _
  rw [distinctDistancesFrom, ← Finset.map_erase]
  calc
    _ = (((s.erase p).image fun q => gridWeight q p).map gridLength).card := by
      simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, dist_grid]
    _ = _ := Finset.card_map _

/-- Each vertex of the regular hexagon sees all three distances. -/
theorem hexagonSix_distinctDistancesFrom {p : ℝ²} (hp : p ∈ hexagonSix) :
    distinctDistancesFrom hexagonSix p = 3 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  rw [hexagonSix, distinctDistancesFrom_grid]
  exact (show ∀ i ∈ hexagonSites, ((hexagonSites.erase i).image fun j => gridWeight j i).card = 3
    from by decide) i hi

/-- The center sees a single distance among the other five points. -/
theorem centeredSix_equidistant_center :
    ∃ c ∈ centeredSix, distinctDistancesFrom centeredSix c = 1 := by
  refine ⟨gridPoint (2, 1), Finset.mem_map_of_mem _ (by decide : (2, 1) ∈ centeredSites), ?_⟩
  rw [centeredSix, distinctDistancesFrom_grid]
  decide

/-- Dilation multiplies all distances from a point by the same positive factor. -/
theorem distinctDistancesFrom_dilation (f : ℝ² ≃ᵈ ℝ²) (A : Finset ℝ²) (p : ℝ²) :
    distinctDistancesFrom (A.map f.toEquiv.toEmbedding) (f p) = distinctDistancesFrom A p := by
  let : DecidableEq ℝ² := Classical.decEq _
  let scale : ℝ ↪ ℝ := ⟨fun r => (Dilation.ratio f : ℝ) * r,
    mul_right_injective₀ (by exact_mod_cast Dilation.ratio_ne_zero f)⟩
  unfold distinctDistancesFrom
  change (((A.map f.toEquiv.toEmbedding).erase (f.toEquiv.toEmbedding p)).image
    (fun q => dist q (f p))).card = _
  rw [← Finset.map_erase]
  calc
    _ = (((A.erase p).image fun q => dist q p).map scale).card := by
      simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, DilationEquiv.coe_toEquiv,
        Dilation.dist_eq, scale, Function.Embedding.coeFn_mk]
    _ = _ := Finset.card_map _

/-- Under a similarity, every vertex has a preimage seeing the same number of distances. -/
theorem exists_distinctDistancesFrom_eq_of_similar {A B : Finset ℝ²}
    (h : DilationEquivSimilar A B) {c : ℝ²} (hc : c ∈ B) :
    ∃ p ∈ A, distinctDistancesFrom A p = distinctDistancesFrom B c := by
  obtain ⟨f, hf⟩ := h
  have hc' : c ∈ f '' (A : Set ℝ²) := by rw [hf]; exact hc
  obtain ⟨p, hp, rfl⟩ := hc'
  have himage : A.map f.toEquiv.toEmbedding = B := by
    apply Finset.coe_injective
    simpa only [Finset.coe_map, Equiv.coe_toEmbedding, DilationEquiv.coe_toEquiv] using hf
  exact ⟨p, hp, himage ▸ (distinctDistancesFrom_dilation f A p).symm⟩

theorem not_dilationEquivSimilar_hexagonSix_centeredSix :
    ¬ DilationEquivSimilar hexagonSix centeredSix := by
  intro h
  obtain ⟨c, hc, hcenter⟩ := centeredSix_equidistant_center
  obtain ⟨p, hp, heq⟩ := exists_distinctDistancesFrom_eq_of_similar h hc
  rw [hexagonSix_distinctDistancesFrom hp, hcenter] at heq
  contradiction

/-- Six-point minimizers of the number of distinct planar distances have at least two
similarity classes. -/
theorem not_uniqueMinimizer_six : ¬ UniqueMinimizer 6 := fun h =>
  not_dilationEquivSimilar_hexagonSix_centeredSix (h _ _ hexagonSix_optimal centeredSix_optimal)

end ErdosSwarm.Erdos91
