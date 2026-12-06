import ErdosSwarm.Erdos91Six

/-!
# A triangular-lattice upper bound for Erdős #91

The radius-`t` lattice hexagon has `3 * t * (t + 1) + 1` sites. In axial coordinates
the squared length of a displacement `(a, b)` is `a² + ab + b²`. Permuting the three
coordinates `a, b, -a-b` or changing all their signs preserves this length. Every
nonzero displacement between sites therefore has a representative with
`0 ≤ b ≤ a` and `1 ≤ a + b ≤ 2t`. Counting this wedge gives the upper bound.
-/

namespace ErdosSwarm.Erdos91

open EuclideanGeometry Finset

/-- Stack finite sets of integer abscissas in the rows from `lo` through `hi`. -/
private def latticeRows (lo hi : ℤ) (row : ℤ → Finset ℤ) : Finset (ℤ × ℤ) :=
  ((Icc lo hi).sigma (α := fun _ => ℤ) row).map
    ((Equiv.sigmaEquivProd ℤ ℤ).trans (Equiv.prodComm ℤ ℤ)).toEmbedding

private lemma mem_latticeRows {lo hi x y : ℤ} {row : ℤ → Finset ℤ} :
    (x, y) ∈ latticeRows lo hi row ↔ lo ≤ y ∧ y ≤ hi ∧ x ∈ row y := by
  rw [latticeRows, mem_map_equiv]
  change Sigma.mk y x ∈ (Icc lo hi).sigma row ↔ _
  simp [and_assoc]

private lemma card_latticeRows (lo hi : ℤ) (row : ℤ → Finset ℤ) :
    (latticeRows lo hi row).card =
      ∑ i ∈ range (hi + 1 - lo).toNat, (row (lo + i)).card := by
  rw [latticeRows, card_map, card_sigma, Int.Icc_eq_finset_map, sum_map]
  rfl

private def hexagonRow (t : ℕ) (y : ℤ) : Finset ℤ :=
  Icc (max (-(t : ℤ)) (-t - y)) (min (t : ℤ) (t - y))

/-- The triangular-lattice hexagon bounded by the six lines
`x = ±t`, `y = ±t`, and `x + y = ±t`, in axial coordinates. -/
def hexagon (t : ℕ) : Finset (ℤ × ℤ) := latticeRows (-t) t (hexagonRow t)

theorem mem_hexagon {x y : ℤ} {t : ℕ} :
    (x, y) ∈ hexagon t ↔ |x| ≤ t ∧ |y| ≤ t ∧ |x + y| ≤ t := by
  simp only [hexagon, mem_latticeRows, hexagonRow, mem_Icc, max_le_iff, le_min_iff, abs_le]
  omega

private lemma card_hexagonRow (t : ℕ) (y : ℤ) :
    (hexagonRow t y).card = (2 * (t : ℤ) + 1 - |y|).toNat := by
  rw [hexagonRow, Int.card_Icc]
  congr 1
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega)]
    omega
  · rw [abs_of_nonpos h, max_eq_right (by omega), min_eq_left (by omega)]
    omega

theorem hexagon_card (t : ℕ) : (hexagon t).card = 3 * t * (t + 1) + 1 := by
  let width (i : ℕ) := (2 * (t : ℤ) + 1 - |-(t : ℤ) + i|).toNat
  -- Pair row `-t+i` with row `i`, leaving the top row `t` unpaired.
  have pairWidth (i : ℕ) (hi : i < t) : width i + width (t + i) = 3 * t + 2 := by
    dsimp [width]
    rw [abs_of_nonpos (by omega : -(t : ℤ) + i ≤ 0),
      abs_of_nonneg (by omega : 0 ≤ -(t : ℤ) + (t + i : ℤ))]
    omega
  have topWidth : width (t + t) = t + 1 := by
    dsimp [width]
    rw [abs_of_nonneg (by omega : 0 ≤ -(t : ℤ) + (t + t : ℤ))]
    omega
  rw [hexagon, card_latticeRows, show ((t : ℤ) + 1 - -t).toNat = t + t + 1 by omega]
  simp only [card_hexagonRow]
  change (∑ i ∈ range (t + t + 1), width i) = _
  rw [sum_range_succ, sum_range_add, ← sum_add_distrib, topWidth,
    sum_congr rfl (fun i hi => pairWidth i (mem_range.mp hi))]
  simp only [sum_const, card_range, Nat.nsmul_eq_mul]
  ring

private def closedWedge (t : ℕ) : Finset (ℤ × ℤ) :=
  latticeRows 0 t fun y => Icc y (2 * (t : ℤ) - y)

/-- The nonzero displacements in one symmetry wedge of the radius-`2t` hexagon. -/
def wedge (t : ℕ) : Finset (ℤ × ℤ) := (closedWedge t).erase (0, 0)

theorem mem_wedge {x y : ℤ} {t : ℕ} :
    (x, y) ∈ wedge t ↔ 0 ≤ y ∧ y ≤ x ∧ 1 ≤ x + y ∧ x + y ≤ 2 * t := by
  simp only [wedge, mem_erase, ne_eq, Prod.mk.injEq, closedWedge, mem_latticeRows, mem_Icc]
  omega

theorem wedge_card (t : ℕ) : (wedge t).card = t ^ 2 + 2 * t := by
  have hzero : (0, 0) ∈ closedWedge t := by
    simp [closedWedge, mem_latticeRows]
  have sumOdd (n : ℕ) : (∑ i ∈ range n, (2 * i + 1)) = n ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hcard : (closedWedge t).card = (t + 1) ^ 2 := by
    rw [closedWedge, card_latticeRows, show ((t : ℤ) + 1 - 0).toNat = t + 1 by omega]
    calc
      _ = ∑ i ∈ range (t + 1), (2 * (t + 1 - 1 - i) + 1) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [Int.card_Icc]
        omega
      _ = ∑ i ∈ range (t + 1), (2 * i + 1) := sum_range_reflect (fun i => 2 * i + 1) _
      _ = _ := sumOdd _
  rw [wedge, card_erase_of_mem hzero, hcard, show (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 by ring]
  omega

private lemma sub_mem_hexagon {t : ℕ} {x y u v : ℤ}
    (hp : (x, y) ∈ hexagon t) (hq : (u, v) ∈ hexagon t) :
    (x - u, y - v) ∈ hexagon (2 * t) := by
  simp only [mem_hexagon, Nat.cast_mul, Nat.cast_ofNat, abs_le] at *
  omega

private def axialNorm (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

/-- In the zero-sum triple `a, b, c = -a-b`, two coordinates share a weak sign.
After changing their common sign and ordering them, their sum is the absolute value
of the remaining coordinate. -/
private lemma exists_wedge_rep {t : ℕ} {a b : ℤ} (h : (a, b) ∈ hexagon (2 * t))
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ p ∈ wedge t, axialNorm p.1 p.2 = axialNorm a b := by
  have ordered (u v : ℤ) (huv : 0 ≤ u ∧ 0 ≤ v ∧ 1 ≤ u + v ∧ u + v ≤ 2 * t)
      (heq : axialNorm u v = axialNorm a b) :
      ∃ p ∈ wedge t, axialNorm p.1 p.2 = axialNorm a b := by
    rcases le_total v u with hvu | huv'
    · exact ⟨(u, v), mem_wedge.mpr (by omega), heq⟩
    · refine ⟨(v, u), mem_wedge.mpr (by omega), ?_⟩
      exact (show axialNorm v u = axialNorm u v by unfold axialNorm; ring).trans heq
  simp only [mem_hexagon, Nat.cast_mul, Nat.cast_ofNat, abs_le] at h
  let c := -a - b
  have signs : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) ∨
      (0 ≤ b ∧ 0 ≤ c) ∨ (b ≤ 0 ∧ c ≤ 0) ∨ (0 ≤ c ∧ 0 ≤ a) ∨ (c ≤ 0 ∧ a ≤ 0) := by
    omega
  rcases signs with s | s | s | s | s | s
  · exact ordered a b (by omega) rfl
  · exact ordered (-a) (-b) (by omega) (by unfold axialNorm; ring)
  · exact ordered b c (by dsimp [c] at *; omega) (by dsimp [axialNorm, c]; ring)
  · exact ordered (-b) (-c) (by dsimp [c] at *; omega) (by dsimp [axialNorm, c]; ring)
  · exact ordered c a (by dsimp [c] at *; omega) (by dsimp [axialNorm, c]; ring)
  · exact ordered (-c) (-a) (by dsimp [c] at *; omega) (by dsimp [axialNorm, c]; ring)

/-- Axial coordinates in the rectangular coordinates used by `gridPoint`. -/
private def axialSite : (ℤ × ℤ) ↪ ℤ × ℤ where
  toFun p := (2 * p.1 + p.2, p.2)
  inj' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    change (2 * x + y, y) = (2 * u + v, v) at h
    rw [Prod.mk.injEq] at h ⊢
    omega

private lemma gridWeight_axial (x y u v : ℤ) :
    gridWeight (axialSite (x, y)) (axialSite (u, v)) =
      (4 * axialNorm (x - u) (y - v)).toNat := by
  apply congrArg Int.toNat
  change (2 * x + y - (2 * u + v)) ^ 2 + 3 * (y - v) ^ 2 = _
  unfold axialNorm
  ring

/-- The radius-`t` triangular-lattice hexagon realizes at most `t² + 2t` distinct distances. -/
theorem minimalDistinctDistances_hexagon_le (t : ℕ) :
    minimalDistinctDistances ℝ² (3 * t * (t + 1) + 1) ≤ t ^ 2 + 2 * t := by
  let sites := (hexagon t).map axialSite
  have hcard : (sites.map gridPoint).card = 3 * t * (t + 1) + 1 := by simp [sites, hexagon_card]
  have hmin : minimalDistinctDistances ℝ² (3 * t * (t + 1) + 1) ≤
      distinctDistances (sites.map gridPoint) := Nat.sInf_le ⟨sites.map gridPoint, hcard, rfl⟩
  apply hmin.trans
  rw [distinctDistances_grid, ← wedge_card]
  refine (card_le_card (t := (wedge t).image fun p => (4 * axialNorm p.1 p.2).toNat) ?_).trans
    card_image_le
  intro w hw
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hw
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  obtain ⟨⟨x, y⟩, hx, rfl⟩ := mem_map.mp hp
  obtain ⟨⟨u, v⟩, hu, rfl⟩ := mem_map.mp hq
  have hd : x - u ≠ 0 ∨ y - v ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ : x = u ∧ y = v := by omega
    exact hne rfl
  obtain ⟨p, hp, heq⟩ := exists_wedge_rep (sub_mem_hexagon hx hu) hd
  exact mem_image.mpr ⟨p, hp, by simp only [gridWeight_axial, heq]⟩

end ErdosSwarm.Erdos91
