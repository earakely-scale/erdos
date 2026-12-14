import ErdosSwarm.Erdos1085Lenz
import ErdosSwarm.Erdos1084Line

/-!
# Erdős #1085: the line and the square grid

FC's `Erdos1085.f d n` is the maximum number of unit-distance pairs among `n` points of `ℝ^d`.

* `f_line`: `f 1 n = n - 1` (the points `0, 1, …, n - 1` of the line are optimal);
* `card_grid`, `unitDistNum_grid`: the `k × k` integer grid `grid k` has `k²` points and at
  least `2k(k - 1)` unit pairs (the horizontal and the vertical neighbours);
* `grid_le_f`: so `2k(k - 1) ≤ f 2 (k²)`.

The grid has exactly `2k(k - 1)` unit pairs, but only the lower bound is proved here.
-/

namespace ErdosSwarm.Erdos1085

open Finset Real
open scoped EuclideanGeometry

/-- `f₁(n) = n - 1` for FC #1085's `f`. -/
theorem f_line (n : ℕ) : _root_.Erdos1085.f 1 n = n - 1 := by
  refine le_antisymm ?_ ?_
  · unfold _root_.Erdos1085.f
    refine ciSup_le' fun s => ciSup_le' fun hs => ?_
    rw [← hs]
    exact ErdosSwarm.Erdos1084.unitDistNum_le s
  · exact (ErdosSwarm.Erdos1084.le_unitDistNum_line n).trans
      (unitDistNum_le_f _ (ErdosSwarm.Erdos1084.card_line n))

/-- The `k × k` integer grid in the plane. -/
noncomputable def grid (k : ℕ) : Finset (ℝ^2) :=
  ((range k) ×ˢ (range k)).image fun ij => !₂[(ij.1 : ℝ), ij.2]

/-- Two grid points with natural coordinates agree iff their coordinates agree. -/
theorem grid_pt_inj {a b c d : ℕ} (h : (!₂[(a : ℝ), b] : ℝ^2) = !₂[(c : ℝ), d]) :
    a = c ∧ b = d := by
  have h0 := congrArg (fun x : ℝ^2 => x 0) h
  have h1 := congrArg (fun x : ℝ^2 => x 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- The distance between two points given by `!₂`. -/
theorem dist_vec2 (a b c d : ℝ) :
    dist (!₂[a, b] : ℝ^2) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_right (i j : ℕ) :
    dist (!₂[(i : ℝ), (j : ℝ)] : ℝ^2) !₂[((i + 1 : ℕ) : ℝ), (j : ℝ)] = 1 := by
  rw [dist_vec2]
  push_cast
  norm_num

theorem dist_up (i j : ℕ) :
    dist (!₂[(i : ℝ), (j : ℝ)] : ℝ^2) !₂[(i : ℝ), ((j + 1 : ℕ) : ℝ)] = 1 := by
  rw [dist_vec2]
  push_cast
  norm_num

theorem card_grid (k : ℕ) : (grid k).card = k ^ 2 := by
  rw [grid, card_image_of_injective, card_product, card_range, sq]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨h1, h2⟩ := grid_pt_inj h
  exact Prod.ext h1 h2

theorem mem_grid {k i j : ℕ} (hi : i < k) (hj : j < k) :
    (!₂[(i : ℝ), (j : ℝ)] : ℝ^2) ∈ grid k :=
  mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, rfl⟩

/-- The unit pair of a neighbour edge: `true` = horizontal from `(i, j)`,
`false` = vertical from `(j, i)`. -/
noncomputable def gridEdge (x : Bool × ℕ × ℕ) : Sym2 (ℝ^2) :=
  if x.1 then s(!₂[(x.2.1 : ℝ), (x.2.2 : ℝ)], !₂[((x.2.1 + 1 : ℕ) : ℝ), (x.2.2 : ℝ)])
  else s(!₂[(x.2.2 : ℝ), (x.2.1 : ℝ)], !₂[(x.2.2 : ℝ), ((x.2.1 + 1 : ℕ) : ℝ)])

/-- The `k × k` grid has at least `2k(k - 1)` unit pairs. -/
theorem unitDistNum_grid (k : ℕ) : 2 * k * (k - 1) ≤ unitDistNum (grid k) := by
  classical
  have hcard : #((univ : Finset Bool) ×ˢ (range (k - 1) ×ˢ range k)) = 2 * k * (k - 1) := by
    rw [card_product, card_product, card_univ, Fintype.card_bool, card_range, card_range]
    ring
  rw [← hcard]
  unfold unitDistNum
  refine card_le_card_of_injOn gridEdge (fun x hx => ?_) (fun x hx y hy h => ?_)
  · obtain ⟨b, i, j⟩ := x
    simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
      true_and] at hx
    rw [mem_coe, mem_filter]
    cases b
    · simp only [gridEdge, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Finset.mk_mem_sym2_iff.2 ⟨mem_grid hx.2 (by omega), mem_grid hx.2 (by omega)⟩, ?_⟩
      rw [ErdosSwarm.Erdos1084.dist_out_mk]
      exact dist_up j i
    · simp only [gridEdge, ↓reduceIte]
      refine ⟨Finset.mk_mem_sym2_iff.2 ⟨mem_grid (by omega) hx.2, mem_grid (by omega) hx.2⟩, ?_⟩
      rw [ErdosSwarm.Erdos1084.dist_out_mk]
      exact dist_right i j
  · obtain ⟨b, i, j⟩ := x
    obtain ⟨b', i', j'⟩ := y
    cases b <;> cases b' <;> simp only [gridEdge, Bool.false_eq_true, ↓reduceIte] at h <;>
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      obtain ⟨e1, e2⟩ := grid_pt_inj h1 <;> obtain ⟨e3, e4⟩ := grid_pt_inj h2 <;>
      first | omega | exact Prod.ext rfl (Prod.ext (by omega) (by omega))

/-- `2k(k - 1) ≤ f₂(k²)`. -/
theorem grid_le_f (k : ℕ) : 2 * k * (k - 1) ≤ _root_.Erdos1085.f 2 (k ^ 2) :=
  (unitDistNum_grid k).trans (unitDistNum_le_f _ (card_grid k))

end ErdosSwarm.Erdos1085
