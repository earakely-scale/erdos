import ErdosSwarm.Erdos588Grid
import ErdosSwarm.Erdos588Projection
import ErdosSwarm.Erdos588Transfer

/-!
# The grid lower bound `d * k^(d-1) ≤ f_k(k^d)` for Erdős problem 588

The grid `{0, …, k-1}^d` has `k^d` points, no `k+1` of them collinear, and `d * k^(d-1)`
coordinate lines with exactly `k` points each (`Erdos588Grid`). A linear map to the plane that is
injective on the grid and preserves and reflects its point–line incidences exists
(`Erdos588Projection`), and such a map carries these lines to as many planar lines with exactly
`k` points of a planar configuration of the same size (`Erdos588Transfer`). This is the finite
input for Kárteszi's lower bound `f_k(n) ≫ n log n`.
-/

namespace ErdosSwarm.Erdos588

/-- **Grid bound for `f_k`.** For `k ≥ 2` and `d ≥ 1`, some `k^d` points in the plane with no
`k+1` collinear have at least `d * k^(d-1)` lines containing exactly `k` of them. -/
theorem mul_pow_le_numLinesWithPointsMax {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    d * k ^ (d - 1) ≤ _root_.Erdos588.numLinesWithPointsMax k (k ^ d) := by
  obtain ⟨L, hLcard, hLsub⟩ := exists_grid_coordinate_lines hk hd
  have hL : ∀ l ∈ L, (∃ x ∈ grid k d, ∃ y ∈ grid k d, x ≠ y ∧ l = line[ℝ, x, y]) ∧
      ((l : Set (EuclideanSpace ℝ (Fin d))) ∩ grid k d).ncard = k := by
    intro l hl
    obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, hcard⟩ := hLsub (Finset.mem_coe.mpr hl)
    exact ⟨⟨x, hx, y, hy, hxy, rfl⟩, hcard⟩
  have h := card_le_numLinesWithPointsMax_of_projection (by omega : 1 ≤ k) (grid_finite k d)
    (grid_nonCollinearFor (by omega) d) L hL (exists_faithful_planar_projection (grid_finite k d))
  rwa [grid_ncard, hLcard] at h

end ErdosSwarm.Erdos588
