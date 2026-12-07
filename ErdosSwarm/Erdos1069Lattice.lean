import FormalConjectures.ErdosProblems.«1069»
import ErdosSwarm.Erdos588Grid

/-!
# Erdős Problem 1069: the `m × m` lattice has `2m` lines with `m` points

FC's `Erdos1069.erdos_1069.variants.lattice`: for `m ≥ 2` there is a set of `m²` points in the
plane with at least `2m` lines containing at least `m` of them (`m`-rich lines).

Proof: take the grid `{0, …, m-1}²` from `ErdosSwarm/Erdos588Grid.lean` (`grid m 2`, with
`grid_ncard`). Its `2m` coordinate lines (`exists_grid_coordinate_lines` at `k = m`, `d = 2`)
are each spanned by two distinct grid points, hence lines (`Erdos211.isLine_pair`), and each
meets the grid in exactly `m` points. FC's `richLines_finite` makes `Set.ncard` count them.
-/

namespace ErdosSwarm.Erdos1069

open EuclideanGeometry ErdosSwarm.Erdos588

/-- The `m × m` grid, as a finset of the plane. -/
noncomputable def latticeFinset (m : ℕ) : Finset ℝ² := (grid_finite m 2).toFinset

theorem latticeFinset_card (m : ℕ) : (latticeFinset m).card = m ^ 2 := by
  rw [latticeFinset, ← Set.ncard_eq_toFinset_card _ (grid_finite m 2), grid_ncard]

theorem coe_latticeFinset (m : ℕ) : ((latticeFinset m : Finset ℝ²) : Set ℝ²) = grid m 2 := by
  simp [latticeFinset]

/-- The `2m` coordinate lines of the `m × m` grid are `m`-rich. -/
theorem two_mul_le_ncard_richLines (m : ℕ) (hm : 2 ≤ m) :
    2 * m ≤ (_root_.Erdos1069.richLines (latticeFinset m) m).ncard := by
  obtain ⟨L, hcard, hsub⟩ := exists_grid_coordinate_lines (k := m) (d := 2) hm (by norm_num)
  have hL : (L : Set (AffineSubspace ℝ ℝ²)) ⊆ _root_.Erdos1069.richLines (latticeFinset m) m := by
    intro l hl
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩ := hsub hl
    refine ⟨Erdos211.isLine_pair hpq, ?_⟩
    rw [coe_latticeFinset, Set.inter_comm, hk]
  have h := Set.ncard_le_ncard hL (_root_.Erdos1069.richLines_finite (latticeFinset m) hm)
  simpa [hcard] using h

/-- FC's `erdos_1069.variants.lattice`. -/
theorem lattice (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset ℝ², s.card = m ^ 2 ∧ 2 * m ≤ (_root_.Erdos1069.richLines s m).ncard :=
  ⟨latticeFinset m, latticeFinset_card m, two_mul_le_ncard_richLines m hm⟩

example : type_of% @_root_.Erdos1069.erdos_1069.variants.lattice := lattice

end ErdosSwarm.Erdos1069
