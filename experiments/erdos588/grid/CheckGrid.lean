import ErdosSwarm

/-!
# Grid incidences for Erdős problem 588

These examples check the counted lines against the planar definition and specialize the
dimension and side length bounds to a segment and a four-by-four-by-four grid.
-/

open EuclideanGeometry ErdosSwarm.Erdos588

example (k d : ℕ) :
    grid k d = Set.range (fun a : Fin d → Fin k ↦
      WithLp.toLp 2 (fun i ↦ ((a i : ℕ) : ℝ))) := rfl

example {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (S : Set E) :
    spannedLinesWith k S =
      {L ∈ {line[ℝ, p, q] | (p ∈ S) (q ∈ S) (_ : p ≠ q)} |
        ((L : Set E) ∩ S).ncard = k} := rfl

example (k : ℕ) (S : Set ℝ²) :
    spannedLinesWith k S = linesWithPointsFor k S := rfl

example {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    (grid k d).Finite ∧ (grid k d).ncard = k ^ d ∧
      NonCollinearFor (k + 1) (grid k d) ∧
      d * k ^ (d - 1) ≤ (spannedLinesWith k (grid k d)).ncard :=
  ⟨grid_finite k d, grid_ncard k d, grid_nonCollinearFor (by omega) d,
    le_ncard_spannedLinesWith_grid hk hd⟩

example {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      d * k ^ (d - 1) ≤ L.card ∧ ∀ l ∈ L,
        (∃ x ∈ grid k d, ∃ y ∈ grid k d, x ≠ y ∧ l = line[ℝ, x, y]) ∧
          ((l : Set _) ∩ grid k d).ncard = k := by
  obtain ⟨L, hcard, hsub⟩ := exists_grid_coordinate_lines hk hd
  refine ⟨L, hcard.ge, fun l hl ↦ ?_⟩
  obtain ⟨⟨x, hx, y, hy, hne, hxy⟩, hcount⟩ := hsub hl
  exact ⟨⟨x, hx, y, hy, hne, hxy.symm⟩, hcount⟩

example : (grid 4 3).ncard = 64 ∧ NonCollinearFor 5 (grid 4 3) ∧
    48 ≤ (spannedLinesWith 4 (grid 4 3)).ncard :=
  ⟨grid_ncard 4 3, grid_nonCollinearFor (by decide) 3,
    le_ncard_spannedLinesWith_grid (k := 4) (d := 3) (by decide) (by decide)⟩

example {k : ℕ} (hk : 2 ≤ k) : (grid k 1).ncard = k ∧
    1 ≤ (spannedLinesWith k (grid k 1)).ncard := by
  exact ⟨by simp, by simpa using le_ncard_spannedLinesWith_grid (d := 1) hk (by decide)⟩

example : (grid 0 0).ncard = 1 := grid_ncard 0 0

#print axioms grid_ncard
#print axioms grid_nonCollinearFor
#print axioms exists_grid_coordinate_lines
#print axioms le_ncard_spannedLinesWith_grid
