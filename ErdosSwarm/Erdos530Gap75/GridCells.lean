import ErdosSwarm.Erdos530Gap75.Alloc32
import ErdosSwarm.Erdos530Gap75.GridData75.Rows

/-!
# Every numbered grid cell lies in a rectangle of the 74/75 certificate

The allocation rows partition the overlap lengths from 0 through 512. For each length
`l` and centre `i ≤ l`, the stored mask of the selected row contains the bit for
`(i, l - i)`. Unpacking that bit gives the rectangle and the witness used by the row.
-/

namespace ErdosSwarm.Erdos530Gap75

open GridData75

/-- Zero is reserved for knot rows by the numerical test. In a published radius
row the endpoint profiles meet only after both distances reach the radius. -/
theorem alloc32_radius_bounds {entry : Alloc32Row} (hentry : entry ∈ alloc32Rows) {r : ℕ}
    (hr : entry.shape = .radius r) : 0 < r ∧ 2 * r ≤ entry.lo := by
  let valid (row : Alloc32Row) : Bool := match row.shape with
    | .knots _ => true
    | .radius rad => decide (0 < rad ∧ 2 * rad ≤ row.lo)
  have ht : alloc32Rows.all valid = true := by decide +kernel
  have h := List.all_eq_true.mp ht entry hentry
  simpa only [valid, hr, decide_eq_true_eq] using h

/-- The shape encoded by the checker's radius and final profile position. -/
theorem alloc32_profile_shape (entry : Alloc32Row) (hentry : entry ∈ alloc32Rows) :
    (profileRadius entry = 0 ∧ profileLast entry = entry.hi ∧
      ∃ nodes, entry.shape = .knots nodes) ∨
    (0 < profileRadius entry ∧ profileLast entry = profileRadius entry ∧
      entry.shape = .radius (profileRadius entry)) := by
  cases hs : entry.shape with
  | knots nodes =>
    exact Or.inl ⟨by simp [profileRadius, hs], by simp [profileLast, hs], nodes, rfl⟩
  | radius r =>
    right
    simpa [profileRadius, profileLast, hs] using (alloc32_radius_bounds hentry hs).1

/-- A stored rectangle of the selected allocation row contains the numbered placement. -/
def CoveredCell75 (l i : ℕ) : Prop :=
  ∃ row ∈ rows, alloc32Row? l = some row.entry ∧ row.entry.lo ≤ l ∧ l ≤ row.entry.hi ∧
    ∃ part ∈ row.parts, ∃ batch ∈ part, ∃ rect ∈ batch.rects, rect.Contains i (l - i)

/-- All 131,841 numbered placements lie in the rectangles of their allocation row. -/
theorem grid_cells75 (l i : ℕ) (hi : i ≤ l) (hl : l ≤ 512) : CoveredCell75 l i := by
  let locate (l : ℕ) := rows.find? fun r => decide (r.entry.lo ≤ l ∧ l ≤ r.entry.hi)
  have hall : ∀ n < 513, (locate n).isSome = true := by decide +kernel
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp (hall l (by omega))
  have hr : row ∈ rows := List.mem_of_find?_eq_some hrow
  have bounds := of_decide_eq_true (List.find?_some
    (p := fun r : Row => decide (r.entry.lo ≤ l ∧ l ≤ r.entry.hi)) hrow)
  refine ⟨row, hr, alloc32Row?_of_mem row.mem bounds.1 bounds.2, bounds.1, bounds.2, ?_⟩
  exact row.exists_rectangle (by omega) (by omega) (by omega)

/-- The two terms in the full-overlap average each have a covering rectangle. -/
theorem grid_cells75_full (i : ℕ) (hi : i ≤ 512) :
    CoveredCell75 512 i ∧ CoveredCell75 512 (512 - i) :=
  ⟨grid_cells75 512 i hi le_rfl, grid_cells75 512 (512 - i) (Nat.sub_le ..) le_rfl⟩

/-- Coverage in the exact five-integer block format read by the numerical test. -/
theorem grid_inputs75 (l i : ℕ) (hi : i ≤ l) (hl : l ≤ 512) :
    ∃ row ∈ rows, alloc32Row? l = some row.entry ∧ row.entry.lo ≤ l ∧ l ≤ row.entry.hi ∧
      ∃ part ∈ row.parts, ∃ (r : Rectangle) (w : ℕ),
        r.indexed w ∈ partBlocks part ∧ r.Contains i (l - i) := by
  obtain ⟨row, hrow, he, hmin, hmax, part, hp, batch, hb, rect, hr, hin⟩ :=
    grid_cells75 l i hi hl
  obtain ⟨w, hw⟩ := mem_partBlocks hb hr
  exact ⟨row, hrow, he, hmin, hmax, part, hp, rect, w, hw, hin⟩

end ErdosSwarm.Erdos530Gap75
