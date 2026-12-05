import ErdosSwarm.Erdos530Gap75.GridCells
import ErdosSwarm.Erdos530Gap75.GridData75.Passed

/-! # A checked numerical witness for every numbered placement -/

namespace ErdosSwarm.Erdos530Gap75

open GridData75

/-- The numerical checker's first profile reads the exact ordinates of the allocation. -/
theorem GridData75.Profiles.prof75_left {entry : Alloc32Row} (p : Profiles entry)
    {band x : ℕ} (hb : band < 12) (hx : x ≤ profileLast entry) :
    prof75 p.left (profileLast entry + 1) band x = (entry.profile band false x).val :=
  p.left_eq hb hx

/-- A positive checker radius selects a row with a certified second endpoint profile. -/
theorem GridData75.Profiles.prof75_right {entry : Alloc32Row} (p : Profiles entry)
    (hr : 0 < profileRadius entry) {band x : ℕ} (hb : band < 12) (hx : x ≤ profileLast entry) :
    prof75 p.right (profileLast entry + 1) band x = (entry.profile band true x).val := by
  cases hs : entry.shape with
  | knots _ => simp [profileRadius, hs] at hr
  | radius r => exact p.right_eq hs hb hx

/-- Each placement has a containing rectangle in the selected allocation row and
a witness satisfying the integer inequality on that rectangle. -/
theorem grid_blocks75 (l i : ℕ) (hi : i ≤ l) (hl : l ≤ 512) :
    ∃ row : Row, alloc32Row? l = some row.entry ∧ row.entry.lo ≤ l ∧ l ≤ row.entry.hi ∧
      ∃ (rect : Rectangle) (Bn L : ℕ), rect.Contains i (l - i) ∧
        BlockOK75 (profileRadius row.entry) (profileLast row.entry)
          row.profiles.left row.profiles.right Bn L rect.a rect.b rect.c rect.d := by
  obtain ⟨row, hr, hsel, hlo, hhi, part, hp, rect, w, hb, hin⟩ :=
    grid_inputs75 l i hi hl
  have ht := List.all_eq_true.mp (List.all_eq_true.mp all_rows_passed row hr) part hp
  obtain ⟨Bn, L, _, hblock⟩ := gridCheck75_spec ht hb
  exact ⟨row, hsel, hlo, hhi, rect, Bn, L, hin, hblock⟩

end ErdosSwarm.Erdos530Gap75
