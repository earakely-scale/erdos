import ErdosSwarm

/-!
# Check: Erdős #189, `erdos_189` and `variants.square`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos189/rectangle/CheckRectangle.lean`

Both FC statements are restated token for token and proved from the Results exports. The
rectangle statement is then unfolded into an explicit form: some finite colouring of the plane
has, for every colour, an area `A > 0` that no monochromatic rectangle has. The axioms of both
exports are pinned.
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos189.erdos_189 := ErdosSwarm.Results.erdos_189

example : type_of% @_root_.Erdos189.erdos_189.variants.square :=
  ErdosSwarm.Results.erdos_189_variants_square

-- The same statements, written out token for token as in FC 189.lean, except that the unused
-- binder `d` of the area function is written `_d`: the unused-variables linter rejects `d` under
-- `-DwarningAsError=true`, and the fixture uses no `set_option`. The renaming is alpha-equivalent.
section Literal

open Affine EuclideanGeometry

namespace Erdos189

theorem erdos_189' :
    ¬ Erdos189For
      (fun a b c d ↦
        line[ℝ, a, b].direction ⟂ line[ℝ, b, c].direction ∧
        line[ℝ, b, c].direction ⟂ line[ℝ, c, d].direction ∧
        line[ℝ, c, d].direction ⟂ line[ℝ, d, a].direction)
      (fun a b c _d ↦ dist a b * dist b c) :=
  ErdosSwarm.Results.erdos_189

theorem erdos_189.variants.square' :
    ¬ Erdos189For
      (fun a b c d ↦
        line[ℝ, a, b].direction ⟂ line[ℝ, b, c].direction ∧
        line[ℝ, b, c].direction ⟂ line[ℝ, c, d].direction ∧
        line[ℝ, c, d].direction ⟂ line[ℝ, d, a].direction ∧
        dist a b = dist b c)
      (fun a b c _d ↦ dist a b * dist b c) :=
  ErdosSwarm.Results.erdos_189_variants_square

end Erdos189

/-- Unfolded: some finite colouring of `ℝ²` has, for every colour, an area `A > 0` such that no
counter-clockwise convex quadrilateral with perpendicular consecutive sides and `|ab|·|bc| = A`
has all four vertices in that colour. -/
example : ∃ n > 0, ∃ colouring : ℝ² → Fin n, ∀ colour, ∃ area > (0 : ℝ), ∀ a b c d : ℝ²,
    {a, b, c, d} ⊆ colouring ⁻¹' {colour} → IsCcwConvexPolygon ![a, b, c, d] →
    dist a b * dist b c = area →
    line[ℝ, a, b].direction ⟂ line[ℝ, b, c].direction →
    line[ℝ, b, c].direction ⟂ line[ℝ, c, d].direction →
    line[ℝ, c, d].direction ⟂ line[ℝ, d, a].direction → False := by
  by_contra hne
  apply ErdosSwarm.Results.erdos_189
  intro n hn col
  by_contra hcol
  apply hne
  refine ⟨n, hn, col, fun colour => ?_⟩
  by_contra hc
  apply hcol
  refine ⟨colour, fun area harea => ?_⟩
  by_contra hd
  apply hc
  exact ⟨area, harea, fun a b c d h1 h2 h3 h4 h5 h6 => hd ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩⟩

end Literal

/-- info: 'ErdosSwarm.Results.erdos_189' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_189

/--
info: 'ErdosSwarm.Results.erdos_189_variants_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_189_variants_square
