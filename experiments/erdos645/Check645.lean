import ErdosSwarm

/-!
# Check: Erdős #645, `erdos_645`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos645/Check645.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos645.erdos_645 := ErdosSwarm.Results.erdos_645

-- The same statement, written out token for token as in FC 645.lean.
section Literal

namespace Erdos645

example (c : ℕ → Bool) : ∃ x d, 0 < x ∧ x < d ∧
    (∃ C, c x = C ∧ c (x + d) = C ∧ c (x + 2 * d) = C) :=
  ErdosSwarm.Results.erdos_645 c

end Erdos645

end Literal

section Cases

open ErdosSwarm.Erdos645

-- The core lemma: no colouring avoids every monochromatic `x, x + d, x + 2d` with `0 < x < d`.
example (c : ℕ → Bool)
    (h : ∀ x d, 0 < x → x < d → ¬ (c x = c (x + d) ∧ c (x + d) = c (x + 2 * d))) : False :=
  no_good_colouring c h

-- The bound 46 is sharp: `[1, 4]`, `[17, 29]` true and `[5, 16]`, `[30, 45]` false has no
-- monochromatic `x, x + d, x + 2d` with `0 < x < d` inside `{1, …, 45}`.
example : sharpColour 4 = true ∧ sharpColour 5 = false ∧ sharpColour 17 = true ∧
    sharpColour 29 = true ∧ sharpColour 30 = false ∧ sharpColour 45 = false := by decide

example (x d : ℕ) (hx : 0 < x) (hxd : x < d) (h45 : x + 2 * d ≤ 45) :
    ¬ (sharpColour x = sharpColour (x + d) ∧ sharpColour (x + d) = sharpColour (x + 2 * d)) :=
  sharp_colouring_45 x d hx hxd h45

-- So the theorem applied to `sharpColour` needs `x + 2d ≥ 46`.
example : ∃ x d, 0 < x ∧ x < d ∧ 46 ≤ x + 2 * d ∧
    sharpColour x = sharpColour (x + d) ∧ sharpColour (x + d) = sharpColour (x + 2 * d) := by
  obtain ⟨x, d, hx, hxd, C, h1, h2, h3⟩ := ErdosSwarm.Results.erdos_645 sharpColour
  refine ⟨x, d, hx, hxd, ?_, h1.trans h2.symm, h2.trans h3.symm⟩
  by_contra hlt
  exact sharp_colouring_45 x d hx hxd (by omega) ⟨h1.trans h2.symm, h2.trans h3.symm⟩

end Cases

/--
info: 'ErdosSwarm.Results.erdos_645' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_645
