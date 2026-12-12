import ErdosSwarm

/-!
# Check: Erdős #97, `erdos_97.variants.three_equidistant`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos97/danzer/CheckDanzer.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos97.erdos_97.variants.three_equidistant :=
  ErdosSwarm.Results.erdos_97_variants_three_equidistant

-- The same statement, written out token for token as in FC 97.lean:96-97.
section Literal

open EuclideanGeometry Real Erdos97

example :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A :=
  ErdosSwarm.Results.erdos_97_variants_three_equidistant

end Literal

section Witness

open EuclideanGeometry ErdosSwarm.Erdos97

-- The witness points are FC's `A₁ … C₃` (FC 97.lean:98-106); four of them are spelled out here.
example : pt 0 = !₂[(-√3), -1] := by
  have ha : ax 0 = -1 := rfl
  have hb : ay 0 = -1 := rfl
  ext k; fin_cases k <;> norm_num [pt, ha, hb]
example : pt 2 = !₂[0, 2] := by
  have ha : ax 2 = 0 := rfl
  have hb : ay 2 = 2 := rfl
  ext k; fin_cases k <;> norm_num [pt, ha, hb]
example : pt 4 = !₂[(17747 / 10927 * √3), -235 / 10927] := by
  have ha : ax 4 = 17747 / 10927 := rfl
  have hb : ay 4 = -235 / 10927 := rfl
  ext k; fin_cases k <;> norm_num [pt, ha, hb]
example : pt 8 = !₂[(-16956 / 18529 * √3), 38462 / 18529] := by
  have ha : ax 8 = -16956 / 18529 := rfl
  have hb : ay 8 = 38462 / 18529 := rfl
  ext k; fin_cases k <;> norm_num [pt, ha, hb]

-- Nine distinct points, in convex position.
example : D.card = 9 := by
  rw [D, Finset.card_image_of_injective _ pt_injective, Finset.card_univ, Fintype.card_fin]
example : ConvexIndep (D : Set ℝ²) := convexIndep_D

-- Squared distances are `d2 i j = 3 (a - a')^2 + (b - b')^2`; each vertex has three neighbours
-- at the common value `rad i`: 12 for the `A`s, 259428/10927 for the `B`s, 379164/18529 for the `C`s.
example (i j : Fin 9) : dist (pt i) (pt j) = √((d2 i j : ℚ) : ℝ) := dist_pt i j
example : ∀ i, ∀ j ∈ nbr i, d2 i j = rad i := d2_nbr
example : (nbr 0 = {1, 2, 5}) ∧ rad 0 = 12 := ⟨rfl, rfl⟩
example : (nbr 3 = {4, 5, 7}) ∧ rad 3 = 259428 / 10927 := ⟨rfl, rfl⟩
example : (nbr 6 = {2, 7, 8}) ∧ rad 6 = 379164 / 18529 := ⟨rfl, rfl⟩
example : (3 : ℚ) * (-1 - 1) ^ 2 + (-1 - -1) ^ 2 = 12 := by norm_num
example : (3 : ℚ) * (-1 - 0) ^ 2 + (-1 - 2) ^ 2 = 12 := by norm_num
example (i : Fin 9) : (nbr i).card = 3 := card_nbr i

-- Separating functionals: strictly largest at their own vertex.
example : ∀ i j, j ≠ i → val i j < val i i := val_lt

end Witness

/--
info: 'ErdosSwarm.Results.erdos_97_variants_three_equidistant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_97_variants_three_equidistant

/--
info: 'ErdosSwarm.Erdos97.convexIndep_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos97.convexIndep_D
