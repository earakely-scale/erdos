import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos762`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos762/Check762.lean`

FC `762.lean`'s `erdos_762` and `erdos_762.variants.steiner`, restated token for token and checked
against `type_of%` by `rfl`; the Results exports; the witness's three invariants; the CNFs' shape
(the headers `p cnf 114 577` of `col6.cnf` and `p cnf 60 532` of `cocol3.cnf`); and the axioms,
pinned. `python3 experiments/erdos762/check.py` rechecks the witness without the SAT solver.
-/

namespace Erdos762

universe u

-- FC's `Type*` is pinned to `Type u` on both sides.
example : (type_of% @Erdos762.erdos_762.{u}) =
    ¬ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 5 → 4 ≤ G.cochromaticNumber →
        G.chromaticNumber ≤ G.cochromaticNumber + 2 := rfl

example : (type_of% @Erdos762.erdos_762.variants.steiner) =
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 := rfl

example : type_of% @Erdos762.erdos_762 := ErdosSwarm.Results.erdos_762

example : type_of% @Erdos762.erdos_762.variants.steiner :=
  ErdosSwarm.Results.erdos_762_variants_steiner

end Erdos762

namespace ErdosSwarm.Erdos762

-- The witness on `Fin 19` itself: `G.comap (Equiv.refl _)` is `G`.
example : G.comap (Equiv.refl (Fin 19)) = G := rfl

example : G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 :=
  ⟨cliqueNum_eq (Equiv.refl _), cochromaticNumber_eq (Equiv.refl _),
    chromaticNumber_eq (Equiv.refl _)⟩

-- `G` is `K₅`-free with `ζ = 4` but `χ = 7 > ζ + 2`.
example : G.CliqueFree 5 ∧ G.chromaticNumber = G.cochromaticNumber + 3 := by
  have h₁ : G.chromaticNumber = 7 := chromaticNumber_eq (Equiv.refl _)
  have h₂ : G.cochromaticNumber = 4 := cochromaticNumber_eq (Equiv.refl _)
  refine ⟨cliqueFree (Equiv.refl _), ?_⟩
  rw [h₁, h₂]
  rfl

-- `93` edges; the CNFs have `19 + 6 · 93 = 577` and `19 + 3 · C(19, 2) = 532` clauses.
example : edges.length = 93 ∧ Fcol.length = 577 ∧ Fcocol.length = 532 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos762.steiner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms steiner

/-- info: 'ErdosSwarm.Erdos762.erdos_762' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_762

/--
info: 'ErdosSwarm.Results.erdos_762_variants_steiner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_762_variants_steiner

end ErdosSwarm.Erdos762
