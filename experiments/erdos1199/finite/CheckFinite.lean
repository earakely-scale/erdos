import ErdosSwarm

/-!
Fixture for Erdős #1199, finite version: for every finite colouring of `ℕ` and every `m`, some
`m`-element `A` has `A + A` monochromatic.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Pointwise

/-- The statement, restated. -/
example {κ : Type*} [Finite κ] (color : ℕ → κ) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧
      ∀ n ∈ ((A : Set ℕ) + A), ∀ n' ∈ ((A : Set ℕ) + A), color n = color n' :=
  ErdosSwarm.Erdos1199.exists_finset_mono_sumset color m

/-- Hindman's 3-colouring with `m = 5`: a 5-element `A` with `A + A` monochromatic. -/
example : ∃ A : Finset ℕ, A.card = 5 ∧
    ∀ n ∈ ((A : Set ℕ) + A), ∀ n' ∈ ((A : Set ℕ) + A),
      ErdosSwarm.Erdos1199.color n = ErdosSwarm.Erdos1199.color n' :=
  ErdosSwarm.Erdos1199.exists_finset_mono_sumset ErdosSwarm.Erdos1199.color 5

/-- The contrast with `three`: Hindman's colouring has monochromatic `A + A` for finite `A` of
every size, but for no infinite `A`. -/
example : (∀ m : ℕ, ∃ A : Finset ℕ, A.card = m ∧
      ∀ n ∈ ((A : Set ℕ) + A), ∀ n' ∈ ((A : Set ℕ) + A),
        ErdosSwarm.Erdos1199.color n = ErdosSwarm.Erdos1199.color n') ∧
    ∀ A : Set ℕ, A.Infinite → ∃ n ∈ (A + A), ∃ n' ∈ (A + A),
      ErdosSwarm.Erdos1199.color n ≠ ErdosSwarm.Erdos1199.color n' := by
  refine ⟨ErdosSwarm.Erdos1199.exists_finset_mono_sumset ErdosSwarm.Erdos1199.color,
    fun A hA => ?_⟩
  obtain ⟨a, haA, ha⟩ := hA.exists_gt 0
  obtain ⟨b, hbA, hb⟩ := hA.exists_gt (4 * a)
  exact ⟨a + b, Set.add_mem_add haA hbA, b + b, Set.add_mem_add hbA hbA,
    ErdosSwarm.Erdos1199.color_add_ne ha hb.le⟩

/--
info: 'ErdosSwarm.Erdos1199.exists_finset_mono_sumset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1199.exists_finset_mono_sumset
