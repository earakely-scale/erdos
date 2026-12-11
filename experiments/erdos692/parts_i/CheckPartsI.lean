import ErdosSwarm

/-!
# Fixture: Erdős #692, `parts.i` (`δ₁(n, ·)` is not unimodular for every `n`)

Checks through `import ErdosSwarm` that the Formal Conjectures statement
`Erdos692.erdos_692.parts.i`, restated token for token, follows from
`ErdosSwarm.Erdos692.parts_i` and from the Results export. It also checks that the hypothesis is
not vacuous (the chosen `delta` is admissible, with the values `7/20`, `1/3`, `38/105` at
`(3, 6)`, `(3, 7)`, `(3, 8)`, plus `δ₁(3, 4) = 0` and `δ₁(2, 4) = 1/3`), that `delta 3` is not
unimodular on `(4, ∞)`, and that `UnimodularOn` itself is satisfiable.
-/

namespace Erdos692

open Filter

/-- The FC statement `erdos_692.parts.i`, token for token. -/
example :
    ¬ ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) → ∀ n, UnimodularOn (δ n) (n + 1) :=
  ErdosSwarm.Erdos692.parts_i

example :
    ¬ ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) → ∀ n, UnimodularOn (δ n) (n + 1) :=
  ErdosSwarm.Results.erdos_692_parts_i

example : type_of% @Erdos692.erdos_692.parts.i := ErdosSwarm.Results.erdos_692_parts_i

/-- The hypothesis is satisfiable: every `δ₁(a, b)` exists. -/
example (a b : ℕ) : ∃ d : ℝ, IsDelta₁ a b d := ErdosSwarm.Erdos692.exists_isDelta₁ a b
example : ∀ a b, IsDelta₁ a b (ErdosSwarm.Erdos692.delta a b) :=
  ErdosSwarm.Erdos692.isDelta₁_delta

/-- The chosen values at `(3, 6)`, `(3, 7)`, `(3, 8)`. -/
example : ErdosSwarm.Erdos692.delta 3 6 = 7 / 20 :=
  ErdosSwarm.Erdos692.delta_three_six (ErdosSwarm.Erdos692.isDelta₁_delta 3 6)
example : ErdosSwarm.Erdos692.delta 3 7 = 1 / 3 :=
  ErdosSwarm.Erdos692.delta_three_seven (ErdosSwarm.Erdos692.isDelta₁_delta 3 7)
example : ErdosSwarm.Erdos692.delta 3 8 = 38 / 105 :=
  ErdosSwarm.Erdos692.delta_three_eight (ErdosSwarm.Erdos692.isDelta₁_delta 3 8)

/-- Two more values: `(3, 4)` contains no integer, so `δ₁(3, 4) = 0`; `(2, 4) = {3}`, so
`δ₁(2, 4) = 1/3`. -/
example : ErdosSwarm.Erdos692.delta 3 4 = 0 := by
  have := ErdosSwarm.Erdos692.delta_eq (M := 1) (c := 0) (by decide) (by decide) (by decide)
    (ErdosSwarm.Erdos692.isDelta₁_delta 3 4)
  rw [this]; norm_num
example : ErdosSwarm.Erdos692.delta 2 4 = 1 / 3 := by
  have := ErdosSwarm.Erdos692.delta_eq (M := 3) (c := 1) (by decide) (by decide) (by decide)
    (ErdosSwarm.Erdos692.isDelta₁_delta 2 4)
  rw [this]; norm_num

/-- `δ 3` is not unimodular on `(4, ∞)`, for the chosen `delta` and for every admissible `δ`. -/
example : ¬ UnimodularOn (ErdosSwarm.Erdos692.delta 3) (3 + 1) :=
  ErdosSwarm.Erdos692.not_unimodularOn_three _ ErdosSwarm.Erdos692.isDelta₁_delta
example (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, IsDelta₁ a b (δ a b)) : ¬ UnimodularOn (δ 3) 4 :=
  ErdosSwarm.Erdos692.not_unimodularOn_three δ hδ

/-- `UnimodularOn` is satisfiable: `m ↦ -m` peaks at `M = 1` on `(0, ∞)`. -/
example : UnimodularOn (fun m : ℕ => -(m : ℝ)) 0 := by
  refine ⟨1, by norm_num, ?_, ?_⟩
  · intro x hx y hy _
    simp only [Set.mem_Ioc] at hx hy
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    subst hx1 hy1; exact le_rfl
  · intro x _ y _ hxy
    show -(y : ℝ) ≤ -(x : ℝ)
    exact neg_le_neg (Nat.cast_le.mpr hxy)

end Erdos692

/--
info: 'ErdosSwarm.Erdos692.parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos692.parts_i

/--
info: 'ErdosSwarm.Results.erdos_692_parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_692_parts_i

/--
info: 'ErdosSwarm.Erdos692.exists_isDelta₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos692.exists_isDelta₁
