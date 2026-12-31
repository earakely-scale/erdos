import ErdosSwarm

/-! Check the shift and moment hypotheses and both conclusions. -/
open Finset ErdosSwarm.Erdos30

variable {K I X : Type*} [Field K] [Fintype I]
    (U B : Finset X) (hB : B ⊆ U) (w z : X → K)
    (hw : ∀ x ∈ U, w x ≠ 0) (hz : Set.InjOn z B)
    (V : I → X → K) (f : I → K) (hf : Function.Injective f)
    (hx : ∃ x ∈ U, ∀ i, V i x ≠ 0)
    (hs : ∀ x ∈ U, x ∉ B → ∃ y ∈ U, ∀ i, V i y = f i * V i x)
    (hm : ∀ i, ∀ r < B.card, ∑ x ∈ U, V i x * w x * z x ^ r = 0)

include hB hw hz hf hx hs hm

example : LinearIndependent K (fun i (x : U) => V i x.val) :=
  linearIndependent_of_shift_moments U B hB w z hw hz V f hf hx hs hm

example (hp : ∀ i j, ∑ x ∈ U, V i x * w x * V j x = 0) :
    2 * Fintype.card I ≤ U.card :=
  twice_card_le_of_shift_moments U B hB w z hw hz V f hf hx hs hm hp

omit hB hw hz hf hx hs hm

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A nonvacuous instance over `ZMod 5`: values 1, 2, 4 doubling along three points,
with the only break at the last one. -/
example : 2 * Fintype.card (Fin 1) ≤ (univ : Finset (Fin 3)).card :=
  twice_card_le_of_shift_moments (K := ZMod 5) (univ : Finset (Fin 3)) {2} (by decide)
    ![3, 4, 1] (fun _ => 1) (by decide) (by simp) (fun _ : Fin 1 => ![1, 2, 4]) (fun _ => 2)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide) (by decide) (by decide) (by decide)

#print axioms linearIndependent_of_shift_moments
#print axioms twice_card_le_of_shift_moments
