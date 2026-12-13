import ErdosSwarm

/-! Check the terminal endpoint-weight estimate for Erdős #530 through the library root. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap93 (excess)
open ErdosSwarm.Erdos530Gap94 (Matched)
open ErdosSwarm.Erdos530Gap96 (diffCount)

example {M : ℕ} {G : SimpleGraph ℕ} {U A₀ : Finset ℕ} {V D : ℝ}
    (hU : U ⊆ host M) (hT : TerminalPacking M G U V D) (hA : A₀ ⊆ Icc 1 M) :
    (alphaW G (endW U A₀) U : ℝ) ≤ 2 * A₀.card + 2 * V + D :=
  endpoint_weight hU hT hA

example (G : SimpleGraph ℕ) : (alphaW G (endW ∅ ∅) ∅ : ℝ) ≤ 0 := by
  have hT : TerminalPacking 0 G ∅ 0 0 := by
    intro S hS _
    have : S = ∅ := subset_empty.mp hS
    subst S
    refine ⟨by simp [excess], ∅, fun _ => (false, 0), ?_, ?_⟩ <;> simp [Matched]
  simpa using endpoint_weight (empty_subset (host 0)) hT (empty_subset (Icc 1 0))

example (G : SimpleGraph ℕ) (U : Finset ℕ) : alphaW G (endW U ∅) U = 0 := by
  simp [alphaW, endW]

private def sites : Finset ℕ := {1, 2, 3}

-- The two pairs at distance one have four endpoints and contribute one unit of excess.
example : (∑ v ∈ sites, endW sites {1} v) = 4 ∧ diffCount sites 1 = 2 ∧
    (∑ d ∈ Icc 1 3, (diffCount sites d - 1)) = 1 := by decide

private abbrev edge13 : SimpleGraph ℕ := SimpleGraph.edge 1 3

private theorem packing_on_three_sites : ∀ S ∈ sites.powerset, edge13.IsIndepSet (S : Set ℕ) →
    (∑ d ∈ Icc 1 3, (diffCount S d - 1)) = 0 ∧
      ∃ A ∈ ((sites \ S) ×ˢ S).powerset, Matched S (sites \ S) A (fun _ => (false, 0)) ∧
        (((sites \ S) ×ˢ S) \ A).card ≤ 1 := by
  simp only [edge13, SimpleGraph.isIndepSet_iff, Set.Pairwise, mem_coe, SimpleGraph.edge_adj,
    Matched]
  decide

-- The seed {1, 2} has endpoint weight three. One discarded cross incidence makes (6) exact.
private theorem sharp_weight : (alphaW edge13 (endW sites {1}) sites : ℝ) = 3 := by
  have hT : TerminalPacking 3 edge13 sites 0 1 := by
    intro S hS hI
    obtain ⟨hv, A, _, hm, hd⟩ := packing_on_three_sites S (mem_powerset.mpr hS) hI
    refine ⟨?_, A, fun _ => (false, 0), hm, ?_⟩
    · unfold excess
      exact_mod_cast hv.le
    · exact_mod_cast hd
  have hU : sites ⊆ host 3 := by decide
  have hA : {1} ⊆ Icc 1 3 := by decide
  refine le_antisymm ((endpoint_weight hU hT hA).trans_eq (by norm_num)) ?_
  have hlow : 3 ≤ alphaW edge13 (endW sites {1}) sites := by
    calc
      3 = ∑ v ∈ ({1, 2} : Finset ℕ), endW sites {1} v := by decide
      _ ≤ alphaW edge13 (endW sites {1}) sites := by
        unfold alphaW
        apply le_sup (b := ({1, 2} : Finset ℕ))
          (f := fun S : Finset ℕ => ∑ v ∈ S, endW sites {1} v)
        simp only [mem_filter, mem_powerset]
        exact ⟨by decide, by
          simp [edge13, SimpleGraph.isIndepSet_iff, Set.Pairwise, SimpleGraph.edge_adj]⟩
  exact_mod_cast hlow

example : ¬TerminalPacking 3 edge13 sites 0 0 := by
  intro h
  have hU : sites ⊆ host 3 := by decide
  have hA : {1} ⊆ Icc 1 3 := by decide
  have bound := endpoint_weight hU h hA
  rw [sharp_weight] at bound
  norm_num at bound

/-- info: 'ErdosSwarm.Erdos530Marginal.endpoint_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.endpoint_weight
