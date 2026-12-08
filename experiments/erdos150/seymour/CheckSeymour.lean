import ErdosSwarm

/-!
# Check: Erdős #150, `erdos_150.variants.seymour` and `erdos_150.variants.erdos_nesetril`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos150/seymour/CheckSeymour.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos150.erdos_150.variants.seymour :=
  ErdosSwarm.Results.erdos_150_variants_seymour

example : type_of% @_root_.Erdos150.erdos_150.variants.erdos_nesetril :=
  ErdosSwarm.Results.erdos_150_variants_erdos_nesetril

-- The same statements, written out token for token as in FC 150.lean.
section Literal

open Filter
open scoped Topology

namespace Erdos150

example (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) :=
  ErdosSwarm.Results.erdos_150_variants_seymour m

example : ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m :=
  ErdosSwarm.Results.erdos_150_variants_erdos_nesetril

-- The definitions they rest on, unfolded.
example {V : Type*} (G : SimpleGraph V) (T : Set V) :
    IsMinimalCut G T ↔ ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected :=
  Iff.rfl

example (n : ℕ) : maxMinimalCuts n =
    sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k} :=
  rfl

end Erdos150

end Literal

section Cases

open SimpleGraph Erdos150 ErdosSwarm.Erdos150

-- `m = 0` and `m = 1` of Seymour's bound.
example : 1 ≤ maxMinimalCuts 2 := by simpa using seymour 0
example : 3 ≤ maxMinimalCuts 5 := by simpa using seymour 1

-- `c(5) ≥ 5`, so `c(3·1+2) ≠ 3^1`.
example : 5 ≤ maxMinimalCuts 5 := five_le_maxMinimalCuts
example : maxMinimalCuts (3 * 1 + 2) ≠ 3 ^ 1 := by
  have := five_le_maxMinimalCuts
  norm_num
  omega

-- The 5-cycle has at least 5 minimal cuts, the pairs `{i, i+2}`.
example : 5 ≤ {T : Set (Fin 5) | IsMinimalCut (cycleGraph 5) T}.ncard := five_le_ncard_c5
example : IsMinimalCut (cycleGraph 5) (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
  isMinimalCut_of_finset _ _ (by decide +kernel) (by decide +kernel)

-- Exactly 5 (from cx-north-wren's review): among all 32 subsets, the Finset form of a
-- minimal cut holds for exactly the pairs in `c5Cuts`.
example :
    (Finset.univ.filter fun T : Finset (Fin 5) =>
      ¬ ((cycleGraph 5).induce ((T : Set (Fin 5))ᶜ)).Preconnected ∧
        ∀ S ∈ T.powerset, S ≠ T →
          ((cycleGraph 5).induce ((S : Set (Fin 5))ᶜ)).Preconnected) = c5Cuts := by
  decide +kernel

-- The same exact count for the FC `IsMinimalCut` on `Set (Fin 5)`: the 5-cycle has exactly
-- 5 minimal cuts.
example : {T : Set (Fin 5) | IsMinimalCut (cycleGraph 5) T}.ncard = 5 := by
  have hfil : (Finset.univ.filter fun T : Finset (Fin 5) =>
      ¬ ((cycleGraph 5).induce ((T : Set (Fin 5))ᶜ)).Preconnected ∧
        ∀ S ∈ T.powerset, S ≠ T →
          ((cycleGraph 5).induce ((S : Set (Fin 5))ᶜ)).Preconnected) = c5Cuts := by
    decide +kernel
  have key : {T : Set (Fin 5) | IsMinimalCut (cycleGraph 5) T} =
      (fun T : Finset (Fin 5) => (T : Set (Fin 5))) '' (c5Cuts : Set (Finset (Fin 5))) := by
    ext T
    obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 5), (F : Set (Fin 5)) = T :=
      ⟨(Set.toFinite T).toFinset, Set.Finite.coe_toFinset _⟩
    constructor
    · intro hT
      refine ⟨F, ?_, rfl⟩
      rw [Finset.mem_coe, ← hfil, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hT.1, fun S hS hne => hT.2 _ ?_⟩
      exact Finset.coe_ssubset.2 (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hS, hne⟩)
    · rintro ⟨T, hT, hTF⟩
      rw [← hTF]
      exact isMinimalCut_of_finset _ T (c5Cuts_spec T hT).1 (c5Cuts_spec T hT).2
  rw [key, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    c5Cuts_card]

-- An adjacent pair is not a cut of the 5-cycle: the remaining path `2 - 3 - 4` is connected.
example : ((cycleGraph 5).induce ((({0, 1} : Finset (Fin 5)) : Set (Fin 5))ᶜ)).Preconnected := by
  decide +kernel

-- Distinct choices of one vertex per path give distinct cuts.
example : cut (m := 2) ![0, 1] ≠ cut ![0, 2] := fun h => by
  have := congrFun (cut_injective h) 1
  revert this
  decide

end Cases

#print axioms ErdosSwarm.Results.erdos_150_variants_seymour
#print axioms ErdosSwarm.Results.erdos_150_variants_erdos_nesetril
