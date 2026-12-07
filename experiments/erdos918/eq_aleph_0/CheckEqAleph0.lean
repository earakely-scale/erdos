import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos918` (Formal Conjectures `Erdos918.erdos_918.variants.eq_aleph_0.*`
and `eq_aleph_0_all_subgraphs.*`, the four `textbook` items). Run with
`lake env lean -DwarningAsError=true` on this file.
-/

universe u

open scoped Cardinal Ordinal
open Cardinal SimpleGraph ErdosSwarm.Erdos918

/- ### The four exports, via `type_of%` -/

example : type_of% @_root_.Erdos918.erdos_918.variants.eq_aleph_0.parts.i :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_i

example : type_of% @_root_.Erdos918.erdos_918.variants.eq_aleph_0.parts.ii :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_ii

example : type_of% @_root_.Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.i :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_i

example : type_of% @_root_.Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_ii

/- ### The four exports, written out token for token as in FC `918.lean` -/

example :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_i

example :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ₁), H.coe.chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_i

example :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_ii

example :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_ii

/- ### The exports at a concrete universe -/

example : ¬∃ (V : Type) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
    ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal = ℵ₀ :=
  eq_aleph_0_parts_i.{0}

example : ¬∃ (V : Type 1) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ :=
  eq_aleph_0_parts_ii.{1}

/- ### The helper lemmas on instances -/

/-- The edgeless graph on `ℕ` has chromatic cardinal at most `1`, hence not `ℵ₀`. -/
example : (⊥ : SimpleGraph ℕ).chromaticCardinal ≤ 1 :=
  chromaticCardinal_le_one _ fun _ _ h => h

example : (⊥ : SimpleGraph ℕ).chromaticCardinal ≠ ℵ₀ :=
  chromaticCardinal_ne_aleph0 _ fun _ _ h => h

/-- The even numbers are independent in the graph joining `n` and `n + 1`; the graph they induce
does not have chromatic cardinal `ℵ₀`. -/
example : ((SimpleGraph.fromRel fun a b : ℕ => b = a + 1).induce {n | Even n}).chromaticCardinal
    ≠ ℵ₀ := by
  refine chromaticCardinal_induce_ne_aleph0 _ ?_
  intro a ha b hb _ hab
  simp only [Set.mem_ofPred_eq] at ha hb
  rcases hab with ⟨-, h | h⟩ <;> subst h <;> simp_all [Nat.even_add_one]

/-- The parity colouring of that path is proper with `2 < cof ℵ₀` colours, so the pigeonhole lemma
gives an independent set of size `ℵ₀`. -/
example : ∃ S : Set ℕ, (SimpleGraph.fromRel fun a b : ℕ => b = a + 1).IsIndepSet S ∧ #S = ℵ₀ := by
  let c : (SimpleGraph.fromRel fun a b : ℕ => b = a + 1).Coloring (ULift (Fin 2)) :=
    Coloring.mk (fun n => ULift.up ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩) (by
      rintro a b ⟨-, h | h⟩ <;> subst h <;> simp only [ne_eq, ULift.up.injEq, Fin.mk.injEq] <;>
        omega)
  refine exists_isIndepSet_of_coloring c ℵ₀ (by simp) le_rfl ?_
  rw [isRegular_aleph0.cof_ord]
  simp

/-- The edgeless subgraph keeps its vertex set. -/
example (W : Set ℕ) : (edgelessSubgraph (⊤ : SimpleGraph ℕ) W).verts = W := rfl

#print axioms ErdosSwarm.Erdos918.eq_aleph_0_parts_i
#print axioms ErdosSwarm.Erdos918.eq_aleph_0_parts_ii
#print axioms ErdosSwarm.Erdos918.eq_aleph_0_all_subgraphs_parts_i
#print axioms ErdosSwarm.Erdos918.eq_aleph_0_all_subgraphs_parts_ii
#print axioms ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_i
#print axioms ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_parts_ii
#print axioms ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_i
#print axioms ErdosSwarm.Results.erdos_918_variants_eq_aleph_0_all_subgraphs_parts_ii
