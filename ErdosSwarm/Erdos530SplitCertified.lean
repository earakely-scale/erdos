import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530HPerfectAlmostBipartite

/-!
# Erdős #530 — split certificates for h-perfection

See §2 of `MOBTERM_LK33.md` and §1 of `MOBTERM_LK40.md` in
`experiments/erdos530/upper-terminal-hperfect/`. The set `Z` consists of the surviving vertices.
The binary split permits any separating clique, including the empty set, a vertex or an edge.
We prove soundness and closure under restriction. The decision procedure and the numerical
certificates in the notes are outside the scope of this module.
-/

namespace ErdosSwarm.Erdos530HPerfect

open SimpleGraph

variable {V : Type*}

/-- The pieces left after splitting along cliques admit two-colourings after deleting
at most one vertex each. The apex may lie outside the piece. -/
inductive SplitCertified (G : SimpleGraph V) : Set V → Prop
  | apex (Z : Set V) (p : V) (c : (G.induce (Z \ {p})).Coloring Bool) : SplitCertified G Z
  | split (A B : Set V) (hK : G.IsClique (A ∩ B))
      (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
      (hA : SplitCertified G A) (hB : SplitCertified G B) : SplitCertified G (A ∪ B)

variable {G : SimpleGraph V} {Z W : Set V}

/-- Restricting the ambient induced graph to a side of a split embeds it into that side. -/
private def sideEmbedding (G : SimpleGraph V) (Z A : Set V) :
    (G.induce Z).induce {x : Z | x.val ∈ A} ↪g G.induce A where
  toFun x := ⟨x.val.val, x.property⟩
  inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : A => v.val) h))
  map_rel_iff' := Iff.rfl

/-- Soundness of split certificates for finite graphs (LK33 §2). -/
theorem SplitCertified.hPerfect [Finite V] (h : SplitCertified G Z) : HPerfect (G.induce Z) := by
  induction h with
  | apex Z p c =>
    by_cases hp : p ∈ Z
    · let f : (G.induce Z).induce {x | x ≠ (⟨p, hp⟩ : Z)} →g G.induce (Z \ {p}) :=
        { toFun := fun x => ⟨x.val.val, x.val.property, fun e => x.property (Subtype.ext e)⟩
          map_rel' := fun h => h }
      exact hPerfect_of_almost_bipartite ⟨p, hp⟩ (c.comp f)
    · rw [Set.sdiff_singleton_eq_self hp] at c
      exact hPerfect_of_coloring_bool c
  | split A B hK hsep _ _ ihA ihB =>
    refine HPerfect.of_clique_cover (A := {x | x.val ∈ A}) (B := {x | x.val ∈ B})
      (Set.eq_univ_of_forall fun x => x.property) ?_ ?_
      (ihA.of_embedding (sideEmbedding G _ A)) (ihB.of_embedding (sideEmbedding G _ B))
    · exact fun _ hx _ hy hne => hK hx hy (fun e => hne (Subtype.ext e))
    · exact fun x hx y hy => hsep x hx y hy

/-- A certificate restricts to every induced subgraph (LK40, Lemma 1). -/
theorem SplitCertified.mono (h : SplitCertified G Z) (hW : W ⊆ Z) : SplitCertified G W := by
  induction h generalizing W with
  | apex Z p c =>
    refine .apex W p (c.comp (G.induceHomOfLE ?_).toHom)
    exact fun _ hx => ⟨hW hx.1, hx.2⟩
  | split A B hK hsep _ _ ihA ihB =>
    have cover : (W ∩ A) ∪ (W ∩ B) = W := by
      rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left hW]
    rw [← cover]
    refine .split _ _ ?_ ?_ (ihA Set.inter_subset_right) (ihB Set.inter_subset_right)
    · exact fun _ hx _ hy => hK ⟨hx.1.2, hx.2.2⟩ ⟨hy.1.2, hy.2.2⟩
    · intro x hx y hy
      exact hsep x ⟨hx.1.2, fun h => hx.2 ⟨hx.1.1, h⟩⟩ y
        ⟨hy.1.2, fun h => hy.2 ⟨hy.1.1, h⟩⟩

/-! ### Two triangles joined by a bridge

The two sides share the bridge. Each contains an entire triangle, and deleting
any single vertex from the whole graph leaves the opposite triangle intact.
-/

namespace SplitCertified

private def barbell : SimpleGraph (Bool × Fin 3) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨ (x.2 = 0 ∧ y.2 = 0)

private def side (b : Bool) : Set (Bool × Fin 3) := {x | x.1 = b ∨ x.2 = 0}

private lemma side_cert (b : Bool) : SplitCertified barbell (side b) := by
  -- Delete vertex 2 of the triangle. Its vertex 0 is the centre of the remaining path.
  have valid : ∀ (t : Bool) (x y : Bool × Fin 3), x ∈ side t → x ≠ (t, 2) →
      y ∈ side t → y ≠ (t, 2) → barbell.Adj x y →
      decide (x = (t, 0)) ≠ decide (y = (t, 0)) := by
    simp only [side, Set.mem_ofPred_eq, barbell, fromRel_adj]
    decide
  exact .apex _ (b, 2) (Coloring.mk (fun x => decide (x.val = (b, 0)))
    fun {x y} => valid b x y x.property.1 x.property.2 y.property.1 y.property.2)

private lemma triangle_obstruction {S : Set (Bool × Fin 3)} (b : Bool)
    (h : ∀ i, (b, i) ∈ S) : IsEmpty ((barbell.induce S).Coloring Bool) := by
  refine ⟨fun c => ?_⟩
  have hi := c.injective_comp_of_pairwise_adj (fun i => ⟨(b, i), h i⟩) (by
    intro i j hij
    exact ⟨fun e => hij (congrArg Prod.snd e), .inl (.inl rfl)⟩)
  have := Fintype.card_le_of_injective _ hi
  simp at this

example (b : Bool) : IsEmpty ((barbell.induce (side b)).Coloring Bool) :=
  triangle_obstruction b (fun _ => .inl rfl)

example (p : Bool × Fin 3) : IsEmpty ((barbell.induce (Set.univ \ {p})).Coloring Bool) := by
  apply triangle_obstruction (!p.1)
  exact fun i => ⟨Set.mem_univ _, fun e => Bool.not_ne_self _ (congrArg Prod.fst e)⟩

example : SplitCertified barbell Set.univ := by
  have cover : side false ∪ side true = Set.univ := by
    ext ⟨b, i⟩
    cases b <;> simp [side]
  rw [← cover]
  refine .split _ _ ?_ ?_ (side_cert false) (side_cert true)
  · simp only [IsClique, Set.Pairwise, side, Set.mem_inter_iff, Set.mem_ofPred_eq,
      barbell, fromRel_adj]
    decide
  · simp only [side, Set.mem_sdiff, Set.mem_ofPred_eq, barbell, fromRel_adj]
    decide

end SplitCertified

end ErdosSwarm.Erdos530HPerfect
