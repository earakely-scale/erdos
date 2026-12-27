import ErdosSwarm.Erdos530FoldBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Erdős #530 in Lean P9ea: `τ ≤ w ν` for connected families under a tree decomposition

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD.md` §2.5.
`T` is a tree on the finite set `I`, and `bag : I → Finset V` is a tree decomposition of `G`: both
ends of each edge share a bag, and the nodes whose bag contains a given vertex induce a connected
subgraph of `T`. Every bag has at most `w` vertices.

**Lean-checked here:**

* `exists_packing_cover_of_tree`: every finite family of connected vertex sets has a pairwise
  disjoint subfamily `P` and a set of at most `w * |P|` vertices that meets every member.
* `exists_hPerfect_deletion_of_tree`: deleting at most `w * |P|` vertices, for a packing `P` of
  connected vertex sets that are not h-perfect, leaves an h-perfect graph.

**Proof.** Root `T` at `r`. Take the member `A` whose topmost node `i` is deepest, delete the bag of
`i`, drop the members that meet it, and repeat. `Below T r i` is the set of nodes below `i`. An edge
of `T` leaves it only from `i` to a node above `i`. So all nodes that meet `A` lie below `i`. If a
remaining member shared a vertex with `A`, all its nodes would lie strictly below `i`, against the
choice of `A`.

The path case, with windows as bags, is `Erdos530FoldBound`. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V I : Type*}

/-- In a tree, the neighbour of `x` one step closer to `r` is unique. -/
lemma eq_of_adj_of_dist {T : SimpleGraph I} (hT : T.IsTree) {r x y z : I} (hy : T.Adj x y)
    (hz : T.Adj x z) (hy' : T.dist y r + 1 = T.dist x r) (hz' : T.dist z r + 1 = T.dist x r) :
    y = z := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist y r
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist z r
  have h1 : (Walk.cons hy p).IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hp, hy'])
  have h2 : (Walk.cons hz q).IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hq, hz'])
  have h := congrArg (fun w : T.Path x r => w.1.snd)
    ((hT.isAcyclic.subsingleton_path x r).elim ⟨_, h1⟩ ⟨_, h2⟩)
  simpa using h

/-- `x` lies below `i` in the tree `T` rooted at `r`. -/
def Below (T : SimpleGraph I) (r i x : I) : Prop := T.dist x r = T.dist x i + T.dist i r

/-- An edge leaves the nodes below `i` only from `i` to a node above `i`. -/
lemma Below.adj {T : SimpleGraph I} (hT : T.IsTree) {r i x y : I} (hx : Below T r i x)
    (h : T.Adj x y) (hi : x ≠ i ∨ T.dist i r ≤ T.dist y r) : Below T r i y := by
  unfold Below at *
  have t1 := hT.connected.dist_triangle (u := y) (v := i) (w := r)
  have t2 := hT.connected.dist_triangle (u := y) (v := x) (w := i)
  have t3 : T.dist y x = 1 := dist_eq_one_iff_adj.2 h.symm
  have hc := hT.dist_eq_dist_add_one_of_adj r h
  rw [dist_comm (u := r) (v := x), dist_comm (u := r) (v := y)] at hc
  by_cases hxi : x = i
  · subst hxi
    have : T.dist x x = 0 := dist_self
    have := hi.resolve_left (fun h => h rfl)
    omega
  rcases hc with hc | hc
  · -- `y` is the parent of `x`, which is the next node on the way to `i`
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x i
    cases p with
    | nil => exact absurd rfl hxi
    | @cons _ z _ hz p =>
      have h1 := dist_le p
      have h2 := hT.connected.dist_triangle (u := z) (v := i) (w := r)
      have h3 := hT.connected.dist_triangle (u := x) (v := z) (w := r)
      have h4 : T.dist x z = 1 := dist_eq_one_iff_adj.2 hz
      rw [Walk.length_cons] at hp
      obtain rfl := eq_of_adj_of_dist (r := r) hT h hz (by omega) (by omega)
      omega
  · omega

/-- Let `U` be connected, and let no edge inside the subtree of a vertex of `U` leave the nodes
below `i`. If one node that meets `U` is below `i`, then all of them are. -/
lemma below_of_connected {G : SimpleGraph V} {T : SimpleGraph I} (hT : T.IsTree)
    {bag : I → Finset V} (hE : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (hV : ∀ v, (T.induce {i | v ∈ bag i}).Connected) {r i : I} {U : Set V}
    (hU : (G.induce U).Connected)
    (hi : ∀ v ∈ U, ∀ x y, v ∈ bag x → v ∈ bag y → x ≠ i ∨ T.dist i r ≤ T.dist y r)
    {v₀ : V} (hv₀ : v₀ ∈ U) {j₀ : I} (hj₀ : v₀ ∈ bag j₀) (hb : Below T r i j₀) :
    ∀ v ∈ U, ∀ j, v ∈ bag j → Below T r i j := by
  have one : ∀ v ∈ U, ∀ x, v ∈ bag x → Below T r i x → ∀ j, v ∈ bag j → Below T r i j := by
    intro v hv x hx hbx j hj
    have key : ∀ a b : {i | v ∈ bag i}, (T.induce {i | v ∈ bag i}).Walk a b →
        Below T r i a → Below T r i b := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a b c h _ ih => exact fun ha => ih (ha.adj hT h (hi v hv a b a.2 b.2))
    obtain ⟨w⟩ := (hV v).preconnected ⟨x, hx⟩ ⟨j, hj⟩
    exact key _ _ w hbx
  have key : ∀ a b : U, (G.induce U).Walk a b → (∀ j, (a : V) ∈ bag j → Below T r i j) →
      ∀ j, (b : V) ∈ bag j → Below T r i j := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c h _ ih =>
      intro ha
      obtain ⟨x, hx, hx'⟩ := hE a b h
      exact ih (one b b.2 x hx' (ha x hx))
  intro v hv
  obtain ⟨w⟩ := hU.preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
  exact key _ _ w (one v₀ hv₀ j₀ hj₀ hb)

/-- **Result 1.** With bags of at most `w` vertices, `w` vertices per packed set meet every member
of a finite family of connected sets. -/
theorem exists_packing_cover_of_tree [DecidableEq V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} (hT : T.IsTree) (bag : I → Finset V) {w : ℕ}
    (hw : ∀ i, (bag i).card ≤ w) (hE : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (hV : ∀ v, (T.induce {i | v ∈ bag i}).Connected)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have htop : ∀ U : Finset V, ∃ i : I, U.Nonempty → (∃ v ∈ U, v ∈ bag i) ∧
      ∀ j, (∃ v ∈ U, v ∈ bag j) → T.dist i r ≤ T.dist j r := by
    intro U
    by_cases h : U.Nonempty
    · obtain ⟨v, hv⟩ := h
      obtain ⟨⟨j, hj⟩⟩ := (hV v).nonempty
      obtain ⟨i, hi, hm⟩ := Set.exists_min_image {j | ∃ v ∈ U, v ∈ bag j} (fun j => T.dist j r)
        (Set.toFinite _) ⟨j, v, hv, hj⟩
      exact ⟨i, fun _ => ⟨hi, hm⟩⟩
    · exact ⟨r, fun h' => absurd h' h⟩
  choose top htop using htop
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  subst hn
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, ∅, by simp, by simp⟩
  have hU : ∀ U ∈ F, U.Nonempty := fun U h => by
    obtain ⟨⟨x, hx⟩⟩ := (hF U h).nonempty
    exact ⟨x, hx⟩
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image (fun U => T.dist (top U) r) hne
  obtain ⟨⟨a, haA, ha⟩, hA1⟩ := htop A (hU A hA)
  set F' := F.filter (Disjoint · (bag (top A))) with hF'
  have hAF' : A ∉ F' := fun h => Finset.disjoint_left.1 (Finset.mem_filter.1 h).2 haA ha
  have hlt : F'.card < F.card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hAF' (h hA)⟩
  obtain ⟨P, hP, hPd, C, hC, hCF⟩ := ih _ hlt F' (fun U h => hF U (Finset.mem_filter.1 h).1) rfl
  have hbA := below_of_connected hT hE hV (r := r) (i := top A) (hF A hA)
    (fun v hv _ y _ hy => .inr (hA1 y ⟨v, hv, hy⟩)) haA ha (by simp [Below])
  have hdis : ∀ U ∈ F', Disjoint A U := by
    intro U hUF
    obtain ⟨hUF, hUW⟩ := Finset.mem_filter.1 hUF
    refine Finset.disjoint_left.2 fun x hxA hxU => ?_
    have hni : ∀ v ∈ U, ∀ y, v ∈ bag y → y ≠ top A := fun v hv y hy e =>
      Finset.disjoint_left.1 hUW hv (e ▸ hy)
    obtain ⟨⟨j, hj⟩⟩ := (hV x).nonempty
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := htop U (hU U hUF)
    have h1 : Below T r (top A) (top U) := below_of_connected hT hE hV (hF U hUF)
      (fun v hv y _ hy _ => .inl (hni v hv y hy)) hxU hj (hbA x hxA j hj) u hu _ hu'
    have h2 := hT.connected.pos_dist_of_ne (hni u hu _ hu')
    have h3 := hmax U hUF
    unfold Below at h1
    omega
  refine ⟨insert A P, Finset.insert_subset hA (hP.trans (Finset.filter_subset _ _)), ?_,
    bag (top A) ∪ C, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hPd.insert fun U h _ => hdis U (hP h)
  · rw [Finset.card_insert_of_notMem fun h => hAF' (hP h)]
    calc (bag (top A) ∪ C).card ≤ (bag (top A)).card + C.card := Finset.card_union_le _ _
      _ ≤ w + w * P.card := Nat.add_le_add (hw _) hC
      _ = w * (P.card + 1) := by ring
  · intro U h hd
    rw [Finset.disjoint_union_right] at hd
    exact hCF U (Finset.mem_filter.2 ⟨h, hd.1⟩) hd.2

/-- **Result 2, the deletion bound.** -/
theorem exists_hPerfect_deletion_of_tree [Finite V] [DecidableEq V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} (hT : T.IsTree) (bag : I → Finset V) {w : ℕ}
    (hw : ∀ i, (bag i).card ≤ w) (hE : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (hV : ∀ v, (T.induce {i | v ∈ bag i}).Connected) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ P, (G.induce (U : Set V)).Connected ∧ ¬ HPerfect (G.induce (U : Set V))) ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ HPerfect (G.induce {v | v ∉ C}) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨P, hP, hd, C, hC, h⟩ := exists_packing_cover_of_tree hT bag hw hE hV
    (Finset.univ.filter fun U : Finset V =>
      (G.induce (U : Set V)).Connected ∧ ¬ HPerfect (G.induce (U : Set V)))
    fun U hU => (Finset.mem_filter.1 hU).2.1
  refine ⟨P, hd, fun U hU => (Finset.mem_filter.1 (hP hU)).2, C, hC, ?_⟩
  by_contra hn
  have e : {v | v ∉ C} = ((Cᶜ : Finset V) : Set V) := by ext; simp
  rw [e] at hn
  obtain ⟨A, hA, hA'⟩ := exists_connected_of_not_hPerfect _ hn
  exact h A (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA'⟩)
    (Finset.disjoint_left.2 fun x hx => Finset.mem_compl.1 (hA hx))

end ErdosSwarm.Erdos530HPerfect
