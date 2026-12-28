import ErdosSwarm.Erdos530Marginal.BlockExample
import ErdosSwarm.Erdos530Marginal.TerminalBudgetA
import ErdosSwarm.Erdos530StoppedLeaves
import ErdosSwarm.Erdos530LabelLoads

/-!
# Erdős #530 P9fa: the block example is a final leaf of the refiner

`BlockExample.lean` (P9ez) puts blocks of `K` sites on a Sidon set and joins the sites of each block.
This file runs the final refinement on that host and answers No to every query, which is the run for
the empty target.

* `BlockRelations K C`: every nontrivial additive relation in `C` has an edge of `blockGraph K`.
* `exists_leaf_of_blockRelations`: such a `C` has, for `2 K < L`, a final leaf that keeps every site
  and has edges only inside blocks. After deleting at most `140 K L²` sites it is a disjoint union
  of cliques, so its clique rows are tight in every box.
* `frequently_leaf_blocks`: for infinitely many `M` this gives final leaves with `K` disjoint
  independent Sidon sets of total size at least `√(K/2) √M - K`, and `o(√M)` deletions suffice.

**Proof.** Two sites in different blocks lie in at most `16 K²` active four-sets, because an additive
four-set takes two sites from each of its two blocks. So rule 4 only asks about pairs inside a block,
and the other rules never fire. At the end `ncard_nonedge_diff_le` bounds, for each length below
`2 K`, the number of pairs of this length that are not joined.

So the condition on `K` disjoint Sidon sets in the conditional `1/√2` theorem of P9ey can't exclude
all final leaves at the constant `√(K/2)`, up to the additive `K`. The leaves here satisfy the
deletion hypothesis, so they are no counterexample to it.

**Not Lean-checked:** the deletion hypothesis for other leaves, which is open. No bound for Sidon
subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530HPerfect ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces LinkAction advance chooseQuery
  active steps)
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds queryT runT followT)
open ErdosSwarm.Erdos530Gap.Refinement.Accounting (quads_uniform active_sub)
open scoped Classical

/-- Every nontrivial additive relation in `C` contains an edge of the block graph. -/
def BlockRelations (K : ℕ) (C : Finset ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C, x + y = z + w → x ≠ z → x ≠ w →
    (blockGraph K).Adj x z ∨ (blockGraph K).Adj x w

/-- Only edges inside blocks have been added, and nothing has been removed. -/
structure InBlocks (K : ℕ) (C : Finset ℕ) (s : State) : Prop where
  fixed : s.fixed = ∅
  live : s.live = C
  triples : s.triples = ∅
  edges : ∀ e ∈ s.edges, ∃ x ∈ C, ∃ y ∈ C, (blockGraph K).Adj x y ∧ e = {x, y}

/-- The sites of `C` in the block of `x`. -/
def block (K : ℕ) (C : Finset ℕ) (x : ℕ) : Finset ℕ := C.filter fun y => y / (2 * K) = x / (2 * K)

theorem card_block_le {K : ℕ} (hK : 0 < K) (C : Finset ℕ) (x : ℕ) : #(block K C x) ≤ 2 * K := by
  have h : block K C x ⊆ Ico (2 * K * (x / (2 * K))) (2 * K * (x / (2 * K)) + 2 * K) := by
    intro y hy
    have h1 := (mem_filter.1 hy).2
    have h2 := Nat.div_add_mod y (2 * K)
    have h3 := Nat.mod_lt y (show 0 < 2 * K by omega)
    rw [h1] at h2
    exact mem_Ico.2 (by omega)
  simpa using card_le_card h

private lemma choose_some {s : State} {F : Faces} {k d : ℕ} {a : LinkAction} {q : Query}
    (h : chooseQuery s F k d a = some q) :
    q.face ⊆ s.live ∧ #q.face = k ∧ d ≤ #(F.filter fun t => q.face ⊆ t) ∧ q.action = a := by
  unfold chooseQuery at h
  dsimp only at h
  split at h
  next hex =>
    cases Option.some.inj h
    obtain ⟨hm, hdeg⟩ := mem_filter.mp (Classical.choose_spec hex)
    obtain ⟨hlive, hsize⟩ := mem_powersetCard.mp hm
    exact ⟨hlive, hsize, hdeg, rfl⟩
  next => contradiction

/-- An active four-set consists of four sites with one additive relation. -/
private lemma active_spec {s : State} {t : Finset ℕ} (ht : t ∈ active s) :
    ∃ a ∈ s.live, ∃ b ∈ s.live, ∃ c ∈ s.live, ∃ d ∈ s.live,
      a < b ∧ b < c ∧ c < d ∧ a + d = b + c ∧ t = {a, b, c, d} := by
  obtain ⟨⟨a, b, c, d⟩, hk, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := mem_additiveQuadruples.1 hk
  exact ⟨a, h1, b, h2, c, h3, d, h4, h5, h6, h7, h8, rfl⟩

private lemma blocks_of_four {K a b c d : ℕ} {C : Finset ℕ} (hC : BlockRelations K C)
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a < b) (hbc : b < c) (h : a + d = b + c) :
    (a / (2 * K) = b / (2 * K) ∧ d / (2 * K) = c / (2 * K)) ∨
      (a / (2 * K) = c / (2 * K) ∧ d / (2 * K) = b / (2 * K)) := by
  have h1 := hC a ha d hd b hb c hc h (by omega) (by omega)
  have h2 := hC d hd a ha b hb c hc (by omega) (by omega) (by omega)
  have h3 := hC b hb c hc a ha d hd (by omega) (by omega) (by omega)
  have h4 := hC c hc b hb a ha d hd (by omega) (by omega) (by omega)
  simp only [blockGraph] at h1 h2 h3 h4
  generalize a / (2 * K) = a' at *
  generalize b / (2 * K) = b' at *
  generalize c / (2 * K) = c' at *
  generalize d / (2 * K) = d' at *
  omega

/-- Two sites in different blocks lie in few active four-sets. -/
private lemma card_active_cross {K : ℕ} (hK : 0 < K) {C : Finset ℕ} (hC : BlockRelations K C)
    {s : State} (hs : s.live = C) {x y : ℕ} (hxy : x / (2 * K) ≠ y / (2 * K)) :
    #((active s).filter fun t => {x, y} ⊆ t) ≤ (4 * K) ^ 2 := by
  let W := block K C x ∪ block K C y
  have hW : #W ≤ 4 * K := (card_union_le _ _).trans (by
    have := card_block_le hK C x
    have := card_block_le hK C y
    omega)
  have hsub : ((active s).filter fun t => {x, y} ⊆ t) ⊆
      (W ×ˢ W).image fun p => {x, y, p.1, p.2} := by
    intro t ht
    obtain ⟨ht, hxt⟩ := mem_filter.1 ht
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, h, rfl⟩ := active_spec ht
    rw [hs] at ha hb hc hd
    have hf := blocks_of_four hC ha hb hc hd hab hbc h
    have hx := hxt (mem_insert_self x _)
    have hy := hxt (mem_insert_of_mem (mem_singleton_self y))
    have key : ∀ v ∈ ({a, b, c, d} : Finset ℕ), v ∈ W := by
      intro v hv
      have hvC : v ∈ C := by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      suffices v / (2 * K) = x / (2 * K) ∨ v / (2 * K) = y / (2 * K) from
        this.elim (fun e => mem_union_left _ (mem_filter.2 ⟨hvC, e⟩))
          fun e => mem_union_right _ (mem_filter.2 ⟨hvC, e⟩)
      simp only [mem_insert, mem_singleton] at hv hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl <;> omega
    have h4 : #({a, b, c, d} \ {x, y} : Finset ℕ) = 2 := by
      rw [card_sdiff_of_subset hxt, card_pair (fun e => hxy (by rw [e])),
        ((quads_uniform s.live).subfamily (active_sub s) _ ht).2]
    obtain ⟨p, q, -, hpq⟩ := card_eq_two.1 h4
    have hp : p ∈ ({a, b, c, d} \ {x, y} : Finset ℕ) := hpq ▸ by simp
    have hq : q ∈ ({a, b, c, d} \ {x, y} : Finset ℕ) := hpq ▸ by simp
    refine mem_image.2 ⟨(p, q), mem_product.2 ⟨key p (mem_sdiff.1 hp).1,
      key q (mem_sdiff.1 hq).1⟩, ?_⟩
    rw [← union_sdiff_of_subset hxt, hpq]
    ext v
    simp only [mem_insert, mem_singleton, mem_union]
    tauto
  calc _ ≤ #(W ×ˢ W) := (card_le_card hsub).trans card_image_le
    _ = #W ^ 2 := by rw [card_product, sq]
    _ ≤ _ := Nat.pow_le_pow_left hW 2

/-- As long as only edges inside blocks have been added, the next query, if any, is a pair of
sites in one block. -/
private lemma query_inBlocks {K L : ℕ} (hK : 0 < K) (hL : 2 * K < L) {C : Finset ℕ}
    (hC : BlockRelations K C) {s : State} (hs : InBlocks K C s) {q : Query}
    (hq : queryT s (Thresholds.final L) = some q) :
    ∃ x ∈ C, ∃ y ∈ C, (blockGraph K).Adj x y ∧ q.face = {x, y} := by
  have hL0 : 0 < L := by omega
  unfold queryT at hq
  simp only [Thresholds.final, List.findSome?_cons, id_eq, List.findSome?_nil, hs.triples] at hq
  have hnone : ∀ k d a, 0 < d → chooseQuery s ∅ k d a = none := fun k d a hd => by
    by_contra h
    obtain ⟨q, h⟩ := Option.ne_none_iff_exists'.1 h
    have := (choose_some h).2.2.1
    simp only [filter_empty, card_empty] at this
    omega
  rw [hnone _ _ _ (by positivity), hnone _ _ _ (by positivity)] at hq
  -- rule 1 cannot fire
  have h1 : chooseQuery s s.edges 1 L .removeVertices = none := by
    by_contra h
    obtain ⟨q, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨-, hc, hd, -⟩ := choose_some h
    obtain ⟨x, hx⟩ := card_eq_one.1 hc
    have hsub : (s.edges.filter fun t => q.face ⊆ t) ⊆ (block K C x).image fun y => {x, y} := by
      intro t ht
      obtain ⟨ht, hxt⟩ := mem_filter.1 ht
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := hs.edges t ht
      rw [hx, singleton_subset_iff, mem_insert, mem_singleton] at hxt
      rcases hxt with rfl | rfl
      · exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, huv.2.symm⟩, rfl⟩
      · exact mem_image.2 ⟨u, mem_filter.2 ⟨hu, huv.2⟩, pair_comm _ _⟩
    have := (card_le_card hsub).trans (card_image_le.trans (card_block_le hK C x))
    omega
  rw [h1] at hq
  dsimp only at hq
  cases h4 : chooseQuery s (active s) 2 (16 * L ^ 2) .insertEdges with
  | some q' =>
    rw [h4] at hq
    cases hq
    obtain ⟨hl, hc, hd, -⟩ := choose_some h4
    obtain ⟨x, y, hxy, hf⟩ := card_eq_two.1 hc
    rw [hf, hs.live] at hl
    refine ⟨x, hl (by simp), y, hl (by simp), ⟨hxy, ?_⟩, hf⟩
    by_contra hne
    rw [hf] at hd
    have := card_active_cross hK hC hs.live hne
    nlinarith
  | none =>
    rw [h4] at hq
    -- rule 5 cannot fire either
    exfalso
    cases h5 : chooseQuery s (active s) 1 (1024 * L ^ 3) .insertTriples with
    | none => rw [h5] at hq; cases hq
    | some q' =>
      obtain ⟨-, hc, hd, -⟩ := choose_some h5
      obtain ⟨x, hx⟩ := card_eq_one.1 hc
      have hsub : ((active s).filter fun t => q'.face ⊆ t) ⊆
          ((block K C x).erase x).biUnion fun y => (active s).filter fun t => {x, y} ⊆ t := by
        intro t ht
        obtain ⟨ht, hxt⟩ := mem_filter.1 ht
        rw [hx, singleton_subset_iff] at hxt
        obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, h, rfl⟩ := active_spec ht
        have hf := blocks_of_four hC (hs.live ▸ ha) (hs.live ▸ hb) (hs.live ▸ hc)
          (hs.live ▸ hd) hab hbc h
        obtain ⟨y, hy, hyx, hyf⟩ : ∃ y ∈ ({a, b, c, d} : Finset ℕ), y ≠ x ∧
            y / (2 * K) = x / (2 * K) := by
          simp only [mem_insert, mem_singleton] at hxt
          rcases hf with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hxt with rfl | rfl | rfl | rfl
          · exact ⟨b, by simp, by omega, e.symm⟩
          · exact ⟨a, by simp, by omega, e⟩
          · exact ⟨d, by simp, by omega, e'⟩
          · exact ⟨c, by simp, by omega, e'.symm⟩
          · exact ⟨c, by simp, by omega, e.symm⟩
          · exact ⟨d, by simp, by omega, e'⟩
          · exact ⟨a, by simp, by omega, e⟩
          · exact ⟨b, by simp, by omega, e'.symm⟩
        have hyC : y ∈ C := by
          rw [← hs.live]
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        exact mem_biUnion.2 ⟨y, mem_erase.2 ⟨hyx, mem_filter.2 ⟨hyC, hyf⟩⟩,
          mem_filter.2 ⟨ht, insert_subset hxt (singleton_subset_iff.2 hy)⟩⟩
      have hxC : x ∈ s.live := by
        have := (choose_some h5).1
        rw [hx] at this
        exact singleton_subset_iff.1 this
      have h6 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ (16 * L ^ 2) fun y hy => by
        obtain ⟨hyx, hy⟩ := mem_erase.1 hy
        exact (ErdosSwarm.Erdos530Gap94.incident_lt_of_chooseQuery_eq_none h4
          (insert_subset hxC (singleton_subset_iff.2 (hs.live ▸ (mem_filter.1 hy).1)))
          (card_pair hyx.symm)).le)
      have h7 := (card_erase_le (a := x)).trans (card_block_le hK C x)
      have h8 := Nat.mul_le_mul_right (16 * L ^ 2) (h7.trans hL.le)
      have h9 : 0 < L ^ 3 := by positivity
      have : L * (16 * L ^ 2) = 16 * L ^ 3 := by ring
      omega

private lemma run_inBlocks {K L : ℕ} (hK : 0 < K) (hL : 2 * K < L) {C : Finset ℕ}
    (hC : BlockRelations K C) (i : ℕ) :
    InBlocks K C (runT C (Thresholds.final L) (fun _ f => decide (f ⊆ ∅)) i).1 := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl, by simp [runT]⟩
  | succ i ih =>
    rcases hr : runT C (Thresholds.final L) (fun _ f => decide (f ⊆ ∅)) i with ⟨s, Y⟩
    rw [hr] at ih
    cases hq : queryT s (Thresholds.final L) with
    | none => simpa only [runT, hr, hq] using ih
    | some q =>
      obtain ⟨x, hx, y, hy, hxy, hf⟩ := query_inBlocks hK hL hC ih hq
      have hno : decide (q.face ⊆ ∅) = false := by rw [hf]; simp
      have hc : #q.face ≠ 1 := by rw [hf, card_pair hxy.1]; norm_num
      simp only [runT, hr, hq, hno]
      refine ⟨by simpa [advance] using ih.fixed, by simpa [advance, hc] using ih.live, ?_, ?_⟩
      · have ht : s.triples = ∅ := ih.triples
        simp [advance, hc, ht]
      · intro e he
        simp only [advance, Bool.false_eq_true, ↓reduceIte, hc, mem_filter, mem_union,
          mem_singleton] at he
        rcases he.1 with he | he
        · exact ih.edges e he
        · exact ⟨x, hx, y, hy, hxy, he.trans hf⟩

/-- **The all-No run on a block host.** If every nontrivial additive relation in `C` has an edge
of the block graph, then `C` has a final leaf that keeps every site, all of whose edges lie inside
blocks, and at most `140 K L²` deletions make its clique rows tight in every box. -/
theorem exists_leaf_of_blockRelations {K L : ℕ} (hK : 0 < K) (hL : 2 * K < L) {C : Finset ℕ}
    (hC : BlockRelations K C) :
    ∃ P ∈ leavesT C (Thresholds.final L), P.fixed = ∅ ∧ P.live = C ∧
      (∀ x y, P.graph.Adj x y → (blockGraph K).Adj x y) ∧
      ∃ X ⊆ C, #X ≤ 140 * K * L ^ 2 ∧
        ∀ δ : ℚ, CliqueTight δ (P.graph.induce ((C \ X : Finset ℕ) : Set ℕ)) := by
  have hs := run_inBlocks hK hL hC (steps C)
  let P := (followT C (Thresholds.final L) ∅).1.leaf
  have hP : P ∈ leavesT C (Thresholds.final L) :=
    mem_image.2 ⟨∅, mem_filter.2 ⟨empty_mem_powerset C, by simp [IsSidon]⟩, rfl⟩
  have hlive : P.live = C := hs.live
  have hadj : ∀ x y, P.graph.Adj x y → (blockGraph K).Adj x y := by
    rintro x y ⟨hne, he⟩
    obtain ⟨u, -, v, -, huv, e⟩ := hs.edges _ he
    have hx : x ∈ ({u, v} : Finset ℕ) := e ▸ by simp
    have hy : y ∈ ({u, v} : Finset ℕ) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact huv
    · exact huv.symm
    · exact absurd rfl hne
  obtain ⟨R, hR⟩ := exists_isStopped_of_mem_leavesT (by omega : 0 < L) hP
  -- the lower ends of the pairs that are missing inside blocks
  let X := C.filter fun x => ∃ y ∈ C, x < y ∧ (blockGraph K).Adj x y ∧ ¬ P.graph.Adj x y
  let D (d : ℕ) := C.filter fun x => x + d ∈ C ∧ ¬ P.graph.Adj x (x + d)
  have hD : ∀ d ∈ Ico 1 (2 * K), #(D d) ≤ 70 * L ^ 2 := by
    intro d hd
    have h1 := ncard_nonedge_diff_le hR (d : ℤ)
    have hfin : {p ∈ nonedgePairs (leafGraph P) (leafLive P) | p.2 - p.1 = (d : ℤ)}.Finite :=
      ((leafLive P ×ˢ leafLive P).finite_toSet).subset fun p hp =>
        mem_coe.2 (mem_product.2 hp.1.1)
    have h2 := Set.ncard_le_ncard_of_injOn (s := (D d : Set ℕ))
      (fun x : ℕ => ((x : ℤ), ((x + d : ℕ) : ℤ))) (fun x hx => by
        obtain ⟨hx, hy, hn⟩ := mem_filter.1 (mem_coe.1 hx)
        refine ⟨⟨⟨?_, ?_⟩, ?_, fun h => hn ?_⟩, by push_cast; ring⟩
        · exact mem_map_of_mem _ (hlive.symm ▸ hx)
        · exact mem_map_of_mem Nat.castEmbedding (hlive.symm ▸ hy)
        · have := (mem_Ico.1 hd).1
          push_cast
          omega
        · exact (SimpleGraph.map_adj_apply (f := (Nat.castEmbedding : ℕ ↪ ℤ))).1 h)
      (fun x _ y _ h => by simpa using congrArg Prod.fst h) hfin
    rw [Set.ncard_coe_finset] at h2
    nlinarith
  have hX : #X ≤ 140 * K * L ^ 2 := by
    have hsub : X ⊆ (Ico 1 (2 * K)).biUnion D := by
      intro x hx
      obtain ⟨hx, y, hy, hxy, hb, hn⟩ := mem_filter.1 hx
      have h1 := Nat.div_add_mod x (2 * K)
      have h2 := Nat.div_add_mod y (2 * K)
      have h3 := Nat.mod_lt y (show 0 < 2 * K by omega)
      rw [← hb.2] at h2
      have e : x + (y - x) = y := by omega
      exact mem_biUnion.2 ⟨y - x, mem_Ico.2 (by omega), mem_filter.2 ⟨hx, by rwa [e], by rwa [e]⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hD).trans ?_)
    rw [Nat.card_Ico]
    calc _ ≤ 2 * K * (70 * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ⟨P, hP, hs.fixed, hlive, hadj, X, filter_subset _ _, hX, fun δ x h0 _ h1 => ?_⟩
  refine mem_stab_of_blocks (f := fun v => (v.1 : ℕ) / (2 * K)) (fun u v => ⟨fun h => ?_, ?_⟩) h0 h1
  · exact ⟨h.ne, (hadj _ _ h).2⟩
  · rintro ⟨hne, hf⟩
    have hne' : (u : ℕ) ≠ v := fun e => hne (Subtype.ext e)
    obtain ⟨hu, hu'⟩ := mem_sdiff.1 (mem_coe.1 u.2)
    obtain ⟨hv, hv'⟩ := mem_sdiff.1 (mem_coe.1 v.2)
    by_contra hn
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hu' (mem_filter.2 ⟨hu, v, hv, h, ⟨hne', hf⟩, hn⟩)
    · exact hv' (mem_filter.2 ⟨hv, u, hu, h, ⟨hne'.symm, hf.symm⟩, fun e => hn e.symm⟩)

/-- **Final leaves reach the constant `√(K/2)` and need almost no deletion.** For every `K ≥ 1` and
`ε > 0` there are infinitely many `M` and hosts `C ⊆ [1, M]` with at most `2 K √M` sites such that
the final refinement of `C` has a leaf that keeps every site, contains `K` disjoint independent
Sidon sets with at least `√(K/2) √M - K` sites in total, and is clique-tight in every box after
deleting at most `ε √M` sites. -/
theorem frequently_leaf_blocks {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ M : ℕ in atTop,
    ∃ C ⊆ host M, (C.card : ℝ) ≤ 2 * K * m M ∧
      ∃ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), P.live = C ∧
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          Real.sqrt (K / 2) * m M - K ≤ ∑ i, ((S i).card : ℝ)) ∧
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ δ : ℚ, CliqueTight δ (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((TerminalBudgetA.tendsto_mu.eventually_ge_atTop 1).and
    ((TerminalBudgetA.tendsto_mu.eventually_gt_atTop ((2 * K : ℕ) : ℝ)).and
      (TerminalBudgetA.tendsto_mu.eventually_ge_atTop (560 * K / ε))))
  refine frequently_atTop.2 fun a => ?_
  obtain ⟨n, han, hn⟩ := frequently_atTop.1 Erdos30.frequently_sqrt_le_h (max a a₀)
  obtain ⟨S, hS, hd, hadd, -⟩ := exists_blocks K n
  have hnM : n ≤ 2 * K * (n + 1) := by nlinarith
  obtain ⟨hx1, hxK, hxε⟩ := ha₀ _ ((le_max_right a a₀).trans (han.trans hnM))
  have hx8 := TerminalBudgetA.mu_pow_eight (2 * K * (n + 1))
  refine ⟨2 * K * (n + 1), (le_max_left a a₀).trans (han.trans hnM), univ.biUnion S,
    biUnion_subset.2 fun i _ => (hS i).1, ?_, ?_⟩
  · have h1 : #(univ.biUnion S) ≤ K * _root_.Erdos30.h n := by
      simpa using card_biUnion_le_card_mul univ S _ fun i _ => (hS i).2.2.2.le
    have h2 := Erdos30.h_le_two_sqrt n
    have h3 : Real.sqrt n ≤ m (2 * K * (n + 1)) := Real.sqrt_le_sqrt (by exact_mod_cast hnM)
    calc ((#(univ.biUnion S) : ℕ) : ℝ) ≤ K * _root_.Erdos30.h n := by exact_mod_cast h1
      _ ≤ K * (2 * m (2 * K * (n + 1))) := by gcongr; linarith
      _ = _ := by ring
  · set x := m (2 * K * (n + 1)) ^ (1 / 8 : ℝ) with hx
    obtain ⟨P, hP, -, hlive, hadj, X, hX, hXc, ht⟩ :=
      exists_leaf_of_blockRelations hK (Nat.lt_ceil.2 hxK) hadd
    refine ⟨P, hP, hlive, ⟨S, fun i => ⟨?_, (hS i).2.1, ?_⟩, hd, ?_⟩, X, by rwa [hlive], ?_, ?_⟩
    · rw [hlive]
      exact subset_biUnion_of_mem S (mem_univ i)
    · exact fun u hu v hv huv h => (hS i).2.2.1 hu hv huv (hadj u v h)
    · rw [sum_congr rfl fun i _ => by rw [(hS i).2.2.2], sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Real.sqrt_mul (by positivity)]
      have e : (K : ℝ) / 2 * ((2 * K * (n + 1) : ℕ) : ℝ) = K ^ 2 * (n + 1) := by
        push_cast
        ring
      have h1 : Real.sqrt (n + 1) ≤ Real.sqrt n + 1 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hK0.le]
      nlinarith
    · have hL : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
        have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
        linarith
      rw [div_le_iff₀ hε] at hxε
      have h1 : x ^ 3 ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
      calc (#X : ℝ) ≤ 140 * K * (⌈x⌉₊ : ℝ) ^ 2 := by exact_mod_cast hXc
        _ ≤ 140 * K * (2 * x) ^ 2 := by gcongr
        _ = 560 * K * x ^ 2 := by ring
        _ ≤ x * ε * x ^ 2 := by gcongr
        _ = ε * x ^ 3 := by ring
        _ ≤ ε * x ^ 8 := by gcongr
        _ = _ := by rw [hx8]
    · rw [hlive]
      exact ht

end ErdosSwarm.Erdos530Marginal
