import ErdosSwarm.Erdos20BarrierCount
import ErdosSwarm.Erdos20Separator

/-!
# Sharpness of the degree and matching bound for families of pairs

Write `t = ⌈d/2⌉`. A complete graph on `2t+1` points has matching number at most
`t`. For even `d` it has degree `d`. For odd `d`, delete an edge cover of size
`t+1` to bring all degrees down to at most `d`. In both cases the block has
`d*t + ⌊d/2⌋` edges. Take `m/t` such blocks and use the remaining matching
budget for `m%t` disjoint stars of size `d`. This attains the Chvátal–Hanson
upper bound from `exists_pair_separator` and `card_le_of_rank_two_barrier`.
-/

namespace ErdosSwarm.Erdos20

open Finset Function

private abbrev BlockVertex (t : ℕ) := Option (Bool × Fin t)

private theorem card_block (t : ℕ) : Fintype.card (BlockVertex t) = 2 * t + 1 := by
  simp [BlockVertex]

/-- Match the two copies of each index, then cover the spare point with one more edge. -/
private theorem exists_edge_cover {t : ℕ} (ht : 0 < t) :
    ∃ R ⊆ (univ : Finset (BlockVertex t)).powersetCard 2,
      R.card = t + 1 ∧ ∀ x, ∃ e ∈ R, x ∈ e := by
  let edge (i : Fin t) : Finset (BlockVertex t) := {some (false, i), some (true, i)}
  let spare : Finset (BlockVertex t) := {none, some (false, ⟨0, ht⟩)}
  have inj : Injective edge := by
    intro i j hij
    have hx : some (false, i) ∈ edge j := hij ▸ (mem_insert_self ..)
    simpa [edge] using hx
  have fresh : spare ∉ univ.image edge := by
    rintro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have : none ∈ edge i := hi ▸ (mem_insert_self ..)
    simp [edge] at this
  refine ⟨insert spare (univ.image edge), ?_, ?_, ?_⟩
  · intro e he
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_insert.mp he with rfl | he
    · simp [spare]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he
      simp [edge]
  · rw [card_insert_of_notMem fresh, card_image_of_injective _ inj]
    simp
  · rintro (_ | ⟨b, i⟩)
    · exact ⟨spare, mem_insert_self .., mem_insert_self ..⟩
    · refine ⟨edge i, mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)), ?_⟩
      cases b <;> simp [edge]

private theorem full_degree {t : ℕ} (x : BlockVertex t) :
    (((univ : Finset (BlockVertex t)).powersetCard 2).filter (x ∈ ·)).card = 2 * t := by
  simpa [card_block] using
    (card_filter_powersetCard_subset {x} (univ : Finset (BlockVertex t)) 2 (subset_univ _) (by simp))

/-- A block of matching capacity `t` and maximum degree at most `d`. -/
private theorem exists_dense_block {d t : ℕ} (hd : 0 < d) (ht : t = (d + 1) / 2) :
    ∃ B ⊆ (univ : Finset (BlockVertex t)).powersetCard 2,
      B.card = d * t + d / 2 ∧ ∀ x, (B.filter (x ∈ ·)).card ≤ d := by
  let allPairs := (univ : Finset (BlockVertex t)).powersetCard 2
  have count : allPairs.card = (2 * t + 1) * t := by
    dsimp [allPairs]
    rw [card_powersetCard, card_univ, card_block, Nat.choose_two_right, Nat.add_sub_cancel]
    rw [show (2 * t + 1) * (2 * t) = (2 * t + 1) * t * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  by_cases even : d = 2 * t
  · refine ⟨allPairs, Subset.rfl, ?_, fun x => (full_degree x).le.trans_eq even.symm⟩
    rw [count, even, Nat.mul_div_cancel_left _ (by decide)]
    ring
  · have odd : d + 1 = 2 * t := by omega
    obtain ⟨R, hR, hsize, hcover⟩ := exists_edge_cover (show 0 < t by omega)
    refine ⟨allPairs \ R, sdiff_subset, ?_, ?_⟩
    · have h := card_sdiff_add_card_eq_card (show R ⊆ allPairs from hR)
      rw [hsize, count, ← odd, Nat.add_mul, Nat.add_mul, Nat.one_mul] at h
      omega
    · intro x
      obtain ⟨e, he, hx⟩ := hcover x
      have hlt : ((allPairs \ R).filter (x ∈ ·)) ⊂ allPairs.filter (x ∈ ·) := by
        apply (ssubset_iff_of_subset (filter_subset_filter _ sdiff_subset)).2
        exact ⟨e, mem_filter.mpr ⟨hR he, hx⟩, fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 he⟩
      have h := card_lt_card hlt
      rw [show (allPairs.filter (x ∈ ·)).card = 2 * t from full_degree x] at h
      omega

/-- Put the families on disjoint copies of their ground type. Degrees stay local,
and a matching restricts to a matching in each copy. -/
private theorem disjoint_copies {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (E : ι → Finset (Finset V)) (capacity : ι → ℕ) (d : ℕ)
    (hpairs : ∀ i e, e ∈ E i → e.card = 2)
    (hdegree : ∀ i x, ((E i).filter (x ∈ ·)).card ≤ d)
    (hmatch : ∀ i (M : Finset (Finset V)), M ⊆ E i →
      (M : Set (Finset V)).PairwiseDisjoint id → M.card ≤ capacity i) :
    ∃ T : Finset (Finset (ι × V)), T.card = ∑ i, (E i).card ∧
      (∀ e ∈ T, e.card = 2) ∧ (∀ x, (T.filter (x ∈ ·)).card ≤ d) ∧
      ∀ M ⊆ T, (M : Set (Finset (ι × V))).PairwiseDisjoint id → M.card ≤ ∑ i, capacity i := by
  let tag (i : ι) := (mapEmbedding (Embedding.sectR i V)).toEmbedding
  let copy (i : ι) := (E i).map (tag i)
  have mem_tag {i j : ι} {x : V} {e : Finset V} :
      (i, x) ∈ tag j e ↔ j = i ∧ x ∈ e := by
    change (i, x) ∈ e.map (Embedding.sectR j V) ↔ _
    simp [mem_map, and_comm]
  have disj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint copy := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    obtain ⟨f, _, hfe⟩ := mem_map.mp hb
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.card by rw [hpairs i e he]; decide)
    have hx' : (i, x) ∈ tag j f := hfe ▸ mem_tag.mpr ⟨rfl, hx⟩
    exact hij (mem_tag.mp hx').1.symm
  refine ⟨univ.biUnion copy, ?_, ?_, ?_, ?_⟩
  · rw [card_biUnion disj]
    simp only [copy, card_map]
  · intro a ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    obtain ⟨e, he, rfl⟩ := mem_map.mp hi
    exact (card_map ..).trans (hpairs i e he)
  · rintro ⟨i, x⟩
    have sub : ((univ.biUnion copy).filter ((i, x) ∈ ·)) ⊆
        ((E i).filter (x ∈ ·)).map (tag i) := by
      intro a ha
      obtain ⟨hmem, hx⟩ := mem_filter.mp ha
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
      obtain ⟨e, he, rfl⟩ := mem_map.mp hj
      obtain ⟨rfl, hxe⟩ := mem_tag.mp hx
      exact mem_map_of_mem _ (mem_filter.mpr ⟨he, hxe⟩)
    exact (card_le_card sub).trans ((card_map ..).le.trans (hdegree i x))
  · intro M hM hdM
    let part (i : ι) := (E i).filter (fun e => tag i e ∈ M)
    have bound (i : ι) : (part i).card ≤ capacity i := by
      apply hmatch i _ (filter_subset _ _)
      intro e he f hf hne
      exact (disjoint_map (Embedding.sectR i V)).mp
        (hdM (mem_filter.mp he).2 (mem_filter.mp hf).2 ((tag i).injective.ne hne))
    have sub : M ⊆ univ.biUnion (fun i => (part i).map (tag i)) := by
      intro a ha
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hM ha)
      obtain ⟨e, he, rfl⟩ := mem_map.mp hi
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_map_of_mem _ (mem_filter.mpr ⟨he, ha⟩)⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun i _ => (card_map ..).le.trans (bound i)))

/-- The Chvátal–Hanson bound is attained for every positive degree bound `d`
and every matching bound `m`, on a finite ground type. -/
theorem exists_extremal_pair_family (d m : ℕ) (hd : 0 < d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : Finset (Finset V)),
      T.card = d * m + (d / 2) * (m / ((d + 1) / 2)) ∧
      (∀ e ∈ T, e.card = 2) ∧ (∀ x, (T.filter (x ∈ ·)).card ≤ d) ∧
      ∀ M ⊆ T, (M : Set (Finset V)).PairwiseDisjoint id → M.card ≤ m := by
  let t := (d + 1) / 2
  let q := m / t
  let r := m % t
  obtain ⟨B, hB, sizeB, degreeB⟩ := exists_dense_block (t := t) hd rfl
  have matchB (M : Finset (Finset (BlockVertex t))) (sub : M ⊆ B)
      (disj : (M : Set (Finset (BlockVertex t))).PairwiseDisjoint id) : M.card ≤ t := by
    have h := card_le_univ (M.biUnion id)
    simp only [card_biUnion disj, id_eq, card_block] at h
    rw [sum_const_nat (fun e he => (mem_powersetCard.mp (hB (sub he))).2)] at h
    omega
  let star := ((univ : Finset (BlockVertex t)).powersetCard 2).filter (none ∈ ·)
  have enough : d ≤ star.card := by
    rw [show star.card = 2 * t from full_degree none]
    dsimp [t]
    omega
  obtain ⟨S, hS, sizeS⟩ := exists_subset_card_eq enough
  have matchS (M : Finset (Finset (BlockVertex t))) (sub : M ⊆ S)
      (disj : (M : Set (Finset (BlockVertex t))).PairwiseDisjoint id) : M.card ≤ 1 := by
    refine card_le_one.mpr fun e he f hf => ?_
    by_contra hne
    exact disjoint_left.mp (disj he hf hne) (mem_filter.mp (hS (sub he))).2
      (mem_filter.mp (hS (sub hf))).2
  let E := Sum.elim (fun _ : Fin q => B) (fun _ : Fin r => S)
  let capacity := Sum.elim (fun _ : Fin q => t) (fun _ : Fin r => 1)
  obtain ⟨T, sizeT, pairsT, degreeT, matchT⟩ := disjoint_copies E capacity d
    (by
      rintro (i | i) e he
      · exact (mem_powersetCard.mp (hB he)).2
      · exact (mem_powersetCard.mp (mem_filter.mp (hS he)).1).2)
    (by
      rintro (i | i) x
      · exact degreeB x
      · exact (card_filter_le S _).trans_eq sizeS)
    (by rintro (i | i); exacts [matchB, matchS])
  have divide : t * q + r = m := Nat.div_add_mod m t
  have budget : ∑ i, capacity i = m := by
    simpa [capacity, Fintype.sum_sum_type, Nat.mul_comm] using divide
  refine ⟨(Fin q ⊕ Fin r) × BlockVertex t, inferInstance, inferInstance, T, ?_,
    pairsT, degreeT, fun M hM disj => (matchT M hM disj).trans_eq budget⟩
  calc
    T.card = q * (d * t + d / 2) + r * d := by
      simpa [E, Fintype.sum_sum_type, sizeB, sizeS] using sizeT
    _ = d * (t * q + r) + (d / 2) * q := by ring
    _ = _ := by rw [divide]

end ErdosSwarm.Erdos20
