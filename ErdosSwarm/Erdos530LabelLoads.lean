import ErdosSwarm.Erdos530LabelClass

/-!
# Erdős #530 in Lean P9es: many additive four-sets force a heavy edge label

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md` §4. `G` is a graph on `ℤ`,
`U` a finite set of integers, and `IsStopped G U R Δ t₃ t₄` is the stopped state of
`Erdos530LabelClass`. Put `B = 1 + t₄ + 2Δ + 2t₃`. Pairs are written `(x, y)` with `x < y`.

**Lean-checked here:**
* `ncard_nonedge_sum_le`, `ncard_nonedge_diff_le`: at most `B` nonedges inside `U` have a given
  sum, and at most `2B` a given difference.
* `two_mul_four_sets_le`: if at most `Q` additive four-sets of `U` have no edge, then twice the
  number of all of them is at most `2Q + S₊ + S₋ + 6Be`. Here `e` counts the edges inside `U`, and
  `S₊`, `S₋` count the ordered pairs of edges with the same sum, or the same difference.
* `two_mul_four_sets_le_of_light`: if also at most `θ` edges share any one sum or difference, the
  bound is `2Q + (θ + 3B)|U|Δ`.

**Proof.** Pairs with one sum are disjoint. Pairs `x, x + c` split into two families of disjoint
pairs by the parity of `⌊x / c⌋`. A four-set with an edge consists of that edge and a second pair
with the same sum or the same difference. The second pair is an edge or one of the nonedges above.

**Not Lean-checked here:** the refiner, and that its final leaves satisfy `IsStopped`. No bound for
Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset

/-- The pairs `x < y` in `U` that are edges of `G`. -/
def edgePairs (G : SimpleGraph ℤ) (U : Finset ℤ) : Set (ℤ × ℤ) :=
  {p | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- The pairs `x < y` in `U` that are not edges of `G`. -/
def nonedgePairs (G : SimpleGraph ℤ) (U : Finset ℤ) : Set (ℤ × ℤ) :=
  {p | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2}

variable {G : SimpleGraph ℤ} {U : Finset ℤ} {R : Finset (Finset ℤ)} {Δ t₃ t₄ Q θ : ℕ}

private lemma finite_edgePairs : (edgePairs G U).Finite :=
  (U ×ˢ U).finite_toSet.subset fun _ hp => mem_product.2 hp.1

private lemma finite_nonedgePairs : (nonedgePairs G U).Finite :=
  (U ×ˢ U).finite_toSet.subset fun _ hp => mem_product.2 hp.1

/-- Pairwise disjoint nonedges with one label, as a set of pairs. -/
private lemma ncard_disjoint_nonedges_le (h : IsStopped G U R Δ t₃ t₄) {S : Set (ℤ × ℤ)}
    (hS : S ⊆ nonedgePairs G U)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hl : (∃ c, ∀ p ∈ S, p.1 + p.2 = c) ∨ ∃ c, ∀ p ∈ S, p.2 - p.1 = c) :
    S.ncard ≤ 1 + t₄ + 2 * Δ + 2 * t₃ := by
  have hf : S.Finite := finite_nonedgePairs.subset hS
  rw [Set.ncard_eq_toFinset_card S hf]
  let f := hf.toFinset.equivFin.symm
  have hm : ∀ i, (f i : ℤ × ℤ) ∈ S := fun i => hf.mem_toFinset.1 (f i).2
  refine card_label_class_le h (fun i => (f i : ℤ × ℤ).1) (fun i => (f i : ℤ × ℤ).2)
    (fun i => (hS (hm i)).1) (fun i => (hS (hm i)).2.1.ne) (fun i => (hS (hm i)).2.2) ?_ ?_
  · intro i j hij
    have := hd _ (hm i) _ (hm j) fun e => hij (f.injective (Subtype.ext e))
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    tauto
  · exact hl.imp (fun ⟨c, hc⟩ => ⟨c, fun i => hc _ (hm i)⟩) fun ⟨c, hc⟩ => ⟨c, fun i => hc _ (hm i)⟩

/-- At most `B` nonedges have sum `c`. -/
theorem ncard_nonedge_sum_le (h : IsStopped G U R Δ t₃ t₄) (c : ℤ) :
    {p ∈ nonedgePairs G U | p.1 + p.2 = c}.ncard ≤ 1 + t₄ + 2 * Δ + 2 * t₃ := by
  refine ncard_disjoint_nonedges_le h (fun p hp => hp.1) (fun p hp q hq hne => ?_)
    (.inl ⟨c, fun p hp => hp.2⟩)
  have h1 := hp.2
  have h2 := hq.2
  have h3 := hp.1.2.1
  have h4 := hq.1.2.1
  have h5 : p.1 ≠ q.1 := fun e => hne (Prod.ext e (by omega))
  omega

/-- At most `2B` nonedges have difference `c`. -/
theorem ncard_nonedge_diff_le (h : IsStopped G U R Δ t₃ t₄) (c : ℤ) :
    {p ∈ nonedgePairs G U | p.2 - p.1 = c}.ncard ≤ 2 * (1 + t₄ + 2 * Δ + 2 * t₃) := by
  let S (r : ℤ) : Set (ℤ × ℤ) := {p ∈ nonedgePairs G U | p.2 - p.1 = c ∧ p.1 / c % 2 = r}
  have hS : ∀ r, (S r).ncard ≤ 1 + t₄ + 2 * Δ + 2 * t₃ := by
    intro r
    refine ncard_disjoint_nonedges_le h (fun p hp => hp.1) (fun p hp q hq hne => ?_)
      (.inr ⟨c, fun p hp => hp.2.1⟩)
    obtain ⟨hp, h1, h2⟩ := hp
    obtain ⟨hq, h3, h4⟩ := hq
    have hc : c ≠ 0 := by have := hp.2.1; omega
    have key : ∀ x y : ℤ, x / c % 2 = r → y / c % 2 = r → x ≠ y + c := by
      rintro x y hx hy rfl
      rw [Int.add_ediv_of_dvd_right (dvd_refl c), Int.ediv_self hc] at hx
      omega
    have h5 : p.1 ≠ q.1 := fun e => hne (Prod.ext e (by omega))
    have h6 := key _ _ h2 h4
    have h7 := key _ _ h4 h2
    omega
  have hcov : {p ∈ nonedgePairs G U | p.2 - p.1 = c} ⊆ S 0 ∪ S 1 := by
    rintro p ⟨hp, h1⟩
    rcases Int.emod_two_eq_zero_or_one (p.1 / c) with e | e
    · exact .inl ⟨hp, h1, e⟩
    · exact .inr ⟨hp, h1, e⟩
  have hfin : (S 0 ∪ S 1).Finite :=
    finite_nonedgePairs.subset (Set.union_subset (fun p hp => hp.1) fun p hp => hp.1)
  have h1 := Set.ncard_le_ncard hcov hfin
  have h2 := Set.ncard_union_le (S 0) (S 1)
  have h3 := hS 0
  have h4 := hS 1
  omega

/-- Pairs `(p, q)` with `p ∈ S`, `q ∈ T` and `f p = f q`, when each value has at most `n`
preimages in `T`. -/
private lemma ncard_fiber_product_le {S T : Set (ℤ × ℤ)} (hS : S.Finite) (hT : T.Finite)
    (f : ℤ × ℤ → ℤ) {n : ℕ} (hn : ∀ c, {q ∈ T | f q = c}.ncard ≤ n) :
    {k ∈ S ×ˢ T | f k.1 = f k.2}.ncard ≤ n * S.ncard := by
  classical
  have hK : {k ∈ S ×ˢ T | f k.1 = f k.2}.Finite := (hS.prod hT).subset fun k hk => hk.1
  rw [Set.ncard_eq_toFinset_card _ hK, Set.ncard_eq_toFinset_card _ hS]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
    (fun k hk => hS.mem_toFinset.2 (hK.mem_toFinset.1 hk).1.1) n fun p _ => ?_
  refine le_trans ?_ (hn (f p))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn Prod.snd (fun k hk => ?_) (fun k hk l hl e => ?_)
    (hT.subset fun q hq => hq.1)
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hk)
    have h3 := hK.mem_toFinset.1 h1
    exact ⟨h3.1.2, h2 ▸ h3.2.symm⟩
  · exact Prod.ext ((mem_filter.1 hk).2.trans (mem_filter.1 hl).2.symm) e

/-- The four points of two pairs. -/
private def four (k : (ℤ × ℤ) × ℤ × ℤ) : Finset ℤ := {k.1.1, k.1.2, k.2.1, k.2.2}

private lemma four_swap (k : (ℤ × ℤ) × ℤ × ℤ) : four k.swap = four k := by
  ext x
  simp only [four, Prod.fst_swap, Prod.snd_swap, mem_insert, mem_singleton]
  tauto

/-- An additive four-set with an edge is an edge and a second pair with the same label. -/
private lemma exists_partner {A : Finset ℤ} (hA : IsAdditiveFour A) (hU : A ⊆ U)
    (hE : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b) :
    ∃ p ∈ edgePairs G U, ∃ q ∈ edgePairs G U ∪ nonedgePairs G U,
      p ≠ q ∧ four (p, q) = A ∧ (p.1 + p.2 = q.1 + q.2 ∨ p.2 - p.1 = q.2 - q.1) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hE
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.ne.symm)
  -- it is enough to name the other two points in order
  suffices ∃ x y, x < y ∧ a ≠ x ∧ ({a, b, x, y} : Finset ℤ) = A ∧
      (a + b = x + y ∨ b - a = y - x) by
    obtain ⟨x, y, hxy, hne, e, hl⟩ := this
    have hx : x ∈ U := hU (e ▸ by simp)
    have hy : y ∈ U := hU (e ▸ by simp)
    refine ⟨(a, b), ⟨⟨hU ha, hU hb⟩, hlt, hab⟩, (x, y), ?_, fun h => hne (congrArg Prod.fst h),
      e, hl⟩
    by_cases hG : G.Adj x y
    · exact .inl ⟨⟨hx, hy⟩, hxy, hG⟩
    · exact .inr ⟨⟨hx, hy⟩, hxy, hG⟩
  obtain ⟨u, v, w, z, rfl, hcard, hs⟩ := hA
  have hne : u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hcard <;>
      simp only [insert_eq_of_mem, mem_insert, mem_singleton, true_or, or_true] <;>
      intro hcard <;>
      exact absurd hcard (ne_of_lt (lt_of_le_of_lt (card_le_three) (by norm_num)))
  simp only [mem_insert, mem_singleton] at ha hb
  have order : ∀ x y : ℤ, x ≠ y → ({a, b, x, y} : Finset ℤ) = {u, v, w, z} → a ≠ x → a ≠ y →
      (a + b = x + y ∨ b - a = y - x ∨ b - a = x - y) →
      ∃ x y, x < y ∧ a ≠ x ∧ ({a, b, x, y} : Finset ℤ) = {u, v, w, z} ∧
        (a + b = x + y ∨ b - a = y - x) := by
    intro x y hxy e h1 h2 hl
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, h1, e, by omega⟩
    · exact ⟨y, x, h, h2, by rw [pair_comm y x]; exact e, by omega⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hlt (lt_irrefl _)
    | exact order w z n6 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)
    | exact order v z n5 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)
    | exact order v w n4 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)
    | exact order u z n3 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)
    | exact order u w n2 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)
    | exact order u v n1 (by ext t; simp only [mem_insert, mem_singleton]; try tauto) (by omega)
        (by omega) (by omega)

/-- Twice the number of values of `four` on a symmetric set without diagonal is at most its size. -/
private lemma two_mul_ncard_image_four_le {S : Set ((ℤ × ℤ) × ℤ × ℤ)} (hS : S.Finite)
    (hsymm : ∀ k ∈ S, k.swap ∈ S) (hne : ∀ k ∈ S, k.1 ≠ k.2) :
    2 * (four '' S).ncard ≤ S.ncard := by
  classical
  have e : four '' S = (hS.toFinset.image four : Finset (Finset ℤ)) := by simp
  rw [e, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card S hS]
  refine mul_card_image_le_card _ _ fun A hA => ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hA
  have hk' := hS.mem_toFinset.1 hk
  have h : k ≠ k.swap := fun e => hne k hk' (congrArg Prod.fst e)
  rw [← card_pair h]
  refine card_le_card fun l hl => ?_
  rw [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact mem_filter.2 ⟨hk, rfl⟩
  · exact mem_filter.2 ⟨hS.mem_toFinset.2 (hsymm k hk'), four_swap k⟩

/-- Additive four-sets are paid for by edges with a common label, up to the `Q` edge-free ones and
`6B` per edge. -/
theorem two_mul_four_sets_le (h : IsStopped G U R Δ t₃ t₄)
    (hQ : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}.ncard ≤ Q) :
    2 * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard ≤
      2 * Q + {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.1 + k.1.2 = k.2.1 + k.2.2}.ncard
        + {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.2 - k.1.1 = k.2.2 - k.2.1}.ncard
        + 6 * (1 + t₄ + 2 * Δ + 2 * t₃) * (edgePairs G U).ncard := by
  classical
  have fE := finite_edgePairs (G := G) (U := U)
  have fN := finite_nonedgePairs (G := G) (U := U)
  let K₁ := {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.1 + k.1.2 = k.2.1 + k.2.2}
  let K₂ := {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.2 - k.1.1 = k.2.2 - k.2.1}
  let L₁ := {k ∈ edgePairs G U ×ˢ nonedgePairs G U | k.1.1 + k.1.2 = k.2.1 + k.2.2}
  let L₂ := {k ∈ edgePairs G U ×ˢ nonedgePairs G U | k.1.2 - k.1.1 = k.2.2 - k.2.1}
  let I := {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}
  let D₁ := {k ∈ K₁ | k.1 ≠ k.2}
  let D₂ := {k ∈ K₂ | k.1 ≠ k.2}
  have fK₁ : K₁.Finite := (fE.prod fE).subset fun k hk => hk.1
  have fK₂ : K₂.Finite := (fE.prod fE).subset fun k hk => hk.1
  have fL₁ : L₁.Finite := (fE.prod fN).subset fun k hk => hk.1
  have fL₂ : L₂.Finite := (fE.prod fN).subset fun k hk => hk.1
  have fD₁ : D₁.Finite := fK₁.subset fun k hk => hk.1
  have fD₂ : D₂.Finite := fK₂.subset fun k hk => hk.1
  have fI : I.Finite := U.powerset.finite_toSet.subset fun _ hA => mem_powerset.2 hA.2.1
  have hcov : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U} ⊆
      I ∪ (four '' D₁ ∪ (four '' D₂ ∪ (four '' L₁ ∪ four '' L₂))) := by
    rintro A ⟨hA, hU⟩
    by_cases hE : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
    · obtain ⟨p, hp, q, hq | hq, hne, e, hl | hl⟩ := exists_partner hA hU hE
      · exact .inr (.inl ⟨(p, q), ⟨⟨⟨hp, hq⟩, hl⟩, hne⟩, e⟩)
      · exact .inr (.inr (.inl ⟨(p, q), ⟨⟨⟨hp, hq⟩, hl⟩, hne⟩, e⟩))
      · exact .inr (.inr (.inr (.inl ⟨(p, q), ⟨⟨hp, hq⟩, hl⟩, e⟩)))
      · exact .inr (.inr (.inr (.inr ⟨(p, q), ⟨⟨hp, hq⟩, hl⟩, e⟩)))
    · push Not at hE
      exact .inl ⟨hA, hU, hE⟩
  have h1 := Set.ncard_le_ncard hcov (fI.union ((fD₁.image _).union ((fD₂.image _).union
    ((fL₁.image _).union (fL₂.image _)))))
  have h2 := Set.ncard_union_le I (four '' D₁ ∪ (four '' D₂ ∪ (four '' L₁ ∪ four '' L₂)))
  have h3 := Set.ncard_union_le (four '' D₁) (four '' D₂ ∪ (four '' L₁ ∪ four '' L₂))
  have h4 := Set.ncard_union_le (four '' D₂) (four '' L₁ ∪ four '' L₂)
  have h5 := Set.ncard_union_le (four '' L₁) (four '' L₂)
  have h6 : 2 * (four '' D₁).ncard ≤ D₁.ncard := two_mul_ncard_image_four_le fD₁
    (fun k hk => ⟨⟨⟨hk.1.1.2, hk.1.1.1⟩, hk.1.2.symm⟩, hk.2.symm⟩) fun k hk => hk.2
  have h7 : 2 * (four '' D₂).ncard ≤ D₂.ncard := two_mul_ncard_image_four_le fD₂
    (fun k hk => ⟨⟨⟨hk.1.1.2, hk.1.1.1⟩, hk.1.2.symm⟩, hk.2.symm⟩) fun k hk => hk.2
  have h8 : D₁.ncard ≤ K₁.ncard := Set.ncard_le_ncard (fun k hk => hk.1) fK₁
  have h9 : D₂.ncard ≤ K₂.ncard := Set.ncard_le_ncard (fun k hk => hk.1) fK₂
  have h10 := Set.ncard_image_le (f := four) fL₁
  have h11 := Set.ncard_image_le (f := four) fL₂
  have h12 : L₁.ncard ≤ _ := ncard_fiber_product_le fE fN (fun p => p.1 + p.2)
    (ncard_nonedge_sum_le h)
  have h13 : L₂.ncard ≤ _ := ncard_fiber_product_le fE fN (fun p => p.2 - p.1)
    (ncard_nonedge_diff_le h)
  change I.ncard ≤ Q at hQ
  change _ ≤ 2 * Q + K₁.ncard + K₂.ncard + _
  generalize 1 + t₄ + 2 * Δ + 2 * t₃ = B at *
  nlinarith

/-- Twice the number of edges inside `U` is at most `|U| Δ`. -/
private lemma two_mul_ncard_edgePairs_le (h : IsStopped G U R Δ t₃ t₄) :
    2 * (edgePairs G U).ncard ≤ #U * Δ := by
  classical
  have fE := finite_edgePairs (G := G) (U := U)
  let E := {e ∈ U ×ˢ U | G.Adj e.1 e.2}
  have hE : #E ≤ Δ * #U := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun e he => (mem_product.1 (mem_filter.1 he).1).1) Δ fun x hx => ?_
    refine le_trans ?_ (h.degree x hx)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Prod.snd (fun e he => ?_) (fun e he f hf h => ?_)
      (U.finite_toSet.subset fun y hy => hy.1)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact ⟨(mem_product.1 h3).2, h2 ▸ h4⟩
    · exact Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
  have hsub : edgePairs G U ∪ Prod.swap '' edgePairs G U ⊆ (E : Set (ℤ × ℤ)) := by
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact mem_filter.2 ⟨mem_product.2 hp.1, hp.2.2⟩
    · exact mem_filter.2 ⟨mem_product.2 hq.1.symm, hq.2.2.symm⟩
  have hdis : Disjoint (edgePairs G U) (Prod.swap '' edgePairs G U) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨q, hq, rfl⟩
    exact lt_asymm hp.2.1 hq.2.1
  have h1 := Set.ncard_le_ncard hsub E.finite_toSet
  rw [Set.ncard_union_eq hdis fE (fE.image _), Set.ncard_image_of_injective _ Prod.swap_injective,
    Set.ncard_coe_finset] at h1
  rw [mul_comm] at hE
  omega

/-- If every sum and every difference is shared by at most `θ` edges, there are few four-sets. -/
theorem two_mul_four_sets_le_of_light (h : IsStopped G U R Δ t₃ t₄)
    (hQ : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}.ncard ≤ Q)
    (hs : ∀ c, {p ∈ edgePairs G U | p.1 + p.2 = c}.ncard ≤ θ)
    (hd : ∀ c, {p ∈ edgePairs G U | p.2 - p.1 = c}.ncard ≤ θ) :
    2 * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard ≤
      2 * Q + (θ + 3 * (1 + t₄ + 2 * Δ + 2 * t₃)) * (#U * Δ) := by
  have fE := finite_edgePairs (G := G) (U := U)
  have h1 := two_mul_four_sets_le h hQ
  have h2 := ncard_fiber_product_le fE fE (fun p => p.1 + p.2) hs
  have h3 := ncard_fiber_product_le fE fE (fun p => p.2 - p.1) hd
  have h4 := Nat.mul_le_mul_left (θ + 3 * (1 + t₄ + 2 * Δ + 2 * t₃))
    (two_mul_ncard_edgePairs_le h)
  generalize 1 + t₄ + 2 * Δ + 2 * t₃ = B at *
  nlinarith

end ErdosSwarm.Erdos530HPerfect
