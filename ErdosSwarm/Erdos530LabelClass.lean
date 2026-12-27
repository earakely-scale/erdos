import ErdosSwarm.Erdos530FoldBound

/-!
# Erdős #530 in Lean P9eb: the label-class bound when rules 3 and 4 have stopped

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/BARRIER.md` §1 and §2. `G` is a graph on
`ℤ`, `U` a finite set of integers and `R` a finite set of triples. `IsStopped G U R Δ t₃ t₄` says
that inside `U` degrees are at most `Δ`, each vertex lies in at most `t₃` triples of `R`, and each
nonadjacent pair lies in at most `t₄` additive four-sets with no edge and no triple of `R`.

**Lean-checked here:**

* `card_label_class_le`: at most `1 + t₄ + 2Δ + 2t₃` pairwise disjoint nonadjacent pairs in `U` have
  the same sum, or the same difference.
* `exists_induced_path_of_not_hPerfect`: a finite graph that is not h-perfect has an induced path on
  three vertices.
* `card_packing_le_of_isStopped`: if the edges inside `U` have their sum in `S` or their length in
  `D`, at most `(|S| + 2|D|)² (1 + t₄ + 2Δ + 2t₃)` pairwise disjoint subsets of `U` are not
  h-perfect.

**Proofs.** Pair 0 and another pair form an additive four-set. It has a cross edge, or contains a
triple of `R`, or is one of the four-sets that `t₄` counts; each case is counted at pair 0. For the
packing, each edge of an induced path `x, y, z` is one of `|S| + 2|D|` maps `t ↦ ±t + c`, so the two
steps fix the sum or the difference of the pair `x, z`.

**Not Lean-checked:** the refiner itself, that its terminal graphs satisfy `IsStopped`, and the
count of witnessing pairs `r`. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph

/-- Four distinct integers `a, b, c, d` with `a + b = c + d`. -/
def IsAdditiveFour (Q : Finset ℤ) : Prop :=
  ∃ a b c d, Q = {a, b, c, d} ∧ Q.card = 4 ∧ a + b = c + d

/-- The state in which rules 3 and 4 have stopped, with `t₃ = T₃ - 1` and `t₄ = T₄ - 1`. -/
structure IsStopped (G : SimpleGraph ℤ) (U : Finset ℤ) (R : Finset (Finset ℤ))
    (Δ t₃ t₄ : ℕ) : Prop where
  degree : ∀ x ∈ U, {y | y ∈ U ∧ G.Adj x y}.ncard ≤ Δ
  triple_card : ∀ θ ∈ R, θ.card = 3
  rule_three : ∀ x ∈ U, {θ | θ ∈ R ∧ x ∈ θ}.ncard ≤ t₃
  rule_four : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ G.Adj x y →
    {Q : Finset ℤ | IsAdditiveFour Q ∧ Q ⊆ U ∧ x ∈ Q ∧ y ∈ Q ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b) ∧ ∀ θ ∈ R, ¬ θ ⊆ Q}.ncard ≤ t₄

/-- Counting by a relation in which each `b` serves at most one index. -/
lemma card_le_ncard_of_rel {α β : Type*} (J : Finset α) {T : Set β} (hT : T.Finite)
    (r : α → β → Prop) (h : ∀ j ∈ J, ∃ b ∈ T, r j b)
    (hr : ∀ i ∈ J, ∀ j ∈ J, ∀ b, r i b → r j b → i = j) : J.card ≤ T.ncard := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  have : Nonempty β := ⟨(h j₀ hj₀).choose⟩
  choose! g hg hgr using h
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn g (fun j hj => hg j hj)
    (fun i hi j hj e => hr i hi j hj (g i) (hgr i hi) (e ▸ hgr j hj)) hT

/-- **Result 1.** Pairwise disjoint nonadjacent pairs with one label. -/
theorem card_label_class_le {G : SimpleGraph ℤ} {U : Finset ℤ} {R : Finset (Finset ℤ)}
    {Δ t₃ t₄ : ℕ} (h : IsStopped G U R Δ t₃ t₄) {n : ℕ} (u v : Fin n → ℤ)
    (hU : ∀ i, u i ∈ U ∧ v i ∈ U) (hne : ∀ i, u i ≠ v i) (hG : ∀ i, ¬ G.Adj (u i) (v i))
    (hd : ∀ i j, i ≠ j → Disjoint ({u i, v i} : Finset ℤ) {u j, v j})
    (hl : (∃ c, ∀ i, u i + v i = c) ∨ ∃ c, ∀ i, v i - u i = c) :
    n ≤ 1 + t₄ + 2 * Δ + 2 * t₃ := by
  classical
  rcases n with _ | m
  · omega
  have hd' : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j := by
    intro i j hij
    have := hd i j hij
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  let Q (j : Fin (m + 1)) : Finset ℤ := {u 0, v 0, u j, v j}
  have hQ : ∀ j x, x ∈ Q j ↔ x = u 0 ∨ x = v 0 ∨ x = u j ∨ x = v j := by simp [Q]
  -- an element of `Q i` and `Q j` outside pair 0 forces `i = j`
  have huniq : ∀ i j x, x ≠ u 0 → x ≠ v 0 → x ∈ Q i → x ∈ Q j → i = j := by
    intro i j x h1 h2 hi hj
    by_contra hij
    have := hd' i j hij
    rw [hQ] at hi hj
    rcases hi with e | e | e | e <;> rcases hj with e' | e' | e' | e' <;>
      first
        | exact h1 e
        | exact h2 e
        | exact h1 e'
        | exact h2 e'
        | (rw [e] at e'; tauto)
  let N (x : ℤ) : Set ℤ := {y | y ∈ U ∧ G.Adj x y}
  let M (x : ℤ) : Set (Finset ℤ) := {θ | θ ∈ R ∧ x ∈ θ}
  have hN : ∀ x, (N x).Finite := fun x => U.finite_toSet.subset fun y hy => hy.1
  have hM : ∀ x, (M x).Finite := fun x => R.finite_toSet.subset fun y hy => hy.1
  let J : Finset (Fin (m + 1)) := Finset.univ.erase 0
  let J₁ := J.filter fun j => ∃ a ∈ Q j, ∃ b ∈ Q j, G.Adj a b
  let J₂ := J.filter fun j => ∃ θ ∈ R, θ ⊆ Q j
  let J₃ := J.filter fun j => (∀ a ∈ Q j, ∀ b ∈ Q j, ¬ G.Adj a b) ∧ ∀ θ ∈ R, ¬ θ ⊆ Q j
  have hJ : J.card = m := by simp [J]
  have hcov : J ⊆ (J₁ ∪ J₂) ∪ J₃ := by
    intro j hj
    simp only [J₁, J₂, J₃, Finset.mem_union, Finset.mem_filter, hj, true_and]
    by_cases h1 : ∃ a ∈ Q j, ∃ b ∈ Q j, G.Adj a b
    · exact .inl (.inl h1)
    by_cases h2 : ∃ θ ∈ R, θ ⊆ Q j
    · exact .inl (.inr h2)
    push Not at h1 h2
    exact .inr ⟨h1, h2⟩
  have h1 : J₁.card ≤ 2 * Δ := by
    have := card_le_ncard_of_rel J₁ ((hN (u 0)).union (hN (v 0)))
      (fun j y => y ≠ u 0 ∧ y ≠ v 0 ∧ y ∈ Q j) (by
        intro j hj
        obtain ⟨hj, a, ha, b, hb, hab⟩ := Finset.mem_filter.1 hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have h4 := hd' j 0 hj0
        have hu := hU j
        have h00 := hG 0
        have hjj := hG j
        rw [hQ] at ha hb
        simp only [N, Set.mem_union, Set.mem_ofPred_eq, hQ]
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          first
            | exact absurd hab (G.loopless.irrefl _)
            | exact absurd hab h00
            | exact absurd hab.symm h00
            | exact absurd hab hjj
            | exact absurd hab.symm hjj
            | exact ⟨u j, .inl ⟨hu.1, hab⟩, h4.1, h4.2.1, by simp⟩
            | exact ⟨u j, .inr ⟨hu.1, hab⟩, h4.1, h4.2.1, by simp⟩
            | exact ⟨v j, .inl ⟨hu.2, hab⟩, h4.2.2.1, h4.2.2.2, by simp⟩
            | exact ⟨v j, .inr ⟨hu.2, hab⟩, h4.2.2.1, h4.2.2.2, by simp⟩
            | exact ⟨u j, .inl ⟨hu.1, hab.symm⟩, h4.1, h4.2.1, by simp⟩
            | exact ⟨u j, .inr ⟨hu.1, hab.symm⟩, h4.1, h4.2.1, by simp⟩
            | exact ⟨v j, .inl ⟨hu.2, hab.symm⟩, h4.2.2.1, h4.2.2.2, by simp⟩
            | exact ⟨v j, .inr ⟨hu.2, hab.symm⟩, h4.2.2.1, h4.2.2.2, by simp⟩)
      (fun i _ j _ y hi hj => huniq i j y hi.1 hi.2.1 hi.2.2 hj.2.2)
    have h2 := Set.ncard_union_le (N (u 0)) (N (v 0))
    have h3 : (N (u 0)).ncard ≤ Δ := h.degree _ (hU 0).1
    have h4 : (N (v 0)).ncard ≤ Δ := h.degree _ (hU 0).2
    omega
  have h2 : J₂.card ≤ 2 * t₃ := by
    have := card_le_ncard_of_rel J₂ ((hM (u 0)).union (hM (v 0)))
      (fun j θ => θ ∈ R ∧ θ ⊆ Q j) (by
        intro j hj
        obtain ⟨hj, θ, hθ, hs⟩ := Finset.mem_filter.1 hj
        refine ⟨θ, ?_, hθ, hs⟩
        by_contra hn
        simp only [M, Set.mem_union, Set.mem_ofPred_eq, hθ, true_and, not_or] at hn
        have : θ ⊆ {u j, v j} := by
          intro x hx
          have := (hQ j x).1 (hs hx)
          have a1 : x ≠ u 0 := fun e => hn.1 (e ▸ hx)
          have a2 : x ≠ v 0 := fun e => hn.2 (e ▸ hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        have := Finset.card_le_card this
        have := Finset.card_le_two (a := u j) (b := v j)
        have := h.triple_card θ hθ
        omega)
      (fun i _ j _ θ hi hj => by
        have : ∃ x ∈ θ, x ∉ ({u 0, v 0} : Finset ℤ) := by
          by_contra hn
          push Not at hn
          have := Finset.card_le_card (show θ ⊆ {u 0, v 0} from hn)
          have := Finset.card_le_two (a := u 0) (b := v 0)
          have := h.triple_card θ hi.1
          omega
        obtain ⟨x, hx, hx'⟩ := this
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
        exact huniq i j x hx'.1 hx'.2 (hi.2 hx) (hj.2 hx))
    have h2 := Set.ncard_union_le (M (u 0)) (M (v 0))
    have h3 : (M (u 0)).ncard ≤ t₃ := h.rule_three _ (hU 0).1
    have h4 : (M (v 0)).ncard ≤ t₃ := h.rule_three _ (hU 0).2
    omega
  have h3 : J₃.card ≤ t₄ := by
    refine le_trans ?_ (h.rule_four (u 0) (hU 0).1 (v 0) (hU 0).2 (hne 0) (hG 0))
    refine card_le_ncard_of_rel J₃ (U.powerset.finite_toSet.subset fun A hA =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 hA.2.1)) (fun j A => A = Q j) ?_ ?_
    · intro j hj
      obtain ⟨hj, hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have h4 := hd' 0 j hj0.symm
      have hc : (Q j).card = 4 := Finset.card_eq_of_equiv_fin (by
        exact (Finset.equivFinOfCardEq (by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair (hne j)]
          · simp [h4]
          · simp [h4, hne 0])))
      refine ⟨Q j, ⟨?_, ?_, by simp [hQ], by simp [hQ], hj1, hj2⟩, rfl⟩
      · rcases hl with ⟨c, hl⟩ | ⟨c, hl⟩
        · exact ⟨u 0, v 0, u j, v j, rfl, hc, by rw [hl, hl]⟩
        · refine ⟨u 0, v j, v 0, u j, ?_, hc, by linarith [hl 0, hl j]⟩
          ext x
          simp only [hQ, Finset.mem_insert, Finset.mem_singleton]
          tauto
      · intro x hx
        rcases (hQ j x).1 hx with rfl | rfl | rfl | rfl
        exacts [(hU 0).1, (hU 0).2, (hU j).1, (hU j).2]
    · intro i hi j _ A hA hA'
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1
      have h4 := hd' i 0 hi0
      exact huniq i j (u i) h4.1 h4.2.1 (by simp [hQ]) (by rw [← hA', hA]; simp [hQ])
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (J₁ ∪ J₂) J₃
  have := Finset.card_union_le J₁ J₂
  omega

/-- A finite graph that is not h-perfect has an induced path on three vertices. -/
lemma exists_induced_path_of_not_hPerfect {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : ¬ HPerfect H) : ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ x ≠ z ∧ ¬ H.Adj x z := by
  classical
  have := Fintype.ofFinite W
  by_contra hn
  push Not at hn
  obtain ⟨A, -, hA, hA'⟩ := exists_connected_of_not_hPerfect (G := H) Finset.univ fun h =>
    hH (h.of_embedding ⟨⟨fun x => ⟨x, by simp⟩, fun x y e => congrArg Subtype.val e⟩, Iff.rfl⟩)
  have key : ∀ p q : (A : Set W), (H.induce (A : Set W)).Walk p q →
      p = q ∨ H.Adj (p : W) q := by
    intro p q w
    induction w with
    | nil => exact .inl rfl
    | @cons p q s h _ ih =>
      have h : H.Adj (p : W) q := h
      rcases ih with rfl | h'
      · exact .inr h
      · by_cases e : p = s
        · exact .inl e
        · exact .inr (hn _ _ _ h h' fun e' => e (Subtype.ext e'))
  have e : H.induce (A : Set W) = ⊤ := by
    ext p q
    rw [top_adj]
    refine ⟨fun h => h.ne, fun h => ?_⟩
    obtain ⟨w⟩ := hA.preconnected p q
    exact (key p q w).resolve_left h
  rw [e] at hA'
  exact hA' hPerfect_top

/-- **Result 2.** Pairwise disjoint sets that are not h-perfect. -/
theorem card_packing_le_of_isStopped {G : SimpleGraph ℤ} {U : Finset ℤ} {R : Finset (Finset ℤ)}
    {Δ t₃ t₄ : ℕ} (h : IsStopped G U R Δ t₃ t₄) (S D : Finset ℤ)
    (hG : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x + y ∈ S ∨ |x - y| ∈ D)
    (P : Finset (Finset ℤ)) (hPU : ∀ A ∈ P, A ⊆ U)
    (hP : (P : Set (Finset ℤ)).PairwiseDisjoint id)
    (hA : ∀ A ∈ P, ¬ HPerfect (G.induce (A : Set ℤ))) :
    P.card ≤ (S.card + 2 * D.card) ^ 2 * (1 + t₄ + 2 * Δ + 2 * t₃) := by
  classical
  -- the affine maps `x ↦ ε x + c` along an edge
  let L : Finset (ℤ × ℤ) := S.image (fun s => (-1, s)) ∪
    (D.image (fun d => (1, d)) ∪ D.image fun d => (1, -d))
  have hL : L.card ≤ S.card + 2 * D.card := by
    have a1 := Finset.card_union_le (S.image fun s => ((-1 : ℤ), s))
      (D.image (fun d => ((1 : ℤ), d)) ∪ D.image fun d => ((1 : ℤ), -d))
    have a2 := Finset.card_union_le (D.image fun d => ((1 : ℤ), d)) (D.image fun d => ((1 : ℤ), -d))
    have a3 := Finset.card_image_le (s := S) (f := fun s => ((-1 : ℤ), s))
    have a4 := Finset.card_image_le (s := D) (f := fun d => ((1 : ℤ), d))
    have a5 := Finset.card_image_le (s := D) (f := fun d => ((1 : ℤ), -d))
    simp only [L]
    omega
  have hL1 : ∀ l ∈ L, l.1 = 1 ∨ l.1 = -1 := by
    intro l hl
    simp only [L, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have hedge : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ l ∈ L, y = l.1 * x + l.2 := by
    intro x hx y hy hxy
    simp only [L, Finset.mem_union, Finset.mem_image]
    rcases hG x hx y hy hxy with h' | h'
    · exact ⟨(-1, x + y), .inl ⟨_, h', rfl⟩, by simp⟩
    · rcases abs_cases (x - y) with ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨(1, -|x - y|), .inr (.inr ⟨_, h', rfl⟩), by simp only [e]; ring⟩
      · exact ⟨(1, |x - y|), .inr (.inl ⟨_, h', rfl⟩), by simp only [e]; ring⟩
  have hpath : ∀ A ∈ P, ∃ x z : ℤ, ∃ l : (ℤ × ℤ) × (ℤ × ℤ), x ∈ A ∧ z ∈ A ∧ x ≠ z ∧ ¬ G.Adj x z ∧
      l ∈ L ×ˢ L ∧ z = l.2.1 * (l.1.1 * x + l.1.2) + l.2.2 := by
    intro A hAP
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, hxy, hyz, hne, hxz⟩ :=
      exists_induced_path_of_not_hPerfect (hA A hAP)
    have hs := hPU A hAP
    obtain ⟨l, hl, e⟩ := hedge x (hs hx) y (hs hy) hxy
    obtain ⟨l', hl', e'⟩ := hedge y (hs hy) z (hs hz) hyz
    exact ⟨x, z, (l, l'), hx, hz, fun e => hne (Subtype.ext e), hxz,
      Finset.mem_product.2 ⟨hl, hl'⟩, by rw [← e]; exact e'⟩
  choose! x z l hx hz hne hxz hl hxl using hpath
  have hfib : ∀ b ∈ L ×ˢ L, (P.filter fun A => l A = b).card ≤ 1 + t₄ + 2 * Δ + 2 * t₃ := by
    intro b hb
    set F := P.filter fun A => l A = b
    let e := F.equivFin.symm
    have hF : ∀ i, (e i : Finset ℤ) ∈ P ∧ l (e i) = b := fun i => Finset.mem_filter.1 (e i).2
    refine card_label_class_le h (fun i => x (e i)) (fun i => z (e i))
      (fun i => ⟨hPU _ (hF i).1 (hx _ (hF i).1), hPU _ (hF i).1 (hz _ (hF i).1)⟩)
      (fun i => hne _ (hF i).1) (fun i => hxz _ (hF i).1) (fun i j hij => ?_) ?_
    · have hs : ∀ i, ({x (e i), z (e i)} : Finset ℤ) ⊆ (e i : Finset ℤ) := fun i => by
        simp [Finset.insert_subset_iff, hx _ (hF i).1, hz _ (hF i).1]
      exact (hP (hF i).1 (hF j).1 fun h' => hij (e.injective (Subtype.ext h'))).mono (hs i) (hs j)
    · have hz' : ∀ i, z (e i) = b.2.1 * (b.1.1 * x (e i) + b.1.2) + b.2.2 := fun i => by
        have := hxl _ (hF i).1
        rwa [(hF i).2] at this
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.1 hb
      rcases hL1 _ hb1 with h1 | h1 <;> rcases hL1 _ hb2 with h2 | h2 <;>
        simp only [h1, h2] at hz'
      · exact .inr ⟨b.1.2 + b.2.2, fun i => by rw [hz' i]; ring⟩
      · exact .inl ⟨-b.1.2 + b.2.2, fun i => by rw [hz' i]; ring⟩
      · exact .inl ⟨b.1.2 + b.2.2, fun i => by rw [hz' i]; ring⟩
      · exact .inr ⟨-b.1.2 + b.2.2, fun i => by rw [hz' i]; ring⟩
  calc P.card ≤ (1 + t₄ + 2 * Δ + 2 * t₃) * (L ×ˢ L).card :=
        Finset.card_le_mul_card_image_of_maps_to hl _ hfib
    _ = L.card ^ 2 * (1 + t₄ + 2 * Δ + 2 * t₃) := by rw [Finset.card_product]; ring
    _ ≤ _ := by gcongr

end ErdosSwarm.Erdos530HPerfect
