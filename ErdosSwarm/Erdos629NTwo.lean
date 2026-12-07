import FormalConjectures.ErdosProblems.«629»
import Mathlib.Combinatorics.Hall.Basic

/-!
# Erdős Problem 629: `n(2) = 6` (Erdős–Rubin–Taylor)

`n k` is the least number of vertices of a bipartite (`Colorable 2`) graph `G` on `Fin m` with
`k < χ_L(G)`, where `χ_L(G) = sInf {k | G.IsKChoosable k}` and lists are `Finset ℕ` of card `k`.

* Upper bound. `K₃,₃` (`k33`) with the lists `{1,2}, {1,3}, {2,3}` on each side has no proper
  list colouring: the left side uses at least two colours, and the right vertex whose list is
  a two-element set of used colours has no colour left (`not_isKChoosable_two_k33`). It is
  not `0`- or `1`-choosable either, and it is `6`-choosable by Hall's theorem
  (`isKChoosable_of_card_le`), so `2 < χ_L(K₃,₃)`.
* Lower bound. A bipartite graph on at most five vertices has a colour class `S ⊆ {a, b}`
  with at most two vertices (`a = b` if `|S| ≤ 1`; if `|S| = 2`, the other class has at most
  three). Pick colours `x ∈ L a`, `y ∈ L b` such that no list of the other class is contained
  in `{x, y}`: a common colour of `L a` and `L b` works (in particular if `a = b`), and
  otherwise the four pairs `(x, y)` give four different sets `{x, y}`, while each of the at
  most three other lists rules out at most one of them (`exists_pair_not_subset`). Every
  vertex outside `S` then keeps a colour of its list that no vertex of `S` uses
  (`isKChoosable_two_of_split`, `isKChoosable_two_of_card_le_five`).
-/

open Finset SimpleGraph

namespace ErdosSwarm.Erdos629

open _root_.Erdos629

/-- A graph on at most `k` vertices is `k`-choosable: by Hall's theorem the lists have a system
of distinct representatives, which is a proper colouring. -/
theorem isKChoosable_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : G.IsKChoosable k := by
  classical
  intro L hL
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).1 <| by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · calc #s ≤ Fintype.card V := card_le_univ s
        _ ≤ k := hk
        _ = #(L v) := (hL v).symm
        _ ≤ #(s.biUnion L) := card_le_card (subset_biUnion_of_mem L hv)
  exact ⟨Coloring.mk f fun hab heq => G.ne_of_adj hab (hinj heq), hf⟩

/-- The pigeonhole step: given two-element lists `La`, `Lb` and at most three two-element lists
`L t` (`t ∈ T`), some `x ∈ La`, `y ∈ Lb` have no `L t` inside `{x, y}`. -/
theorem exists_pair_not_subset {ι : Type*} (T : Finset ι) (hT : #T ≤ 3) {La Lb : Finset ℕ}
    (ha : #La = 2) (hb : #Lb = 2) (L : ι → Finset ℕ) (hL : ∀ t, #(L t) = 2) :
    ∃ x ∈ La, ∃ y ∈ Lb, ∀ t ∈ T, ¬ L t ⊆ {x, y} := by
  classical
  by_cases hc : ∃ x ∈ La, x ∈ Lb
  · obtain ⟨x, hxa, hxb⟩ := hc
    refine ⟨x, hxa, x, hxb, fun t _ hsub => ?_⟩
    have := card_le_card hsub
    simp [hL t] at this
  · push Not at hc
    by_contra! hall
    -- every pair `(x, y)` is ruled out by some `t`, and each `t` rules out at most one pair
    have hcover : La ×ˢ Lb ⊆ T.biUnion
        (fun t => (La ×ˢ Lb).filter (fun p => L t ⊆ {p.1, p.2})) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      obtain ⟨t, ht, hsub⟩ := hall p.1 hp1 p.2 hp2
      exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hp, hsub⟩⟩
    have hone : ∀ t ∈ T, #((La ×ˢ Lb).filter (fun p => L t ⊆ {p.1, p.2})) ≤ 1 := by
      intro t _
      rw [card_le_one]
      intro p hp q hq
      obtain ⟨hpm, hps⟩ := mem_filter.1 hp
      obtain ⟨hqm, hqs⟩ := mem_filter.1 hq
      obtain ⟨hp1, hp2⟩ := mem_product.1 hpm
      obtain ⟨hq1, hq2⟩ := mem_product.1 hqm
      have ep : L t = {p.1, p.2} :=
        eq_of_subset_of_card_le hps (by rw [hL t]; exact card_le_two)
      have eq : L t = {q.1, q.2} :=
        eq_of_subset_of_card_le hqs (by rw [hL t]; exact card_le_two)
      have hpq : ({p.1, p.2} : Finset ℕ) = {q.1, q.2} := ep.symm.trans eq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ (by simp)
      have h2 : p.2 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      have e1 : p.1 = q.1 := by
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hq2) (hc p.1 hp1)
      have e2 : p.2 = q.2 := by
        rcases h2 with h2 | h2
        · exact absurd (h2 ▸ hq1 : p.2 ∈ La) (hc p.2 · hp2)
        · exact h2
      exact Prod.ext e1 e2
    have h4 : #(La ×ˢ Lb) = 4 := by rw [card_product, ha, hb]
    have := (card_le_card hcover).trans card_biUnion_le
    have hsum : ∑ t ∈ T, #((La ×ˢ Lb).filter (fun p => L t ⊆ {p.1, p.2})) ≤ ∑ _t ∈ T, 1 :=
      sum_le_sum hone
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    omega

/-- If at most five vertices split into independent sets `S` (at most two vertices) and `Sᶜ`,
the graph is `2`-choosable. -/
theorem isKChoosable_two_of_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hS : #S ≤ 2) (hV : Fintype.card V ≤ 5) (hSi : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hTi : ∀ a ∉ S, ∀ b ∉ S, ¬ G.Adj a b) : G.IsKChoosable 2 := by
  classical
  intro L hL
  have hne : ∀ v, (L v).Nonempty := fun v => card_pos.1 (by rw [hL v]; norm_num)
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Coloring.mk (fun v => isEmptyElim v) fun {u} _ _ => isEmptyElim u,
      fun v => isEmptyElim v⟩
  obtain ⟨v0⟩ := hV
  -- `S ⊆ {a, b}`
  have hsum : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  obtain ⟨a, b, hab, hab'⟩ : ∃ a b : V, S ⊆ {a, b} ∧ (a = b ∨ #Sᶜ ≤ 3) := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨v0, v0, empty_subset _, Or.inl rfl⟩
    · by_cases h1 : #S ≤ 1
      · exact ⟨a, a, fun v hv => by simp [card_le_one.1 h1 v hv a ha], Or.inl rfl⟩
      · obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < #S) a
        refine ⟨a, b, fun v hv => ?_, Or.inr (by omega)⟩
        by_contra hv'
        simp only [mem_insert, mem_singleton, not_or] at hv'
        have : ({a, b, v} : Finset V) ⊆ S := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have := card_le_card this
        rw [card_insert_of_notMem (by simp [hba.symm, Ne.symm hv'.1]),
          card_insert_of_notMem (by simp [Ne.symm hv'.2]), card_singleton] at this
        omega
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ L a, ∃ y ∈ L b, ∀ t ∈ Sᶜ, ¬ L t ⊆ {x, y} := by
    rcases hab' with rfl | hT
    · obtain ⟨x, hx⟩ := hne a
      refine ⟨x, hx, x, hx, fun t _ hsub => ?_⟩
      have := card_le_card hsub
      simp [hL t] at this
    · exact exists_pair_not_subset (Sᶜ) hT (hL a) (hL b) L hL
  -- colours on `S`
  let f : V → ℕ := fun v => if v = a then x else if v = b then y else (L v).min' (hne v)
  have hfL : ∀ v, f v ∈ L v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [f, hx]
    · by_cases hvb : v = b
      · subst hvb; simp [f, hva, hy]
      · simp only [f, hva, hvb, if_false]; exact min'_mem _ _
  have hfS : ∀ v ∈ S, f v ∈ ({x, y} : Finset ℕ) := by
    intro v hv
    have := hab hv
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · simp [f]
    · by_cases hva : v = a
      · simp [f, hva]
      · simp [f, hva]
  -- each vertex outside `S` keeps a colour outside `{x, y}`
  have hfree : ∀ v, v ∉ S → (L v \ {x, y}).Nonempty := by
    intro v hv
    rw [sdiff_nonempty]
    exact hxy v (mem_compl.2 hv)
  let C : V → ℕ := fun v => if hv : v ∈ S then f v else (L v \ {x, y}).min' (hfree v hv)
  refine ⟨Coloring.mk C fun {u v} huv heq => ?_, fun v => ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact hSi u hu v hv huv
    · have h1 : C u ∈ ({x, y} : Finset ℕ) := by simp only [C, hu, dif_pos]; exact hfS u hu
      have h2 := (mem_sdiff.1 (min'_mem (L v \ {x, y}) (hfree v hv))).2
      simp only [C, hv, hu, dif_pos, dif_neg, not_false_eq_true] at heq
      exact h2 (heq ▸ hfS u hu)
    · have h2 := (mem_sdiff.1 (min'_mem (L u \ {x, y}) (hfree u hu))).2
      simp only [C, hv, hu, dif_pos, dif_neg, not_false_eq_true] at heq
      exact h2 (heq.symm ▸ hfS v hv)
    · exact hTi u hu v hv huv
  · show C v ∈ L v
    by_cases hv : v ∈ S
    · simp only [C, hv, dif_pos]; exact hfL v
    · simp only [C, hv, dif_neg, not_false_eq_true]
      exact (mem_sdiff.1 (min'_mem _ _)).1

/-- **Lower bound.** A bipartite graph on at most five vertices is `2`-choosable. -/
theorem isKChoosable_two_of_card_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Colorable 2) (hV : Fintype.card V ≤ 5) : G.IsKChoosable 2 := by
  classical
  obtain ⟨c⟩ := hG
  let A : Finset V := univ.filter (fun v => c v = 0)
  have hcompl : Aᶜ = univ.filter (fun v => c v = 1) := by
    ext v
    simp only [A, mem_compl, mem_filter, mem_univ, true_and]
    have key : ∀ i : Fin 2, ¬ i = 0 ↔ i = 1 := by decide
    exact key (c v)
  have hsum : #A + #Aᶜ = Fintype.card V := by rw [card_add_card_compl]
  have hind : ∀ s : Finset V, (∀ v ∈ s, ∀ w ∈ s, c v = c w) → ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w :=
    fun s hs v hv w hw hvw => c.valid hvw (hs v hv w hw)
  have hA : ∀ v ∈ A, ∀ w ∈ A, c v = c w := by
    intro v hv w hw; simp only [A, mem_filter] at hv hw; rw [hv.2, hw.2]
  have hAc : ∀ v ∈ Aᶜ, ∀ w ∈ Aᶜ, c v = c w := by
    intro v hv w hw; rw [hcompl] at hv hw; simp only [mem_filter] at hv hw; rw [hv.2, hw.2]
  by_cases h2 : #A ≤ 2
  · refine isKChoosable_two_of_split G A h2 hV (hind A hA) ?_
    intro v hv w hw
    exact hind Aᶜ hAc v (mem_compl.2 hv) w (mem_compl.2 hw)
  · refine isKChoosable_two_of_split G Aᶜ (by omega) hV (hind Aᶜ hAc) ?_
    intro v hv w hw
    rw [mem_compl, not_not] at hv hw
    exact hind A hA v hv w hw

/-- `K₃,₃` on `Fin 6`: `i` and `j` are adjacent iff exactly one of them is below `3`. -/
def k33 : SimpleGraph (Fin 6) where
  Adj i j := ((i : ℕ) < 3) ≠ ((j : ℕ) < 3)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel k33.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

theorem k33_colorable : k33.Colorable 2 :=
  ⟨Coloring.mk (fun i => if (i : ℕ) < 3 then 0 else 1) fun {i j} hij heq => by
    simp only [k33] at hij
    by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3 <;> simp_all⟩

/-- The Erdős–Rubin–Taylor lists `{1,2}, {1,3}, {2,3}` on both sides of `K₃,₃`. -/
def ertLists (i : Fin 6) : Finset ℕ :=
  if (i : ℕ) % 3 = 0 then {1, 2} else if (i : ℕ) % 3 = 1 then {1, 3} else {2, 3}

theorem not_isKChoosable_two_k33 : ¬ k33.IsKChoosable 2 := by
  intro h
  obtain ⟨C, hC⟩ := h ertLists (by decide)
  have hv : ∀ i j : Fin 6, k33.Adj i j → C i ≠ C j := fun i j hij => C.valid hij
  have e03 := hv 0 3 (by decide)
  have e04 := hv 0 4 (by decide)
  have e05 := hv 0 5 (by decide)
  have e13 := hv 1 3 (by decide)
  have e14 := hv 1 4 (by decide)
  have e15 := hv 1 5 (by decide)
  have e23 := hv 2 3 (by decide)
  have e24 := hv 2 4 (by decide)
  have e25 := hv 2 5 (by decide)
  have c0 := hC 0
  have c1 := hC 1
  have c2 := hC 2
  have c3 := hC 3
  have c4 := hC 4
  have c5 := hC 5
  simp only [ertLists, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2 c3 c4 c5
  norm_num at c0 c1 c2 c3 c4 c5
  omega

/-- `K₃,₃` is not `k`-choosable for `k ≤ 2`. -/
theorem not_isKChoosable_k33_of_le_two {k : ℕ} (hk : k ≤ 2) : ¬ k33.IsKChoosable k := by
  intro h
  interval_cases k
  · obtain ⟨C, hC⟩ := h (fun _ => ∅) (fun _ => rfl)
    simp at hC
  · obtain ⟨C, hC⟩ := h (fun _ => {0}) (fun _ => rfl)
    have h0 := hC 0
    have h3 := hC 3
    simp only [mem_singleton] at h0 h3
    exact C.valid (show k33.Adj 0 3 by decide) (h0.trans h3.symm)
  · exact not_isKChoosable_two_k33 h

/-- `χ_L(K₃,₃) > 2`. -/
theorem two_lt_listChromaticNumber_k33 : 2 < k33.listChromaticNumber := by
  have h6 : k33.IsKChoosable 6 := isKChoosable_of_card_le k33 (by simp)
  unfold listChromaticNumber
  refine Nat.lt_of_succ_le (le_csInf ⟨6, h6⟩ fun k hk => ?_)
  by_contra! hlt
  exact not_isKChoosable_k33_of_le_two (by omega) hk

/-- **Erdős–Rubin–Taylor.** `n(2) = 6`. -/
theorem n_two_eq : n 2 = 6 := by
  have hmem : 6 ∈ {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧
      2 < G.listChromaticNumber} := ⟨k33, k33_colorable, two_lt_listChromaticNumber_k33⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨6, hmem⟩ fun m ⟨G, hG, hk⟩ => ?_)
  by_contra! hm
  have h2 : G.IsKChoosable 2 := isKChoosable_two_of_card_le_five G hG (by simp; omega)
  have : G.listChromaticNumber ≤ 2 := Nat.sInf_le h2
  omega

/-- FC's `erdos_629.variants.n_two`. -/
theorem erdos_629_n_two : type_of% @_root_.Erdos629.erdos_629.variants.n_two :=
  n_two_eq

end ErdosSwarm.Erdos629
