import ErdosSwarm.Erdos20TripleExact

/-!
# Two cross-intersecting families of edges

A vertex of degree three must lie on every edge on the opposite side.
Two edges on one side bound the other side by four, and
three edges bound it by three. The two families may share edges.
-/

namespace ErdosSwarm.Erdos20.Triples

open Finset

variable {α : Type*} [DecidableEq α] {L R : Finset (Finset α)} {x y : α}

/-- Every left edge meets every right edge. Each side has maximum degree three. -/
structure CrossEdges (L R : Finset (Finset α)) : Prop where
  left : ∀ A ∈ L, A.card = 2
  right : ∀ A ∈ R, A.card = 2
  degL : ∀ x, (through L x).card ≤ 3
  degR : ∀ x, (through R x).card ≤ 3
  hit : ∀ A ∈ L, ∀ B ∈ R, ¬ Disjoint A B

namespace CrossEdges

theorem symm (h : CrossEdges L R) : CrossEdges R L :=
  ⟨h.right, h.left, h.degR, h.degL, fun _ ha _ hb d => h.hit _ hb _ ha d.symm⟩

private theorem split (h : CrossEdges L R) (e : ({x,y} : Finset α) ∈ R) :
    L.card ≤ (through L x).card + (through L y).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro A ha
  have m := h.hit A ha _ e
  simp only [disjoint_insert_right, disjoint_singleton_right] at m
  simp only [mem_union, through, mem_filter, ha, true_and]
  tauto

private theorem at_most_one (h : CrossEdges L R) (ne : x ≠ y) :
    ((through L x).filter (y ∈ ·)).card ≤ 1 := by
  have eq (A) (ha : A ∈ (through L x).filter (y ∈ ·)) : ({x,y} : Finset α) = A := by
    obtain ⟨ha, hy⟩ := mem_filter.mp ha
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by simp [ne, h.left _ ha])
  exact card_le_one.mpr fun A ha B hb => (eq A ha).symm.trans (eq B hb)

/-- An edge avoiding x must hit all the distinct other endpoints at x. -/
private theorem avoid (h : CrossEdges L R) {B : Finset α} (hb : B ∈ R) (hx : x ∉ B) :
    (through L x).card ≤ 2 := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h.right _ hb)
  simp only [mem_insert, mem_singleton, not_or] at hx
  let M := through L x
  have sub : M ⊆ M.filter (a ∈ ·) ∪ M.filter (b ∈ ·) := by
    intro A ha
    have d := h.hit _ (mem_filter.mp ha).1 _ hb
    simp only [disjoint_insert_right, disjoint_singleton_right] at d
    simp only [mem_union, mem_filter, ha, true_and]
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.at_most_one hx.1) (h.at_most_one hx.2)))

private theorem star (h : CrossEdges L R) (large : 3 ≤ (through L x).card) :
    through R x = R := by
  refine filter_eq_self.mpr fun B hb => by_contra fun hx => ?_
  exact large.not_gt (Nat.lt_succ_of_le (h.avoid hb hx))

private theorem outside (h : CrossEdges L R) (hx : 2 ≤ (through R x).card) :
    (L.filter fun A => x ∉ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  have get (C) (hc : C ∈ through R x) : ∃ y, y ∈ A ∧ y ∈ B ∧ C = {x,y} := by
    have xc : x ∈ C := (mem_filter.mp hc).2
    have hc := (mem_filter.mp hc).1
    obtain ⟨y,e⟩ := card_eq_one.mp
      (show (C.erase x).card = 1 by rw [card_erase_of_mem xc, h.right C hc])
    have ce : C = {x,y} := by rw [← e, insert_erase xc]
    have da := h.hit _ ha _ hc
    have db := h.hit _ hb _ hc
    simp [ce,xa,xb] at da db
    exact ⟨y,da,db,ce⟩
  obtain ⟨C,hc,D,hd,ne⟩ := one_lt_card.mp hx
  obtain ⟨a,aA,aB,rfl⟩ := get C hc
  obtain ⟨b,bA,bB,rfl⟩ := get D hd
  have ab : a ≠ b := fun e => ne (by rw [e])
  exact (eq_of_subset_of_card_le (insert_subset aA (singleton_subset_iff.mpr bA))
    (by simp [ab, h.left A ha])).symm.trans
    (eq_of_subset_of_card_le (insert_subset aB (singleton_subset_iff.mpr bB))
      (by simp [ab, h.left B hb]))

private theorem two (h : CrossEdges L R) (hr : 2 ≤ R.card) : L.card ≤ 4 := by
  by_cases big : ∃ x, 3 ≤ (through L x).card
  · obtain ⟨x,hx⟩ := big
    have le := h.outside (x := x) (by rwa [h.star hx])
    have part : (through L x).card + (L.filter fun A => x ∉ A).card = L.card :=
      card_filter_add_card_filter_not _
    have := h.degL x
    omega
  push Not at big
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h.right _ hb)
  exact (h.split hb).trans (Nat.add_le_add (Nat.le_of_lt_succ (big a)) (Nat.le_of_lt_succ (big b)))

private theorem three (h : CrossEdges L R) (hr : 3 ≤ R.card) : L.card ≤ 3 := by
  by_contra! big
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h.left _ ha)
  have ex : ∃ x, 2 ≤ (through R x).card := by
    have := h.symm.split ha
    by_contra! he
    have := he a
    have := he b
    omega
  obtain ⟨x,hx⟩ := ex
  have part : (through L x).card + (L.filter fun B => x ∉ B).card = L.card :=
    card_filter_add_card_filter_not _
  have le := h.outside hx
  have key : 3 ≤ (through L x).card := by omega
  rw [← h.star key] at hr
  have := h.degL x
  rw [h.symm.star hr] at this
  omega

theorem six_of_two (h : CrossEdges L R) (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) :
    L.card + R.card ≤ 6 := by
  have := h.two hr
  have := h.symm.two hl
  by_cases a : 3 ≤ L.card
  · have := h.symm.three a
    by_cases b : 3 ≤ R.card
    · have := h.three b
      omega
    omega
  omega

theorem seven (h : CrossEdges L R) (hl : L.Nonempty) (hr : R.Nonempty) :
    L.card + R.card ≤ 7 := by
  have one {A B : Finset (Finset α)} (g : CrossEdges A B) (b : B.Nonempty) : A.card ≤ 6 := by
    obtain ⟨E,he⟩ := b
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (g.right E he)
    exact (g.split he).trans (Nat.add_le_add (g.degL x) (g.degL y))
  have := one h hr
  have := one h.symm hl
  by_cases a : 2 ≤ L.card
  · by_cases b : 2 ≤ R.card
    · exact (h.six_of_two a b).trans (by decide)
    omega
  omega

theorem six_of_low (h : CrossEdges L R) (hl : L.Nonempty) (hr : R.Nonempty)
    (lowL : ∀ A ∈ L, ∃ x ∈ A, (through R x).card ≤ 2)
    (lowR : ∀ B ∈ R, ∃ x ∈ B, (through L x).card ≤ 2) :
    L.card + R.card ≤ 6 := by
  have one {A B : Finset (Finset α)} (g : CrossEdges A B) (b : B.Nonempty)
      (low : ∀ E ∈ B, ∃ x ∈ E, (through A x).card ≤ 2) : A.card ≤ 5 := by
    obtain ⟨E,he⟩ := b
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (g.right E he)
    obtain ⟨z,hz,d⟩ := low _ he
    have := g.split he
    have := g.degL x
    have := g.degL y
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl <;> omega
  have := one h hr lowR
  have := one h.symm hl lowL
  by_cases a : 2 ≤ L.card
  · by_cases b : 2 ≤ R.card
    · exact h.six_of_two a b
    omega
  omega

end CrossEdges
end ErdosSwarm.Erdos20.Triples
