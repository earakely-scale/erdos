import ErdosSwarm

/-! Root import checks for the neighborhoods of triples. -/

open ErdosSwarm.Erdos20.Triples

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {A : Finset α}

example (h : Free T) (x : α) : (T.filter (x ∈ ·)).card ≤ 6 := h.through_le x

example (h : Free T) (ha : A ∈ T) :
    (T.filter fun B => ¬ Disjoint B A).card ≤ 13 := h.touch_le ha

example (h : Free T) (ha : A ∈ T) (hd : ∀ x, (T.filter (x ∈ ·)).card ≤ 5) :
    (T.filter fun B => ¬ Disjoint B A).card ≤ 11 := h.touch_le_five ha hd

example (h : Free T) (ha : A ∈ T) (hn : ∀ x U, ¬ Triangle T x U) :
    (T.filter fun B => ¬ Disjoint B A).card ≤ 10 := h.touch_le_no_triangle ha hn

example (h : Free T) (x : α) (hd : (T.filter (x ∈ ·)).card = 6) :
    ∃ U V : Finset α, U.card = 3 ∧ V.card = 3 ∧ Disjoint U V ∧
      (T.filter (x ∈ ·)).image (·.erase x) = U.powersetCard 2 ∪ V.powersetCard 2 :=
  h.link_six hd

#print axioms Free.through_le
#print axioms Free.touch_le
#print axioms Free.touch_le_five
#print axioms Free.touch_le_no_triangle
#print axioms Free.link_six
