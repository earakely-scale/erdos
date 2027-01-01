import ErdosSwarm.Erdos20TripleMeet
import ErdosSwarm.Erdos20TwentyTriples

/-!
# Exact threshold for three petals in rank three

In a family of 21 or more triples with no three-petal sunflower, every
triple misses at least eight members. Those members are pairwise intersecting.
A triangle in a point link imposes severe restrictions on such an intersecting
family. First we rule out degree six, then every triangle. The resulting
neighborhood bound of ten contradicts the size of an intersecting family.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

namespace Triples

variable {α : Type*} [DecidableEq α] {T D : Finset (Finset α)}
  {A B U V : Finset α} {x : α}

def miss (T : Finset (Finset α)) (A : Finset α) :=
  T.filter fun B => Disjoint B A

theorem miss_add_touch (T : Finset (Finset α)) (A : Finset α) :
    (miss T A).card + (touch T A).card = T.card :=
  card_filter_add_card_filter_not _

def Intersecting (D : Finset (Finset α)) : Prop :=
  ∀ P ∈ D, ∀ Q ∈ D, ¬ Disjoint P Q

theorem Free.intersecting (h : Free T) (ha : A ∈ T) : Intersecting (miss T A) := by
  intro P hp Q hq hd
  obtain ⟨pt, pa⟩ := mem_filter.mp hp
  obtain ⟨qt, qa⟩ := mem_filter.mp hq
  have ne {R S : Finset α} (hr : R ∈ T) (he : Disjoint R S) : R ≠ S := by
    rintro rfl
    have em := disjoint_self.mp he
    have hc := h.size R hr
    simp [em] at hc
  rw [disjoint_iff_inter_eq_empty] at *
  exact h.avoid P pt Q qt A ha (ne pt (disjoint_iff_inter_eq_empty.mpr hd))
    (ne pt (disjoint_iff_inter_eq_empty.mpr pa)) (ne qt (disjoint_iff_inter_eq_empty.mpr qa))
    (hd.trans pa.symm) (hd.trans qa.symm)

/-- Even the triangle together with its center cannot cover 20 members.
One of its triples meets at most 13 members and the fourth point hits at most six. -/
theorem Triangle.uncovered_twenty (t : Triangle T x U) (h : Free T) (ht : 20 ≤ T.card) :
    ∃ B ∈ T, x ∉ B ∧ Disjoint U B := by
  obtain ⟨a, b, c, rfl, _, _, _, _, _, _, p, _, _⟩ := t
  have small : (touch T {x, a, b} ∪ through T c).card < T.card := by
    have m := h.touch_le p
    have d := h.through_le c
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨B, hb, hn⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_union, touch, through, mem_filter, hb, true_and, disjoint_right,
    not_or, not_not] at hn
  refine ⟨B, hb, hn.1 (by simp), ?_⟩
  simp only [disjoint_insert_left, disjoint_singleton_left]
  exact ⟨hn.1 (by simp), hn.1 (by simp), hn.2⟩

theorem Triangle.uncovered (t : Triangle T x U) (h : Free T) (ht : 21 ≤ T.card) :
    ∃ B ∈ T, x ∉ B ∧ Disjoint U B := t.uncovered_twenty h (by omega)

theorem Triangle.restrict (t : Triangle T x U) (hx : x ∉ B) (hu : Disjoint U B) :
    Triangle (miss T B) x U := by
  obtain ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, p, q, r⟩ := t
  simp only [disjoint_insert_left, disjoint_singleton_left] at hu
  refine ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, ?_, ?_, ?_⟩ <;>
    simp [miss, p, q, r, hx, hu.1, hu.2.1, hu.2.2]

private theorem meet_pair {a b c : α} (hi : Intersecting D)
    (p : ({x, a, b} : Finset α) ∈ D) (q : ({x, a, c} : Finset α) ∈ D)
    (r : ({x, b, c} : Finset α) ∈ D) (ha : A ∈ D) (hx : x ∉ A) :
    (a ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ c ∈ A) ∨ (b ∈ A ∧ c ∈ A) := by
  have u := hi _ p A ha
  have v := hi _ q A ha
  have w := hi _ r A ha
  simp only [disjoint_insert_left, disjoint_singleton_left, hx] at u v w
  tauto

/-- In an intersecting family containing this triangle, every triple off x
uses one of the three pairs, each available at most once more. -/
theorem Triangle.card_le (t : Triangle D x U) (h : Free D) (hi : Intersecting D) :
    D.card ≤ (through D x).card + 3 := by
  obtain ⟨a, b, c, rfl, _, _, _, ab, ac, bc, p, q, r⟩ := t
  let P := extra D {x, a, b} a b
  let Q := extra D {x, a, c} a c
  let R := extra D {x, b, c} b c
  have add {A : Finset α} {u v : α} (ha : A ∈ D) (hx : x ∉ A) (e : u ∈ A ∧ v ∈ A) :
      A ∈ extra D {x, u, v} u v :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hx (he.symm ▸ (by simp : x ∈ ({x, u, v} : Finset α))), ha⟩, e⟩
  have sub : D ⊆ through D x ∪ P ∪ Q ∪ R := by
    intro A ha
    by_cases hx : x ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha, hx⟩)))
    rcases meet_pair hi p q r ha hx with e | e | e
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (add ha hx e)))
    · exact mem_union_left _ (mem_union_right _ (add ha hx e))
    · exact mem_union_right _ (add ha hx e)
  have hp : P.card ≤ 1 := h.extra_le p (by simp) (by simp) ab
  have hq : Q.card ≤ 1 := h.extra_le q (by simp) (by simp) ac
  have hr : R.card ≤ 1 := h.extra_le r (by simp) (by simp) bc
  have s := card_le_card sub
  have u := card_union_le (through D x) P
  have v := card_union_le (through D x ∪ P) Q
  have w := card_union_le (through D x ∪ P ∪ Q) R
  omega

private theorem Triangle.hit (t : Triangle D x U) (hi : Intersecting D)
    (ha : A ∈ D) (hx : x ∉ A) : 2 ≤ (U ∩ A).card := by
  obtain ⟨a, b, c, rfl, _, _, _, ab, ac, bc, p, q, r⟩ := t
  apply one_lt_card.mpr
  rcases meet_pair hi p q r ha hx with e | e | e
  · exact ⟨a, mem_inter.mpr ⟨by simp, e.1⟩, b, mem_inter.mpr ⟨by simp, e.2⟩, ab⟩
  · exact ⟨a, mem_inter.mpr ⟨by simp, e.1⟩, c, mem_inter.mpr ⟨by simp, e.2⟩, ac⟩
  · exact ⟨b, mem_inter.mpr ⟨by simp, e.1⟩, c, mem_inter.mpr ⟨by simp, e.2⟩, bc⟩

theorem two_triangles_small (h : Free D) (hi : Intersecting D)
    (u : Triangle D x U) (v : Triangle D x V) (hd : Disjoint U V) : D.card ≤ 6 := by
  suffices D ⊆ through D x from (card_le_card this).trans (h.through_le x)
  intro A ha
  refine mem_filter.mpr ⟨ha, ?_⟩
  by_contra hx
  have p := u.hit hi ha hx
  have q := v.hit hi ha hx
  have s : (U ∩ A) ∪ (V ∩ A) ⊆ A := union_subset inter_subset_right inter_subset_right
  have sc := card_le_card s
  rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left), h.size A ha] at sc
  omega

/-- Hitting even one point of the triangle removes two triples through x. -/
theorem Triangle.loss (v : Triangle T x V) (hb : ¬ Disjoint V B) :
    (through (miss T B) x).card + 2 ≤ (through T x).card := by
  obtain ⟨y, hy, hyb⟩ := not_disjoint_iff.mp hb
  obtain ⟨P, hp, Q, hq, pq, xp, xq, yp, yq, -⟩ := v.two hy
  let S := through (miss T B) x
  have np : P ∉ S := fun hm => disjoint_left.mp (mem_filter.mp (mem_filter.mp hm).1).2 yp hyb
  have nq : Q ∉ S := fun hm => disjoint_left.mp (mem_filter.mp (mem_filter.mp hm).1).2 yq hyb
  have hs : S ⊆ through T x := fun _ hm =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩
  have sub : insert P (insert Q S) ⊆ through T x :=
    insert_subset (mem_filter.mpr ⟨hp, xp⟩) (insert_subset (mem_filter.mpr ⟨hq, xq⟩) hs)
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [pq, np]), card_insert_of_notMem nq] at le
  exact le

/-- A degree-six point would force two triangles. A triple avoiding the
first one and its center misses at least eight members. If it hits the
second triangle at most seven survive. Otherwise at most six survive. -/
theorem Free.degree_five (h : Free T) (ht : 21 ≤ T.card) (x : α) : (through T x).card ≤ 5 := by
  by_contra! bad
  have deg := h.through_le x
  obtain ⟨U, V, u, v, uv⟩ := h.two_triangles (show (through T x).card = 6 by omega)
  obtain ⟨B, hb, hx, hu⟩ := u.uncovered h ht
  have m := miss_add_touch T B
  have l := h.touch_le hb
  have f := h.mono (show miss T B ⊆ T from filter_subset _ _)
  have i := h.intersecting hb
  have e := u.restrict hx hu
  by_cases hv : Disjoint V B
  · have := two_triangles_small f i e (v.restrict hx hv) uv
    omega
  · have := v.loss hv
    have := e.card_le f i
    omega

theorem Free.no_triangle (h : Free T) (ht : 21 ≤ T.card) (x : α) (U : Finset α) :
    ¬ Triangle T x U := by
  intro u
  obtain ⟨B, hb, hx, hu⟩ := u.uncovered h ht
  have m := miss_add_touch T B
  have l := h.touch_le_five hb (h.degree_five ht)
  have f := h.mono (show miss T B ⊆ T from filter_subset _ _)
  have c := (u.restrict hx hu).card_le f (h.intersecting hb)
  have d := f.through_le x
  omega

/-- A family of triples without a three-petal sunflower has at most 20 members. -/
theorem Free.card_le_twenty (h : Free T) : T.card ≤ 20 := by
  by_contra! ht
  obtain ⟨A, ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have small := h.touch_le_no_triangle ha (h.no_triangle ht)
  have m := miss_add_touch T A
  obtain ⟨B, hb⟩ := card_pos.mp (show 0 < (miss T A).card by omega)
  have sub : miss T A ⊆ touch T B := fun C hc =>
    mem_filter.mpr ⟨(mem_filter.mp hc).1, h.intersecting ha C hc B hb⟩
  have big := card_le_card sub
  have := h.touch_le_no_triangle (mem_filter.mp hb).1 (h.no_triangle ht)
  omega

end Triples

open Triples

/-- The rank-three threshold for three petals, attained from below by the
two disjoint copies of the ten-triple example. -/
theorem f_three_three_eq : f 3 3 = 21 := by
  refine le_antisymm ?_ twenty_lt_f_three_three
  apply Nat.sInf_le
  intro α F hf
  classical
  obtain ⟨T, ht, hm⟩ := exists_finset_family (by decide : 0 < 3)
    (lt_of_lt_of_le (by decide : 0 < 21) hf.2) hf.1
  by_contra hno
  have free : Free T := by
    constructor
    · intro A ha
      simpa only [Set.ncard_coe_finset] using hf.1 _ ((hm A).mp ha)
    · intro A ha B hb C hc ab ac bc e g
      let G : Finset (Finset α) := {A, B, C}
      have sub : G ⊆ T := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
      have eq : ∀ P ∈ G, ∀ Q ∈ G, P ≠ Q → P ∩ Q = A ∩ B := by
        intro P hp Q hq pq
        simp only [G, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first | exact (pq rfl).elim | rfl | exact e.symm | exact g.symm |
            exact inter_comm _ _ | exact (inter_comm _ _).trans e.symm |
            exact (inter_comm _ _).trans g.symm
      apply hno
      refine ⟨((↑) : Finset α → Set α) '' (G : Set _), ?_, ?_, (↑(A ∩ B) : Set α), ?_⟩
      · rintro _ ⟨P, hp, rfl⟩
        exact (hm P).mp (sub hp)
      · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
        simp [G, ab, ac, bc]
      · rintro _ ⟨P, hp, rfl⟩ _ ⟨Q, hq, rfl⟩ hn
        rw [← Finset.coe_inter, eq P hp Q hq (fun he => hn (congrArg _ he))]
  exact (Nat.not_succ_le_self 20) ((hf.2.trans ht.ge).trans free.card_le_twenty)

/-- The link recurrence with the exact rank-three input. -/
theorem f_four_three_le_155 : f 4 3 ≤ 155 := by
  have h := pred_f_succ_le (n := 3) (k := 3) (by decide) (by decide)
  rw [f_three_three_eq, show 3 + 1 = (4 : ℕ) by rfl] at h
  omega

end ErdosSwarm.Erdos20
