import ErdosSwarm.Erdos20TripleExact
import ErdosSwarm.Erdos20RankTwoExact
import ErdosSwarm.Erdos20TraceCover

/-!
# Intersecting triples with pair multiplicity at most two

In a three-petal sunflower the core must be a singleton. Every triple
missing it is a transversal of three disjoint pairs. Count complementary
transversals together. If there is no such sunflower, use the accepted
triangle and neighborhood estimates for three petals.
-/

namespace ErdosSwarm.Erdos20.Triples

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
  {A B C : Finset α} {x y : α}

/-- At most one member of each complementary pair of transversals occurs. -/
theorem four_transversals (hu : ∀ D ∈ T, D.card = 3) (hi : Intersecting T)
    (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hit : ∀ D ∈ T, ¬ Disjoint A D ∧ ¬ Disjoint B D ∧ ¬ Disjoint C D) : T.card ≤ 4 := by
  let U := A ∪ B ∪ C
  let P := (A ×ˢ B ×ˢ C).image fun p => ({p.1,p.2.1,p.2.2} : Finset α)
  have small : P.card ≤ 8 := card_image_le.trans (by simp [card_product,a,b,c])
  have shape (D) (hd : D ∈ T) :
      ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, D = {x,y,z} := by
    obtain ⟨p,q,r⟩ := hit D hd
    obtain ⟨x,hx,dx⟩ := not_disjoint_iff.mp p
    obtain ⟨y,hy,dy⟩ := not_disjoint_iff.mp q
    obtain ⟨z,hz,dz⟩ := not_disjoint_iff.mp r
    have xy : x ≠ y := fun e => disjoint_left.mp ab hx (e.symm ▸ hy)
    have xz : x ≠ z := fun e => disjoint_left.mp ac hx (e.symm ▸ hz)
    have yz : y ≠ z := fun e => disjoint_left.mp bc hy (e.symm ▸ hz)
    refine ⟨x,hx,y,hy,z,hz,?_⟩
    exact (eq_of_subset_of_card_le
      (insert_subset dx (insert_subset dy (singleton_subset_iff.mpr dz)))
      (by simp [hu D hd,xy,xz,yz])).symm
  have sub : T ⊆ P := by
    intro D hd
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := shape D hd
    exact mem_image.mpr ⟨(x,y,z), by simp [hx,hy,hz], rfl⟩
  have all (D) (hd : D ∈ T) : D ⊆ U := by
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := shape D hd
    simp [insert_subset_iff,U, hx,hy,hz]
  let f := fun D : Finset α => U \ D
  have other : T.image f ⊆ P := by
    intro E he
    obtain ⟨D,hd,rfl⟩ := mem_image.mp he
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := shape D hd
    obtain ⟨i,ei⟩ := card_eq_one.mp (show (A.erase x).card = 1 by rw [card_erase_of_mem hx,a])
    obtain ⟨j,ej⟩ := card_eq_one.mp (show (B.erase y).card = 1 by rw [card_erase_of_mem hy,b])
    obtain ⟨k,ek⟩ := card_eq_one.mp (show (C.erase z).card = 1 by rw [card_erase_of_mem hz,c])
    have iA := mem_erase.mp (show i ∈ A.erase x by simp [ei])
    have jB := mem_erase.mp (show j ∈ B.erase y by simp [ej])
    have kC := mem_erase.mp (show k ∈ C.erase z by simp [ek])
    refine mem_image.mpr ⟨(i,j,k), by simp [iA.2,jB.2,kC.2], ?_⟩
    ext w
    have ha := Finset.ext_iff.mp ei w
    have hb := Finset.ext_iff.mp ej w
    have hc := Finset.ext_iff.mp ek w
    have h₁ := (disjoint_left.mp ab) (a := w)
    have h₂ := (disjoint_left.mp ac) (a := w)
    have h₃ := (disjoint_left.mp bc) (a := w)
    simp only [f,U,mem_sdiff,mem_union,mem_erase,mem_insert,mem_singleton] at ha hb hc ⊢
    grind
  have dis : Disjoint T (T.image f) := by
    refine disjoint_left.mpr fun D hd he => ?_
    obtain ⟨E,hE,rfl⟩ := mem_image.mp he
    exact hi _ hd _ hE (disjoint_left.mpr fun y hy => (mem_sdiff.mp hy).2)
  have inj : Set.InjOn f (T : Set (Finset α)) := by
    intro D hd E he eq
    have h := congrArg (fun S => U \ S) eq
    simpa only [f, Finset.sdiff_sdiff_eq_self (all D hd), Finset.sdiff_sdiff_eq_self (all E he)] using h
  have bound := (card_le_card (union_subset sub other)).trans small
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at bound
  omega

theorem link_pair (hu : ∀ D ∈ T, D.card = 3) (x : α) :
    ∀ D ∈ coreLink T {x}, D.card = 2 := by
  intro D hd
  obtain ⟨ht,dis⟩ := mem_coreLink_iff.mp hd
  have h := hu _ ht
  rw [card_union_of_disjoint dis, card_singleton] at h
  omega

theorem through_eq_link (T : Finset (Finset α)) (x : α) :
    (through T x).card = (coreLink T {x}).card := by
  simp only [through, coreLink_card, singleton_subset_iff]

theorem link_degree (hu : ∀ D ∈ T, D.card = 3) (hf : ¬ HasFlower 4 T) (x y : α) :
    (through (coreLink T {x}) y).card ≤ 3 := by
  by_contra! big
  obtain ⟨G,hg,hc⟩ := exists_subset_card_eq big
  apply hf
  apply HasFlower.of_coreLink (K := {x})
  refine ⟨G, hg.trans (filter_subset _ _), hc, {y}, ?_⟩
  intro A ha B hb ne
  obtain ⟨ha,ya⟩ := mem_filter.mp (hg ha)
  obtain ⟨hb,yb⟩ := mem_filter.mp (hg hb)
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ya,yb⟩, ?_⟩
  intro z hz
  by_contra zy
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  apply ne
  exact (eq_of_subset_of_card_le (insert_subset za (singleton_subset_iff.mpr ya))
    (by simp [zy, link_pair hu x A ha])).symm.trans
    (eq_of_subset_of_card_le (insert_subset zb (singleton_subset_iff.mpr yb))
      (by simp [zy, link_pair hu x B hb]))

/-- Rank two in the link, with maximum degree and matching number both three. -/
theorem through_le_ten (hu : ∀ D ∈ T, D.card = 3) (hf : ¬ HasFlower 4 T) (x : α) :
    (through T x).card ≤ 10 := by
  rw [through_eq_link]
  have m : MatchingBound (coreLink T {x}) 3 :=
    matchingBound_of_no_flower fun h => hf h.of_coreLink
  exact card_le_of_degree_matching (d := 3) (by decide) (link_pair hu x) (link_degree hu hf x) m

/-- Count the triples through x and y by deleting x. -/
theorem codegree_eq_link (T : Finset (Finset α)) (ne : x ≠ y) :
    (through (through T x) y).card = (through (coreLink T {x}) y).card := by
  rw [show through (through T x) y = through (through T y) x by ext; simp [through, and_right_comm]]
  rw [through_eq_link]
  congr 1
  ext D
  simp [through,mem_coreLink_iff,ne.symm,and_left_comm,and_comm]

private theorem ten_of_free (h : Free T) (hi : Intersecting T) : T.card ≤ 10 := by
  by_cases tri : ∃ x U, Triangle T x U
  · obtain ⟨x,U,t⟩ := tri
    exact (t.card_le h hi).trans (by have := h.through_le x; omega)
  push Not at tri
  rcases T.eq_empty_or_nonempty with rfl|⟨A,ha⟩
  · simp
  exact (card_le_card (show T ⊆ touch T A from fun B hb =>
    mem_filter.mpr ⟨hb,hi B hb A ha⟩)).trans (h.touch_le_no_triangle ha tri)

/-- The low multiplicity case of the sharp bound for four petals. -/
theorem ten_of_codegree_two (hu : ∀ D ∈ T, D.card = 3) (hi : Intersecting T)
    (hf : ¬ HasFlower 4 T)
    (hd : ∀ x y, x ≠ y → (through (through T x) y).card ≤ 2) : T.card ≤ 10 := by
  by_cases free : Free T
  · exact ten_of_free free hi
  have ex : ∃ A ∈ T, ∃ B ∈ T, ∃ C ∈ T, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C := by
    by_contra! he
    exact free ⟨hu, he⟩
  obtain ⟨A,ha,B,hb,C,hc,ab,ac,bc,e,g⟩ := ex
  obtain ⟨x,xa,xb⟩ := not_disjoint_iff.mp (hi _ ha _ hb)
  have xc := (mem_inter.mp (e ▸ (show x ∈ A ∩ B from mem_inter.mpr ⟨xa,xb⟩) :
    x ∈ A ∩ C)).2
  have core : A ∩ B = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨xa,xb⟩, ?_⟩
    intro y hy
    by_contra yx
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    have yc := (mem_inter.mp (show y ∈ A ∩ C by rwa [← e])).2
    have sub : ({A,B,C} : Finset _) ⊆ through (through T x) y := by
      simp [insert_subset_iff,through,ha,hb,hc,xa,xb,xc,ya,yb,yc]
    have bad := (card_le_card sub).trans (hd x y (Ne.symm yx))
    simp [ab,ac,bc] at bad
  let M := T.filter fun D => x ∉ D
  have part : (through T x).card + M.card = T.card := card_filter_add_card_filter_not _
  rcases M.eq_empty_or_nonempty with em|⟨D,hD⟩
  · rw [em,card_empty,add_zero] at part
    exact part ▸ through_le_ten hu hf x
  have dis {E F : Finset α} (h : E ∩ F = {x}) : Disjoint (E.erase x) (F.erase x) := by
    refine disjoint_left.mpr fun y hy hz => (mem_erase.mp hy).1 ?_
    have hm := mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2⟩
    rwa [h,mem_singleton] at hm
  have sub : M ⊆ T := filter_subset _ _
  have hit (E) (he : E ∈ M) (F) (hf : F ∈ T) : ¬ Disjoint (F.erase x) E := by
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp (hi F hf _ (sub he))
    have yx : y ≠ x := fun eq => (mem_filter.mp he).2 (eq ▸ hz)
    exact not_disjoint_iff.mpr ⟨y,mem_erase.mpr ⟨yx,hy⟩,hz⟩
  have four : M.card ≤ 4 :=
    four_transversals (fun E he => hu E (sub he))
      (fun E he F hF => hi E (sub he) F (sub hF))
      (by rw [card_erase_of_mem xa, hu A ha]) (by rw [card_erase_of_mem xb, hu B hb])
      (by rw [card_erase_of_mem xc, hu C hc])
      (dis core) (dis (e.symm.trans core)) (dis (g.symm.trans core))
      (fun E he => ⟨hit E he A ha,hit E he B hb,hit E he C hc⟩)
  have six : (through T x).card ≤ 6 := by
    have cover : through T x ⊆ D.biUnion (through (through T x)) := by
      intro E he
      obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp (hi D (sub hD) E (mem_filter.mp he).1)
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨he,hz⟩⟩
    refine ((card_le_card cover).trans card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _y ∈ D, 2 := sum_le_sum fun y hy => hd x y fun eq => (mem_filter.mp hD).2 (eq ▸ hy)
      _ = 6 := by simp [hu D (sub hD)]
  omega

end ErdosSwarm.Erdos20.Triples
