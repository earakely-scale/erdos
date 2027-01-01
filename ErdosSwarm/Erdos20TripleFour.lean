import ErdosSwarm.Erdos20CrossEdges
import ErdosSwarm.Erdos20TripleSparse

/-!
# Ten intersecting triples for four petals

If a pair xy occurs three times, any member missing both x and y must
consist of the three third points. Removing x or y from the triples
containing exactly one of them gives cross-intersecting edge families.
The possible outside triple lowers the degree budget at all its points.
-/

namespace ErdosSwarm.Erdos20.Triples

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
  {D : Finset α} {x y z : α}

private def side (T : Finset (Finset α)) (x y : α) :=
  (coreLink T {x}).filter fun E => y ∉ E

private theorem mem_side {E : Finset α} :
    E ∈ side T x y ↔ insert x E ∈ T ∧ x ∉ E ∧ y ∉ E := by
  simp [side, mem_coreLink_iff, and_assoc]

private theorem side_degree (hu : ∀ A ∈ T, A.card = 3) (hf : ¬ HasFlower 4 T) (x y z : α) :
    (through (side T x y) z).card ≤ 3 := by
  refine (card_le_card ?_).trans (link_degree hu hf x z)
  intro E he
  obtain ⟨h,m⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,m⟩

private theorem cross (hu : ∀ A ∈ T, A.card = 3) (hi : Intersecting T)
    (hf : ¬ HasFlower 4 T) (ne : x ≠ y) : CrossEdges (side T x y) (side T y x) := by
  refine ⟨fun _ he => link_pair hu x _ (mem_filter.mp he).1,
    fun _ he => link_pair hu y _ (mem_filter.mp he).1,
    side_degree hu hf x y, side_degree hu hf y x, ?_⟩
  intro E he F hF d
  obtain ⟨te,_,ye⟩ := mem_side.mp he
  obtain ⟨tf,_,xf⟩ := mem_side.mp hF
  exact hi _ te _ tf (by simp [ne.symm,ye,xf,d])

private theorem leaves (hu : ∀ A ∈ T, A.card = 3) (hi : Intersecting T)
    (ne : x ≠ y) (big : 3 ≤ (through (through T x) y).card)
    (hd : D ∈ T) (xd : x ∉ D) (yd : y ∉ D) :
    ∀ z ∈ D, ({x,y,z} : Finset α) ∈ T := by
  let f := fun z => ({x,y,z} : Finset α)
  have sub : through (through T x) y ⊆ D.image f := by
    intro A ha
    obtain ⟨ha,ya⟩ := mem_filter.mp ha
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨z,zd,za⟩ := not_disjoint_iff.mp (hi _ hd _ ha)
    have xz : x ≠ z := fun e => xd (e ▸ zd)
    have yz : y ≠ z := fun e => yd (e ▸ zd)
    refine mem_image.mpr ⟨z,zd,eq_of_subset_of_card_le
      (insert_subset xa (insert_subset ya (singleton_subset_iff.mpr za))) ?_⟩
    simp [f,hu _ ha,ne,xz,yz]
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans ((hu _ hd).le.trans big))
  intro z hz
  have m : f z ∈ through (through T x) y := by rw [eq]; exact mem_image_of_mem _ hz
  exact (mem_filter.mp (mem_filter.mp m).1).1

private theorem side_hit (hi : Intersecting T) (hd : D ∈ T) (xd : x ∉ D)
    (y : α) : ∀ E ∈ side T x y, ∃ z ∈ E, z ∈ D := by
  intro E he
  obtain ⟨z,hz,zd⟩ := not_disjoint_iff.mp (hi _ (mem_side.mp he).1 D hd)
  exact ⟨z,(mem_insert.mp hz).resolve_left (fun e => xd (e ▸ zd)),zd⟩

private theorem low (hu : ∀ A ∈ T, A.card = 3) (hf : ¬ HasFlower 4 T)
    (ne : x ≠ y) (xz : x ≠ z) (ht : ({x,y,z} : Finset α) ∈ T) :
    (through (side T x y) z).card ≤ 2 := by
  have sub : through (side T x y) z ⊂ through (coreLink T {x}) z := by
    constructor
    · intro E he
      obtain ⟨h,m⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,m⟩
    · intro h
      have m : ({y,z} : Finset α) ∈ through (coreLink T {x}) z := by
        apply mem_filter.mpr
        exact ⟨mem_coreLink_iff.mpr ⟨by rwa [singleton_union], by simp [ne,xz]⟩, by simp⟩
      exact (mem_side.mp (mem_filter.mp (h m)).1).2.2 (by simp)
  exact Nat.le_of_lt_succ ((card_lt_card sub).trans_le (link_degree hu hf x z))

private theorem six (hu : ∀ A ∈ T, A.card = 3) (hi : Intersecting T)
    (hd : D ∈ T) (xd : x ∉ D) (d : ∀ z ∈ D, (through (side T x y) z).card ≤ 2) :
    (side T x y).card ≤ 6 := by
  have sub : side T x y ⊆ D.biUnion (through (side T x y)) := by
    intro E he
    obtain ⟨z,hz,zd⟩ := side_hit hi hd xd y E he
    exact mem_biUnion.mpr ⟨z,zd,mem_filter.mpr ⟨he,hz⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum d).trans (by simp [hu _ hd]))

private theorem side_count (T : Finset (Finset α)) (ne : x ≠ y) :
    (through T x).card = (through (through T x) y).card + (side T x y).card := by
  rw [codegree_eq_link T ne, through_eq_link]
  exact (card_filter_add_card_filter_not _).symm

/-- Four-petal-sunflower-free intersecting families of triples have size at most ten. -/
theorem intersecting_four_le_ten (hu : ∀ A ∈ T, A.card = 3) (hi : Intersecting T)
    (hf : ¬ HasFlower 4 T) : T.card ≤ 10 := by
  by_cases sparse : ∀ x y, x ≠ y → (through (through T x) y).card ≤ 2
  · exact ten_of_codegree_two hu hi hf sparse
  push Not at sparse
  obtain ⟨x,y,ne,big⟩ := sparse
  have codeg : (through (through T x) y).card = 3 := by
    have h := link_degree hu hf x y
    rw [← codegree_eq_link T ne] at h
    omega
  have xy : through (through T y) x = through (through T x) y := by
    ext
    simp [through,and_right_comm]
  have countx := side_count T ne
  have county := side_count T ne.symm
  rw [xy] at county
  let U := T.filter fun D => x ∉ D ∧ y ∉ D
  have part : T.card + (through (through T x) y).card =
      (through T x).card + (through T y).card + U.card := by
    rw [show T.card = ∑ _A ∈ T, 1 by simp]
    simp only [through,U,filter_filter,card_filter,← sum_add_distrib]
    exact sum_congr rfl fun A _ => by
      by_cases u : x ∈ A <;> by_cases v : y ∈ A <;> simp [u,v]
  have h := cross hu hi hf ne
  rcases U.eq_empty_or_nonempty with em|⟨D,hD⟩
  · rw [em,card_empty] at part
    rcases (side T x y).eq_empty_or_nonempty with a|a
    · rw [a,card_empty] at countx
      have := through_le_ten hu hf y
      omega
    rcases (side T y x).eq_empty_or_nonempty with b|b
    · rw [b,card_empty] at county
      have := through_le_ten hu hf x
      omega
    have := h.seven a b
    omega
  obtain ⟨hd,xd,yd⟩ := mem_filter.mp hD
  have tags := leaves hu hi ne big hd xd yd
  have unique : U.card ≤ 1 := by
    have eq (E) (he : E ∈ U) : D = E := by
      obtain ⟨ht,xe,ye⟩ := mem_filter.mp he
      apply eq_of_subset_of_card_le _ (by rw [hu _ ht,hu _ hd])
      intro z hz
      have m := hi _ (tags z hz) E ht
      simpa [xe,ye] using m
    exact card_le_one.mpr fun A ha B hb => (eq A ha).symm.trans (eq B hb)
  have l (z) (hz : z ∈ D) : (through (side T x y) z).card ≤ 2 :=
    low hu hf ne (fun e => xd (e ▸ hz)) (tags z hz)
  have r (z) (hz : z ∈ D) : (through (side T y x) z).card ≤ 2 :=
    low hu hf ne.symm (fun e => yd (e ▸ hz)) (by rw [insert_comm]; exact tags z hz)
  rcases (side T x y).eq_empty_or_nonempty with a|a
  · rw [a,card_empty] at countx
    have := six hu hi hd yd r
    omega
  rcases (side T y x).eq_empty_or_nonempty with b|b
  · rw [b,card_empty] at county
    have := six hu hi hd xd l
    omega
  have bound := h.six_of_low a b (by
    intro E he
    obtain ⟨z,hz,hD⟩ := side_hit hi hd xd y E he
    exact ⟨z,hz,r z hD⟩) (by
    intro E he
    obtain ⟨z,hz,hD⟩ := side_hit hi hd yd x E he
    exact ⟨z,hz,l z hD⟩)
  omega

/-- All triples on five points attain the bound. -/
theorem intersecting_four_sharp :
    ∃ T : Finset (Finset (Fin 5)), T.card = 10 ∧ (∀ A ∈ T, A.card = 3) ∧
      Intersecting T ∧ ¬ HasFlower 4 T := by
  let F := (univ : Finset (Fin 5)).powersetCard 3
  refine ⟨F, by decide +kernel, fun A ha => (mem_powersetCard.mp ha).2, ?_, ?_⟩
  · unfold Intersecting
    decide +kernel
  rintro ⟨G,sub,hc,K,h⟩
  have size (A) (ha : A ∈ G) : A.card = 3 := (mem_powersetCard.mp (sub ha)).2
  have contains (A) (ha : A ∈ G) : K ⊆ A := by
    obtain ⟨B,hb,ne⟩ := exists_mem_ne (show 1 < G.card by omega) A
    rw [← h B hb A ha ne]
    exact inter_subset_right
  have dis : (G : Set (Finset (Fin 5))).PairwiseDisjoint (fun A => A \ K) := by
    intro A ha B hb ne
    refine disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 ?_
    rw [← h A ha B hb ne]
    exact mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩
  have cover : (G.biUnion fun A => A \ K) ⊆ univ \ K := by
    intro i hi
    obtain ⟨A,_,hi⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have bound := card_le_card cover
  rw [card_biUnion dis, sum_const_nat (m := 3-K.card) (fun A ha => by
        rw [card_sdiff_of_subset (contains A ha), size A ha]),
      hc, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at bound
  have eq (A) (ha : A ∈ G) : K = A :=
    eq_of_subset_of_card_le (contains A ha) (by rw [size A ha]; omega)
  have small : G.card ≤ 1 := card_le_one.mpr fun A ha B hb => (eq A ha).symm.trans (eq B hb)
  omega

end ErdosSwarm.Erdos20.Triples
