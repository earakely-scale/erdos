import ErdosSwarm.Erdos20Product

/-!
# Substitution for intersecting families without three-petal sunflowers

Replace each point of a member by an independently chosen inner member,
tagged by that point. Since any two inner members meet, projecting an
intersection recovers the intersection of the two outer members. Once
the outer indices agree, each fibre determines its inner index.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

/-- An indexed intersecting family of n-sets with no three-petal sunflower.
The last condition includes repeated indices, so also enforces injectivity. -/
def HasBlock (n a : ℕ) : Prop :=
  ∃ (α I : Type) (_ : DecidableEq α) (_ : Fintype I) (A : I → Finset α),
    Fintype.card I = a ∧ (∀ i, (A i).card = n) ∧
    (∀ i j, (A i ∩ A j).Nonempty) ∧
    ∀ i j k, A i ∩ A j = A i ∩ A k → A i ∩ A j = A j ∩ A k → i = j ∧ i = k

namespace HasBlock

variable {n d a b : ℕ}

theorem one : HasBlock 1 1 := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => {()}, by simp,
    by simp, fun _ _ => ⟨(), by simp⟩, ?_⟩
  exact fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- For the threshold bound only rigidity is needed. -/
theorem lt_f_of_rigid {α I : Type} [DecidableEq α] [Fintype I] (A : I → Finset α)
    (size : ∀ i, (A i).card = n)
    (rigid : ∀ i j k, A i ∩ A j = A i ∩ A k → A i ∩ A j = A j ∩ A k → i = j ∧ i = k)
    (hn : 1 ≤ n) : Fintype.card I < f n 3 := by
  let F : I → Set α := fun i => ↑(A i)
  have inj : Function.Injective F := by
    intro i j e
    have eq : A i = A j := Finset.coe_injective e
    exact (rigid i j j rfl (by rw [eq])).1
  apply (lt_f_iff_exists_sunflower_free hn (by decide)).mpr
  refine ⟨α, Set.range F, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (Set.ncard_coe_finset _).trans (size i)
  · rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
  · rintro ⟨S, hs, hc, K, hk⟩
    obtain ⟨P, Q, R, pq, pr, qr, rfl⟩ := Set.ncard_eq_three.mp hc
    have hp : P ∈ ({P, Q, R} : Set _) := by simp
    have hq : Q ∈ ({P, Q, R} : Set _) := by simp
    have hr : R ∈ ({P, Q, R} : Set _) := by simp
    obtain ⟨i, rfl⟩ := hs hp
    obtain ⟨j, rfl⟩ := hs hq
    obtain ⟨k, rfl⟩ := hs hr
    apply pq
    apply congrArg F
    refine (rigid i j k ?_ ?_).1
    · apply Finset.coe_injective
      rw [Finset.coe_inter, Finset.coe_inter]
      exact (hk hp hq pq).trans (hk hp hr pr).symm
    · apply Finset.coe_injective
      rw [Finset.coe_inter, Finset.coe_inter]
      exact (hk hp hq pq).trans (hk hq hr qr).symm

/-- An intersecting block gives a strict lower bound on the FC threshold. -/
theorem lt_f (h : HasBlock n a) (hn : 1 ≤ n) : a < f n 3 := by
  obtain ⟨α, I, dec, fin, A, rfl, size, -, rigid⟩ := h
  exact lt_f_of_rigid A size rigid hn

/-- The outer family need not intersect. If it does, the result also intersects. -/
theorem exists_subst {α I : Type} [DecidableEq α] [Fintype I] (A : I → Finset α)
    (sizeA : ∀ i, (A i).card = d)
    (rigA : ∀ i j k, A i ∩ A j = A i ∩ A k → A i ∩ A j = A j ∩ A k → i = j ∧ i = k)
    (inner : HasBlock n b) :
    ∃ (γ L : Type) (_ : DecidableEq γ) (_ : Fintype L) (C : L → Finset γ),
      Fintype.card L = Fintype.card I * b ^ d ∧ (∀ i, (C i).card = d * n) ∧
      ((∀ i j, (A i ∩ A j).Nonempty) → ∀ i j, (C i ∩ C j).Nonempty) ∧
      ∀ i j k, C i ∩ C j = C i ∩ C k → C i ∩ C j = C j ∩ C k → i = j ∧ i = k := by
  obtain ⟨β, J, decB, finJ, B, rfl, sizeB, meetB, rigB⟩ := inner
  let D := Σ i : I, (↥(A i) → J)
  let C : D → Finset (α × β) := fun p =>
    (A p.1).attach.biUnion fun x => {x.val} ×ˢ B (p.2 x)
  have mem (p : D) (x : α) (y : β) :
      (x,y) ∈ C p ↔ ∃ hx : x ∈ A p.1, y ∈ B (p.2 ⟨x,hx⟩) := by
    constructor
    · intro h
      obtain ⟨⟨z,hz⟩, -, h⟩ := mem_biUnion.mp h
      obtain ⟨e, hy⟩ := mem_product.mp h
      have : x = z := mem_singleton.mp e
      subst x
      exact ⟨hz,hy⟩
    · rintro ⟨hx,hy⟩
      exact mem_biUnion.mpr ⟨⟨x,hx⟩, mem_attach _ _, mem_product.mpr ⟨by simp,hy⟩⟩
  have proj (p q : D) : (C p ∩ C q).image Prod.fst = A p.1 ∩ A q.1 := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp h
      rw [mem_inter, mem, mem] at hxy
      exact mem_inter.mpr ⟨hxy.1.choose,hxy.2.choose⟩
    · intro h
      obtain ⟨hp,hq⟩ := mem_inter.mp h
      obtain ⟨y,hy⟩ := meetB (p.2 ⟨x,hp⟩) (q.2 ⟨x,hq⟩)
      rw [mem_inter] at hy
      exact mem_image.mpr ⟨(x,y), mem_inter.mpr
        ⟨(mem _ _ _).mpr ⟨hp,hy.1⟩, (mem _ _ _).mpr ⟨hq,hy.2⟩⟩, rfl⟩
  refine ⟨α × β, D, inferInstance, inferInstance, C, ?_, ?_, ?_, ?_⟩
  · simp [D, Fintype.card_sigma, sizeA]
  · intro p
    unfold C
    rw [card_biUnion]
    · simp [sizeB, sizeA]
    · intro x _ y _ ne
      refine disjoint_left.mpr fun z hx hy => ne (Subtype.ext ?_)
      exact (mem_singleton.mp (mem_product.mp hx).1).symm.trans
        (mem_singleton.mp (mem_product.mp hy).1)
  · intro meetA p q
    have h := meetA p.1 q.1
    rw [← proj p q, image_nonempty] at h
    exact h
  · rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ e g
    have out := rigA i j k
      ((proj ⟨i,u⟩ ⟨j,v⟩).symm.trans (by rw [e, proj]))
      ((proj ⟨i,u⟩ ⟨j,v⟩).symm.trans (by rw [g, proj]))
    obtain ⟨rfl,rfl⟩ := out
    have fibre (u v : ↥(A i) → J) (x : ↥(A i)) (y : β) :
        (x.val,y) ∈ C ⟨i,u⟩ ∩ C ⟨i,v⟩ ↔ y ∈ B (u x) ∩ B (v x) := by
      simp [mem_inter, mem, x.property]
    have eq (x : ↥(A i)) : u x = v x ∧ u x = w x := by
      apply rigB
      · ext y
        rw [← fibre, ← fibre, e]
      · ext y
        rw [← fibre, ← fibre, g]
    rw [show v = u from funext fun x => (eq x).1.symm,
      show w = u from funext fun x => (eq x).2.symm]
    exact ⟨rfl,rfl⟩

/-- Substitute an inner block separately at each of the d outer points. -/
theorem subst (outer : HasBlock d a) (inner : HasBlock n b) :
    HasBlock (d * n) (a * b ^ d) := by
  obtain ⟨α, I, decA, finI, A, rfl, sizeA, meetA, rigA⟩ := outer
  obtain ⟨γ, L, dec, fin, C, hc, size, meet, rig⟩ := exists_subst A sizeA rigA inner
  exact ⟨γ, L, dec, fin, C, hc, size, meet meetA, rig⟩

end HasBlock

end ErdosSwarm.Erdos20
