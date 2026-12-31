import ErdosSwarm.Erdos28Integers

/-!
# Bounded extensions of integer Sidon sets

Extend a finite Sidon set by two new points with a prescribed missing sum.
At most 2s³ + 3s² + 2s + 1 values of the first point are forbidden, where
s is the size of the set. The estimate is independent of its diameter.
This quantifies the integer construction for the analogue of Erdős #28.
-/

namespace ErdosSwarm.Erdos28

open Finset
open scoped Pointwise

private lemma insert_ok {S : Finset ℤ} (hs : IsSidon (S : Set ℤ)) {x : ℤ}
    (h₁ : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x + a ≠ b + c)
    (h₂ : ∀ a ∈ S, ∀ b ∈ S, 2*x ≠ a+b) :
    x ∉ S ∧ IsSidon (↑(insert x S) : Set ℤ) := by
  refine ⟨fun h => h₂ x h x h (by omega), ?_⟩
  intro a ha c hc b hb d hd he
  simp only [mem_coe, mem_insert] at ha hb hc hd
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    rcases hc with hc|hc <;> rcases hd with hd|hd
  all_goals
    first
    | exact hs a ha c hc b hb d hd he
    | (try have := h₁ a ha c hc d hd
       try have := h₁ b hb c hc d hd
       try have := h₁ c hc a ha b hb
       try have := h₁ d hd a ha b hb
       try have := h₂ a ha b hb
       try have := h₂ c hc d hd
       omega)

private def singleBad (S : Finset ℤ) :=
  ((S ×ˢ S ×ˢ S).image fun p => p.2.1 + p.2.2 - p.1) ∪
    ((S ×ˢ S).image fun p => (p.1 + p.2) / 2)

private lemma single_ok {S : Finset ℤ} {x : ℤ} (hx : x ∉ singleBad S) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x+a ≠ b+c) ∧
    (∀ a ∈ S, ∀ b ∈ S, 2*x ≠ a+b) := by
  constructor
  · intro a ha b hb c hc he
    exact hx (mem_union_left _ (mem_image.mpr
      ⟨(a,b,c), by simp [ha,hb,hc], by dsimp; omega⟩))
  · intro a ha b hb he
    exact hx (mem_union_right _ (mem_image.mpr
      ⟨(a,b), by simp [ha,hb], by dsimp; omega⟩))

private lemma single_card (S : Finset ℤ) :
    (singleBad S).card ≤ S.card^3 + S.card^2 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp only [card_product]
  exact le_of_eq (by ring)

/-- All but cubically many choices of the first point work. -/
theorem exists_forbidden_int_extension (S : Finset ℤ) (hs : IsSidon (S : Set ℤ))
    (n : ℤ) (hn : n ∉ (S : Set ℤ) + (S : Set ℤ)) :
    ∃ B : Finset ℤ, B.card ≤ 2*S.card^3 + 3*S.card^2 + 2*S.card + 1 ∧
      ∀ x ∉ B, x ∉ S ∧ n-x ∉ S ∧ x ≠ n-x ∧
        IsSidon (↑(insert (n-x) (insert x S)) : Set ℤ) := by
  let D := singleBad S
  let E := D.image (n - ·)
  let F := (S ×ˢ S).image fun p => (n + p.1 - p.2) / 2
  let G := S.image fun a => (n+a) / 3
  let H := S.image fun a => (2*n-a) / 3
  refine ⟨D ∪ E ∪ F ∪ G ∪ H ∪ {n/2}, ?_, ?_⟩
  · have hd := single_card S
    have he : E.card ≤ S.card^3 + S.card^2 := card_image_le.trans hd
    have hf : F.card ≤ S.card*S.card := card_image_le.trans (card_product ..).le
    have hg : G.card ≤ S.card := card_image_le
    have hh : H.card ≤ S.card := card_image_le
    apply (card_union_le _ _).trans
    rw [card_singleton]
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) hh).trans
    apply (Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) hg) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hd he)) hf) _) _).trans
    exact le_of_eq (by ring)
  intro x hx
  simp only [mem_union, mem_singleton, not_or] at hx
  obtain ⟨⟨⟨⟨⟨hd,he⟩,hf⟩,hg⟩,hh⟩,hi⟩ := hx
  obtain ⟨hx₁,hx₂⟩ := single_ok (S := S) hd
  obtain ⟨hy₁,hy₂⟩ := single_ok (S := S) (x := n-x) (fun h =>
    he (mem_image.mpr ⟨n-x,h,by omega⟩))
  have h₃ (a) (ha : a ∈ S) : 3*x ≠ n+a := fun _ =>
    hg (mem_image.mpr ⟨a,ha,by omega⟩)
  have h₄ (a) (ha : a ∈ S) : 3*x ≠ 2*n-a := fun _ =>
    hh (mem_image.mpr ⟨a,ha,by omega⟩)
  have h₅ (a) (ha : a ∈ S) (b) (hb : b ∈ S) : 2*x ≠ n+a-b := fun _ =>
    hf (mem_image.mpr ⟨(a,b),by simp [ha,hb],by dsimp; omega⟩)
  have h₆ (a) (ha : a ∈ S) (b) (hb : b ∈ S) : a+b ≠ n := fun h =>
    hn (Set.mem_add.mpr ⟨a,ha,b,hb,h⟩)
  obtain ⟨hx,hsx⟩ := insert_ok hs hx₁ hx₂
  refine ⟨hx, (insert_ok hs hy₁ hy₂).1, by omega, (insert_ok hsx ?_ ?_).2⟩
  · intro a ha b hb c hc
    simp only [mem_insert] at ha hb hc
    rcases ha with rfl|ha <;> rcases hb with rfl|hb <;> rcases hc with rfl|hc
    all_goals
      first
      | exact hy₁ _ ha _ hb _ hc
      | (try have := h₃ _ ha
         try have := h₅ _ ha _ hb
         try have := h₅ _ ha _ hc
         try have := h₆ _ hb _ hc
         try have := hy₂ _ hb _ hb
         try have := hy₂ _ hc _ hc
         omega)
  · intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    all_goals
      first
      | exact hy₂ _ ha _ hb
      | (try have := h₄ _ ha
         try have := h₄ _ hb
         omega)

/-- The first new point can be taken in any interval of this length. -/
theorem exists_bounded_int_extension (S : Finset ℤ) (hs : IsSidon (S : Set ℤ))
    (n : ℤ) (hn : n ∉ (S : Set ℤ) + (S : Set ℤ)) (L : ℤ) :
    ∃ x ∈ Icc L (L+2*((S.card : ℤ)+1)^3),
      x ∉ S ∧ n-x ∉ S ∧ x ≠ n-x ∧ IsSidon (↑(insert (n-x) (insert x S)) : Set ℤ) := by
  obtain ⟨B,hb,h⟩ := exists_forbidden_int_extension S hs n hn
  have hlt : B.card < (Icc L (L+2*((S.card : ℤ)+1)^3)).card := by
    rw [Int.card_Icc]
    have hc : (B.card : ℤ) ≤ 2*(S.card : ℤ)^3+3*S.card^2+2*S.card+1 := by exact_mod_cast hb
    have : (B.card : ℤ) ≤ 2*((S.card : ℤ)+1)^3 := by
      nlinarith only [hc, Nat.cast_nonneg (α := ℤ) S.card, sq_nonneg (S.card : ℤ)]
    omega
  obtain ⟨x,hx,hnx⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x,hx,h x hnx⟩

end ErdosSwarm.Erdos28
