import ErdosSwarm.Erdos28IntEscape

/-!
# Pairs of integers whose sum lies in a short interval

The number of pairs in a strip of width qL is at most q+1 times
the number in equal blocks of width L. For a Sidon set these pairs
use distinct short differences off the diagonal. For overlapping
subsets the cost of each pair is charged only to the subsets
containing its first endpoint. These are finite bounds for the
integer analogue of Erdős #28.
-/

namespace ErdosSwarm.Erdos28

open Finset

/-- Ordered pairs in blocks with the same index. -/
def blockPairs (S : Finset ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter fun p => p.1 / (L : ℤ) = p.2 / (L : ℤ)

/-- Ordered pairs representing a target in [N,2N). -/
def stripPairs (S : Finset ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter fun p => (N : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 < 2 * (N : ℤ)

private lemma reflection (S : Finset ℤ) (f : ℤ → ℤ) (t : ℤ) :
    #{p ∈ S ×ˢ S | f p.1 + f p.2 = t} ≤ #{p ∈ S ×ˢ S | f p.1 = f p.2} := by
  let U := S.image f
  let T := U ∪ U.image (t - ·)
  let c (i : ℤ) := #{x ∈ S | f x = i}
  have flip (i) (hi : i ∈ T) : t-i ∈ T := by
    rcases mem_union.mp hi with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (by simpa using hj)
  have e : ∑ i ∈ T, c (t-i)^2 = ∑ i ∈ T, c i^2 := by
    exact sum_bij' (fun i _ => t-i) (fun i _ => t-i) flip flip
      (fun _ _ => by simp) (fun _ _ => by simp) fun _ _ => rfl
  have fibres (g : ℤ → ℤ) :
      #{p ∈ S ×ˢ S | f p.2 = g (f p.1)} = ∑ i ∈ T, c i * c (g i) := by
    rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => f p.1) (t := T)
      (fun p hp => mem_union_left _ (mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1))]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_product, mem_filter]
    grind
  have a := fibres (t - ·)
  have b := fibres id
  simp only [show ∀ x y : ℤ, y = t-x ↔ x+y = t by intros; omega] at a
  simp only [id_eq, ← sq] at b
  conv at b => lhs; arg 1; arg 1; ext p; rw [eq_comm]
  rw [a, b]
  have h : (∑ i ∈ T, 2 * (c i * c (t-i))) ≤ ∑ i ∈ T, (c i^2 + c (t-i)^2) := by
    apply sum_le_sum
    intro i _
    rcases le_total (c i) (c (t-i)) with h|h <;> nlinarith
  rw [← mul_sum, sum_add_distrib, e] at h
  omega

private lemma block_bounds (a : ℤ) {L : ℤ} (hL : 0 < L) :
    a / L * L ≤ a ∧ a < a / L * L + L := by
  have h := Int.emod_add_ediv_mul a L
  have := Int.emod_lt_of_pos a hL
  exact ⟨Int.ediv_mul_le a hL.ne', by omega⟩

/-- The sum of the two block indices has at most q+1 possibilities. -/
theorem card_stripPairs_le (S : Finset ℤ) {L : ℕ} (hL : 0 < L) (q : ℕ) :
    (stripPairs S (q*L)).card ≤ (q+1) * (blockPairs S L).card := by
  let f (x : ℤ) := x / (L : ℤ)
  let T := Ico ((q : ℤ)-1) (2*q)
  have h (p : ℤ × ℤ) (hp : p ∈ stripPairs S (q*L)) : f p.1 + f p.2 ∈ T := by
    have hl : 0 < (L : ℤ) := by exact_mod_cast hL
    have h₁ := block_bounds p.1 hl
    have h₂ := block_bounds p.2 hl
    have hs := (mem_filter.mp hp).2
    push_cast at hs
    apply mem_Ico.mpr
    unfold f
    constructor
    · by_contra! hh
      have := mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt hh) hl.le
      linarith
    · apply lt_of_mul_lt_mul_right _ hl.le
      linarith
  rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => f p.1 + f p.2) (t := T) h]
  calc
    _ ≤ ∑ _i ∈ T, (blockPairs S L).card := by
      refine sum_le_sum fun i _ => le_trans (card_le_card ?_) (reflection S f i)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    _ = _ := by rw [sum_const, smul_eq_mul, show T.card = q+1 by unfold T; rw [Int.card_Ico]; omega]

private theorem card_by_diffs (S : Finset ℤ) (hs : IsSidon (S : Set ℤ))
    (P : Finset (ℤ × ℤ)) (hP : P ⊆ S ×ˢ S) (D : Finset ℤ)
    (hD : ∀ p ∈ P, p.1 - p.2 ∈ D) : P.card ≤ S.card + D.card := by
  rw [← card_filter_add_card_filter_not (s := P) (fun p => p.1 = p.2)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (mem_product.mp (hP (mem_filter.mp h).1)).1
    intro p hp q hq he
    exact Prod.ext he (by rw [← (mem_filter.mp hp).2, ← (mem_filter.mp hq).2, he])
  · apply card_le_card_of_injOn (fun p : ℤ × ℤ => p.1-p.2)
    · exact fun p hp => hD p (mem_filter.mp hp).1
    intro p hp q hq he
    obtain ⟨ha,hb⟩ := mem_product.mp (hP (mem_filter.mp hp).1)
    obtain ⟨hc,hd⟩ := mem_product.mp (hP (mem_filter.mp hq).1)
    change p.1 - p.2 = q.1 - q.2 at he
    rcases hs _ ha _ hc _ hd _ hb (by omega) with ⟨h₁,h₂⟩ | h
    · exact Prod.ext h₁ h₂.symm
    · exact False.elim ((mem_filter.mp hp).2 h.1)

/-- A Sidon set in the square window has at most 3L points, and
its off-diagonal pairs in equal blocks have distinct signed gaps. -/
theorem card_blockPairs_le (S : Finset ℤ) (hs : IsSidon (S : Set ℤ))
    {L : ℕ} (hL : 0 < L) (hS : ∀ x ∈ S, |x| ≤ (L : ℤ)^2) :
    (blockPairs S L).card ≤ 5 * L := by
  have hl : 0 < (L : ℤ) := by exact_mod_cast hL
  have h := card_by_diffs S hs (S ×ˢ S) (Subset.refl _) (Icc (-(2 * (L : ℤ)^2)) (2 * (L : ℤ)^2))
    (by
      intro p hp
      have h₁ := abs_le.mp (hS _ (mem_product.mp hp).1)
      have h₂ := abs_le.mp (hS _ (mem_product.mp hp).2)
      exact mem_Icc.mpr (by omega))
  rw [card_product, Int.card_Icc] at h
  have heq : (2 * (L : ℤ)^2 + 1 - -(2 * (L : ℤ)^2) : ℤ).toNat = 4*L^2+1 := by
    rw [show 2 * (L : ℤ)^2 + 1 - -(2 * (L : ℤ)^2) = ↑(4*L^2+1 : ℕ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [heq] at h
  have hc : S.card ≤ 3*L := by
    by_contra! h'
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 3*L+1 ≤ S.card by omega)
    rw [hd] at h
    nlinarith
  have he := card_by_diffs S hs (blockPairs S L) (filter_subset _ _) (Ico (-(L : ℤ)) L)
    (by
      intro p hp
      have h₁ := block_bounds p.1 hl
      have h₂ := block_bounds p.2 hl
      rw [(mem_filter.mp hp).2] at h₁
      exact mem_Ico.mpr (by omega))
  rw [Int.card_Ico] at he
  omega

/-- Multiplicity at just the first endpoint controls the total over a family. -/
theorem sum_card_blockPairs_le (S : Finset ℤ) (L : ℕ) (J : Finset ℕ) (B : ℕ → Finset ℤ)
    (hB : ∀ j ∈ J, B j ⊆ S) {R : ℕ} (hR : ∀ x ∈ S, #{j ∈ J | x ∈ B j} ≤ R) :
    ∑ j ∈ J, (blockPairs (B j) L).card ≤ R * (blockPairs S L).card := by
  calc
    _ ≤ ∑ j ∈ J, #{p ∈ blockPairs S L | p.1 ∈ B j} := by
      refine sum_le_sum fun j hj => card_le_card ?_
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hB j hj hx,hB j hj hy⟩,hq⟩,hx⟩
    _ = ∑ p ∈ blockPairs S L, #{j ∈ J | p.1 ∈ B j} := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ blockPairs S L, R :=
      sum_le_sum fun _ hp => hR _ (mem_product.mp (mem_filter.mp hp).1).1
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end ErdosSwarm.Erdos28
