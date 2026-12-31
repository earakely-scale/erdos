import ErdosSwarm.Erdos28IntEscape

/-!
# Local density of sums of a finite integer Sidon set

Pad each summand independently by an integer from [0,L). Reflection bounds
the number of representations of each padded sum by the zero-difference
count. For different original summands, the two padding values determine
both originals. This gives a bound near one half on the density of distinct
sums in any interval much longer than the cardinality of the Sidon set.
-/

namespace ErdosSwarm.Erdos28

open Finset

/-- Distinct sums in the interval starting at u of length N. -/
def intervalSums (S : Finset ℤ) (u : ℤ) (N : ℕ) : Finset ℤ :=
  (Ico u (u + N)).filter fun n => ∃ a ∈ S, ∃ b ∈ S, a + b = n

private lemma reflection {α : Type} (S : Finset α) (f : α → ℤ) (t : ℤ) :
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
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T)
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

private lemma padded_bound (S : Finset ℤ) (hs : IsSidon (S : Set ℤ))
    (I : Finset ℤ) (t : ℤ) :
    #{p ∈ (S ×ˢ I) ×ˢ (S ×ˢ I) | (p.1.1+p.1.2) + (p.2.1+p.2.2) = t} ≤
      I.card * (I.card + S.card) := by
  apply (reflection (S ×ˢ I) (fun p => p.1+p.2) t).trans
  rw [mul_add, ← card_product, ← card_product,
    ← card_filter_add_card_filter_not (fun p => p.1.1 ≠ p.2.1)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
    · intro p hp
      simp only [mem_coe,mem_filter,mem_product] at hp
      exact mem_product.mpr ⟨hp.1.1.1.2,hp.1.1.2.2⟩
    rintro ⟨⟨a,i⟩,b,j⟩ hp ⟨⟨c,k⟩,d,l⟩ hq he
    simp only [mem_coe,mem_filter,mem_product,Prod.mk.injEq] at hp hq he ⊢
    rcases hs a hp.1.1.1.1 c hq.1.1.1.1 d hq.1.1.2.1 b hp.1.1.2.1
      (by omega) with h|h <;> omega
  · apply card_le_card_of_injOn (fun p => (p.1.2,p.1.1))
    · intro p hp
      simp only [mem_coe,mem_filter,mem_product] at hp
      exact mem_product.mpr ⟨hp.1.1.1.2,hp.1.1.1.1⟩
    rintro ⟨⟨a,i⟩,b,j⟩ hp ⟨⟨c,k⟩,d,l⟩ hq he
    simp only [mem_coe,mem_filter,mem_product,Prod.mk.injEq] at hp hq he ⊢
    omega

private def ordered (S : Finset ℤ) (u : ℤ) (N : ℕ) :=
  (S ×ˢ S).filter fun p => p.1+p.2 ∈ Ico u (u+N)

private lemma twice_count (S : Finset ℤ) (u : ℤ) (N : ℕ) :
    2*(intervalSums S u N).card ≤ (ordered S u N).card + S.card := by
  let P := ordered S u N
  have lo : (intervalSums S u N).card ≤ #{p ∈ P | p.1 ≤ p.2} := by
    apply le_trans _ (card_image_le (f := fun p : ℤ × ℤ => p.1+p.2))
    apply card_le_card
    intro n hn
    obtain ⟨h,a,ha,b,hb,rfl⟩ := mem_filter.mp hn
    rcases le_total a b with h'|h'
    · exact mem_image.mpr ⟨(a,b),by simp [P,ordered,ha,hb,h']; exact mem_Ico.mp h,rfl⟩
    · exact mem_image.mpr ⟨(b,a),by simp [P,ordered,ha,hb,add_comm b a,h']; exact mem_Ico.mp h,add_comm ..⟩
  have hi : (intervalSums S u N).card ≤ #{p ∈ P | p.2 ≤ p.1} := by
    apply le_trans _ (card_image_le (f := fun p : ℤ × ℤ => p.1+p.2))
    apply card_le_card
    intro n hn
    obtain ⟨h,a,ha,b,hb,rfl⟩ := mem_filter.mp hn
    rcases le_total a b with h'|h'
    · exact mem_image.mpr ⟨(b,a),by simp [P,ordered,ha,hb,add_comm b a,h']; exact mem_Ico.mp h,add_comm ..⟩
    · exact mem_image.mpr ⟨(a,b),by simp [P,ordered,ha,hb,h']; exact mem_Ico.mp h,rfl⟩
  let X := P.filter fun p => p.1 ≤ p.2
  let Y := P.filter fun p => p.2 ≤ p.1
  have hun : X ∪ Y ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  have hint : (X ∩ Y).card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).1).1).1).1
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    simp only [mem_coe,X,Y,mem_inter,mem_filter,Prod.mk.injEq] at hp hq he ⊢
    omega
  rw [two_mul]
  exact (Nat.add_le_add lo hi).trans
    ((card_union_add_card_inter X Y).symm.le.trans (Nat.add_le_add (card_le_card hun) hint))

/-- A smoothed interval estimate, with the diagonal contribution included. -/
theorem intervalSums_bound (S : Finset ℤ) (hs : IsSidon (S : Set ℤ)) (u : ℤ)
    (N L : ℕ) (hl : 0 < L) :
    2*L*(intervalSums S u N).card ≤ (N+2*L)*(L+S.card)+L*S.card := by
  let I := Ico (0 : ℤ) L
  let T := Ico u (u + N + 2*L)
  let f (p : (ℤ × ℤ) × (ℤ × ℤ)) := (p.1.1+p.1.2) + (p.2.1+p.2.2)
  let Q := ((S ×ˢ I) ×ˢ (S ×ˢ I)).filter fun p => f p ∈ T
  have hi : I.card = L := by unfold I; rw [Int.card_Ico]; omega
  have ht : T.card = N+2*L := by unfold T; rw [Int.card_Ico]; omega
  have hu : Q.card ≤ T.card * (I.card * (I.card + S.card)) := by
    rw [card_eq_sum_card_fiberwise (s := Q) (f := f) (t := T) (fun _ hp => (mem_filter.mp hp).2)]
    calc
      _ ≤ ∑ _ ∈ T, I.card * (I.card + S.card) := by
        refine sum_le_sum fun t _ => le_trans (card_le_card ?_) (padded_bound S hs I t)
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,he⟩
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hd : ((ordered S u N) ×ˢ (I ×ˢ I)).card ≤ Q.card := by
    apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
    · rintro ⟨⟨a,b⟩,i,j⟩ hp
      simp only [mem_coe,ordered,I,mem_product,mem_filter,mem_Ico] at hp
      simp only [mem_coe,Q,I,T,f,mem_product,mem_filter,mem_Ico]
      exact ⟨⟨⟨hp.1.1.1,hp.2.1⟩,hp.1.1.2,hp.2.2⟩,by omega⟩
    rintro ⟨⟨a,b⟩,i,j⟩ _ ⟨⟨c,d⟩,k,l⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨⟨he.1.1,he.2.1⟩,he.1.2,he.2.2⟩
  rw [card_product, card_product, hi] at hd
  rw [ht,hi] at hu
  have ho : L * (ordered S u N).card ≤ (N+2*L)*(L+S.card) := by
    apply Nat.le_of_mul_le_mul_left _ hl
    linarith only [hd,hu]
  linarith only [ho, Nat.mul_le_mul_left L (twice_count S u N)]

/-- In intervals much longer than the set size, at most (K+1)/(2K)
of the integers are sums. -/
theorem intervalSums_half (S : Finset ℤ) (hs : IsSidon (S : Set ℤ)) (u : ℤ)
    (N K : ℕ) (hk : 1 ≤ K) (hN : 64*K^2*S.card ≤ N) :
    2*K*(intervalSums S u N).card ≤ (K+1)*N := by
  rcases eq_empty_or_nonempty S with rfl|hne
  · simp [intervalSums]
  have hp := card_pos.mpr hne
  have h := intervalSums_bound S hs u N (8*K*S.card) (by positivity)
  have h₁ : K*S.card ≤ K^2*S.card :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*S.card by positivity)
  linarith only [h, Nat.mul_le_mul_left S.card hN, Nat.mul_le_mul_left S.card h₁,
    Nat.zero_le (N*S.card)]

end ErdosSwarm.Erdos28
