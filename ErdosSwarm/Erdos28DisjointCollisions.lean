import ErdosSwarm.Erdos28SquareTail

/-!
# Collisions of disjoint summand sets for Erdős problem 28

Let `B` and `C` be finite disjoint subsets of `A ⊆ ℕ`. Each mixed pair `(b, c) ∈ B × C`
gives two ordered representations `(b, c)` and `(c, b)` of `b + c` by elements of `A`. These
are distinct because `b ≠ c`, and different mixed pairs give different orientations. A target
`s` hit by `f s` mixed pairs therefore has `sumRep A s ≥ 2 f s`, a surplus over two of at least
`2 (f s - 1)` when `f s ≥ 1`. Summing over the nonempty fibers of addition on `B × C` gives

  `2 (|B| |C| - |B + C|) ≤ ∑ s < X, (sumRep A s - 2)`

whenever every mixed sum is below `X`. With `sumRep_excess_balance` this bounds the number of
collisions by the first moment, the missing sums and the singleton targets below `X`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Pointwise

/-- The two orientations of the mixed pairs with sum `s` are distinct representations
of `s` by elements of `A`. -/
theorem two_mul_card_mixedFiber_le_sumRep {A : Set ℕ} {B C : Finset ℕ}
    (hB : (B : Set ℕ) ⊆ A) (hC : (C : Set ℕ) ⊆ A) (hBC : Disjoint B C) (s : ℕ) :
    2 * ((B ×ˢ C).filter (fun p => p.1 + p.2 = s)).card ≤ sumRep A s := by
  set P := (B ×ˢ C).filter (fun p => p.1 + p.2 = s)
  set Q := (C ×ˢ B).filter (fun p => p.1 + p.2 = s)
  have hQ : Q.card = P.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [P, Q, and_comm, Nat.add_comm]
  have hdisj : Disjoint P Q := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ hP hQ
    simp only [P, Q, mem_filter, mem_product] at hP hQ
    exact disjoint_left.mp hBC hP.1.1 hQ.1.1
  calc
    2 * P.card = (P ∪ Q).card := by rw [card_union_of_disjoint hdisj, hQ, two_mul]
    _ ≤ sumRep A s := by
      rw [sumRep_def]
      apply card_le_card
      rintro ⟨a, b⟩ hp
      simp only [P, Q, mem_union, mem_filter, mem_product] at hp
      simp only [mem_filter, mem_antidiagonal]
      rcases hp with ⟨⟨ha, hb⟩, hs⟩ | ⟨⟨ha, hb⟩, hs⟩
      · exact ⟨hs, hB ha, hC hb⟩
      · exact ⟨hs, hC ha, hB hb⟩

/-- Additive form: twice the number of mixed pairs is at most twice the number of distinct
mixed sums plus the total surplus over two below any cutoff exceeding every mixed sum. -/
theorem two_mul_card_mul_le_two_mul_card_add_add_surplus {A : Set ℕ} {B C : Finset ℕ}
    (hB : (B : Set ℕ) ⊆ A) (hC : (C : Set ℕ) ⊆ A) (hBC : Disjoint B C) {X : ℕ}
    (hX : ∀ b ∈ B, ∀ c ∈ C, b + c < X) :
    2 * (B.card * C.card) ≤ 2 * (B + C).card + ∑ s ∈ range X, (sumRep A s - 2) := by
  have hmaps : ∀ p ∈ B ×ˢ C, p.1 + p.2 ∈ B + C := fun p hp =>
    add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
  have hsub : B + C ⊆ range X := by
    intro s hs
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp hs
    exact mem_range.mpr (hX b hb c hc)
  calc
    2 * (B.card * C.card) =
        ∑ s ∈ B + C, 2 * ((B ×ˢ C).filter (fun p => p.1 + p.2 = s)).card := by
      rw [← mul_sum, ← card_product, card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ s ∈ B + C, (2 + (sumRep A s - 2)) := by
      apply sum_le_sum
      intro s _
      have := two_mul_card_mixedFiber_le_sumRep hB hC hBC s
      omega
    _ = 2 * (B + C).card + ∑ s ∈ B + C, (sumRep A s - 2) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 2 * (B + C).card + ∑ s ∈ range X, (sumRep A s - 2) :=
      Nat.add_le_add_left (sum_le_sum_of_subset hsub) _

/-- **Collision bound.** For finite disjoint `B, C ⊆ A` with every mixed sum below `X`,
twice the number of collisions `|B| |C| - |B + C|` is at most the total surplus of the
representation function over two at targets below `X`. -/
theorem two_mul_card_mul_sub_card_add_le_surplus {A : Set ℕ} {B C : Finset ℕ}
    (hB : (B : Set ℕ) ⊆ A) (hC : (C : Set ℕ) ⊆ A) (hBC : Disjoint B C) {X : ℕ}
    (hX : ∀ b ∈ B, ∀ c ∈ C, b + c < X) :
    2 * (B.card * C.card - (B + C).card) ≤ ∑ s ∈ range X, (sumRep A s - 2) := by
  have h := two_mul_card_mul_le_two_mul_card_add_add_surplus hB hC hBC hX
  generalize B.card * C.card = m at h ⊢
  omega

/-- Through `sumRep_excess_balance`, the collisions are controlled by the first moment, the
missing sums and the singleton targets below `X`. -/
theorem two_mul_add_two_mul_collisions_le {A : Set ℕ} {B C : Finset ℕ}
    (hB : (B : Set ℕ) ⊆ A) (hC : (C : Set ℕ) ⊆ A) (hBC : Disjoint B C) {X : ℕ}
    (hX : ∀ b ∈ B, ∀ c ∈ C, b + c < X) :
    2 * X + 2 * (B.card * C.card - (B + C).card) ≤
      (∑ s ∈ range X, sumRep A s) + 2 * ((range X).filter (fun s => sumRep A s = 0)).card +
        ((range X).filter (fun s => sumRep A s = 1)).card := by
  have h := two_mul_card_mul_sub_card_add_le_surplus hB hC hBC hX
  have hbal := sumRep_excess_balance A X
  omega

end ErdosSwarm.Erdos28
