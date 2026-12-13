import FormalConjectures.ErdosProblems.«83»

/-!
# Erdős #83: the extremal family for 2-intersecting `2n`-subsets of `[4n]`

Formal Conjectures states `erdos_83.variants.extremal`: for every `n` there is a family `F` of
`2n`-subsets of `Fin (4n)` whose members pairwise meet in at least two points and which has
exactly `(C(4n, 2n) - C(2n, n)²) / 2` members. This is the family of Erdős, Ko and Rado that
Ahlswede and Khachatrian proved optimal.

Let `L = {i < 2n}` be the low half and `c(A) = |A ∩ L|`. We take
`F = {A : |A| = 2n, n + 1 ≤ c(A)}` (`family`).
* Two members meet in at least two points of `L`, since `c(A) + c(B) ≥ 2n + 2 = |L| + 2`
  (`two_le_card_inter`).
* The complement `A ↦ Aᶜ` maps `2n`-sets to `2n`-sets and sends `c(A)` to `2n - c(A)`, so it is
  a bijection between `F` and the sets with `c(A) < n` (`card_low_eq`).
* The sets with `c(A) = n` correspond to pairs `(A ∩ L, A \ L)` of `n`-subsets of `L` and of
  `Lᶜ`, so there are `C(2n, n)²` of them (`card_middle`).

All `C(4n, 2n)` sets of size `2n` fall into these three classes, which gives
`2 |F| + C(2n, n)² = C(4n, 2n)` (`two_mul_card_family_add`).
-/

namespace ErdosSwarm.Erdos83

open Finset

/-- The low half `L = {i < 2n}` of `Fin (4n)`. -/
def low (n : ℕ) : Finset (Fin (4 * n)) := univ.filter fun i => (i : ℕ) < 2 * n

lemma mem_low {n : ℕ} {i : Fin (4 * n)} : i ∈ low n ↔ (i : ℕ) < 2 * n := by
  simp [low]

lemma card_low (n : ℕ) : (low n).card = 2 * n := by
  rw [low, Fin.card_filter_val_lt]
  omega

lemma card_compl_low (n : ℕ) : (low n)ᶜ.card = 2 * n := by
  rw [card_compl, Fintype.card_fin, card_low]
  omega

/-- The Erdős–Ko–Rado family: `2n`-subsets of `Fin (4n)` with at least `n + 1` points in `L`. -/
def family (n : ℕ) : Finset (Finset (Fin (4 * n))) :=
  (powersetCard (2 * n) univ).filter fun A => n + 1 ≤ (A ∩ low n).card

lemma mem_family {n : ℕ} {A : Finset (Fin (4 * n))} :
    A ∈ family n ↔ A.card = 2 * n ∧ n + 1 ≤ (A ∩ low n).card := by
  simp [family, mem_powersetCard]

/-- Two members of the family meet in at least two points (both inside `L`). -/
lemma two_le_card_inter {n : ℕ} {A B : Finset (Fin (4 * n))} (hA : A ∈ family n)
    (hB : B ∈ family n) : 2 ≤ (A ∩ B).card := by
  rw [mem_family] at hA hB
  have hU : ((A ∩ low n) ∪ (B ∩ low n)).card ≤ 2 * n := by
    rw [← card_low n]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hI : ((A ∩ low n) ∩ (B ∩ low n)).card ≤ (A ∩ B).card :=
    card_le_card fun x hx => by
      simp only [mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2.1⟩
  have := card_union_add_card_inter (A ∩ low n) (B ∩ low n)
  omega

/-- For a `2n`-set, the complement has `2n - c(A)` points in `L`. -/
lemma card_compl_inter_low {n : ℕ} (A : Finset (Fin (4 * n))) :
    (Aᶜ ∩ low n).card + (A ∩ low n).card = 2 * n := by
  have h := card_sdiff_add_card_inter (low n) A
  rw [card_low] at h
  have e : Aᶜ ∩ low n = low n \ A := by
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  rw [← h, e, inter_comm A (low n)]

lemma card_compl_of_card {n : ℕ} {A : Finset (Fin (4 * n))} (hA : A.card = 2 * n) :
    Aᶜ.card = 2 * n := by
  rw [card_compl, Fintype.card_fin, hA]
  omega

/-- The sets with `c(A) < n` are as many as the family, by complement. -/
lemma card_low_eq (n : ℕ) :
    ((powersetCard (2 * n) univ).filter fun A : Finset (Fin (4 * n)) =>
        ¬ n + 1 ≤ (A ∩ low n).card ∧ ¬ (A ∩ low n).card = n).card = (family n).card := by
  refine card_nbij' (fun A => Aᶜ) (fun A => Aᶜ) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hA
    simp only [family, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    have := card_compl_inter_low A
    exact ⟨card_compl_of_card hA.1, by omega⟩
  · intro A hA
    simp only [family, mem_coe, mem_filter, mem_powersetCard, subset_univ,
      true_and] at hA
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    have := card_compl_inter_low A
    exact ⟨card_compl_of_card hA.1, by omega, by omega⟩
  · intro A _
    simp
  · intro A _
    simp

/-- The sets with `c(A) = n`: there are `C(2n, n)²` of them. -/
lemma card_middle (n : ℕ) :
    ((powersetCard (2 * n) univ).filter fun A : Finset (Fin (4 * n)) =>
        ¬ n + 1 ≤ (A ∩ low n).card ∧ (A ∩ low n).card = n).card = (2 * n).choose n ^ 2 := by
  have hprod : (powersetCard n (low n) ×ˢ powersetCard n (low n)ᶜ).card =
      (2 * n).choose n ^ 2 := by
    rw [card_product, card_powersetCard, card_powersetCard, card_low, card_compl_low, sq]
  rw [← hprod]
  refine card_nbij' (fun A => (A ∩ low n, A \ low n)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hA
    simp only [mem_coe, mem_product, mem_powersetCard]
    have h := card_sdiff_add_card_inter A (low n)
    refine ⟨⟨inter_subset_right, hA.2.2⟩, ?_, by omega⟩
    intro x hx
    simp only [mem_sdiff] at hx
    simpa using hx.2
  · rintro ⟨X, Y⟩ h
    simp only [mem_coe, mem_product, mem_powersetCard] at h
    obtain ⟨⟨hXL, hX⟩, hYL, hY⟩ := h
    have hdisj : Disjoint X Y := by
      rw [disjoint_left]
      intro x hx hy
      have := hYL hy
      simp only [mem_compl] at this
      exact this (hXL hx)
    have hXY : (X ∪ Y) ∩ low n = X := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hl⟩
        · exact hx
        · exact absurd hl (by simpa using hYL hx)
      · intro hx
        exact ⟨Or.inl hx, hXL hx⟩
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [hXY, card_union_of_disjoint hdisj, hX, hY]
    omega
  · intro A _
    simp only
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨X, Y⟩ h
    simp only [mem_coe, mem_product, mem_powersetCard] at h
    obtain ⟨⟨hXL, -⟩, hYL, -⟩ := h
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hl⟩
        · exact hx
        · exact absurd hl (by simpa using hYL hx)
      · intro hx
        exact ⟨Or.inl hx, hXL hx⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hl⟩
        · exact absurd (hXL hx) hl
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, by simpa using hYL hx⟩

/-- All `2n`-sets split into the family, its complements and the middle layer. -/
lemma two_mul_card_family_add (n : ℕ) :
    2 * (family n).card + (2 * n).choose n ^ 2 = (4 * n).choose (2 * n) := by
  have hS : (powersetCard (2 * n) (univ : Finset (Fin (4 * n)))).card = (4 * n).choose (2 * n) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have h1 := card_filter_add_card_filter_not
    (s := powersetCard (2 * n) (univ : Finset (Fin (4 * n))))
    (fun A => n + 1 ≤ (A ∩ low n).card)
  have h2 := card_filter_add_card_filter_not
    (s := (powersetCard (2 * n) (univ : Finset (Fin (4 * n)))).filter
      fun A => ¬ n + 1 ≤ (A ∩ low n).card)
    (fun A => (A ∩ low n).card = n)
  rw [filter_filter, filter_filter] at h2
  rw [card_middle, card_low_eq] at h2
  rw [← hS, ← h1, ← h2]
  simp only [family]
  omega

lemma card_family (n : ℕ) :
    (family n).card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  have := two_mul_card_family_add n
  omega

/-- FC's `erdos_83.variants.extremal`. -/
theorem extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 :=
  ⟨family n, fun _ hA => (mem_family.1 hA).1, fun _ hA _ hB => two_le_card_inter hA hB,
    card_family n⟩

theorem erdos_83_variants_extremal : type_of% @_root_.Erdos83.erdos_83.variants.extremal :=
  extremal

end ErdosSwarm.Erdos83
