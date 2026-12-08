import ErdosSwarm.Erdos329
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sparse prefixes of Sidon sets

Every positive difference between two points in a block of length L lies below L.
The Sidon property makes these differences distinct across all blocks. A square-sum
estimate on prefixes of 1, 4, 16, … blocks then forces a sparse prefix among
the powers of four from 4^m to 4^(2m). This is a finite form of the logarithmic
liminf bound attributed to Erdős in Formal Conjectures #1191, which cites
Halberstam and Roth, *Sequences*, vol. I (1966).
-/

namespace ErdosSwarm.Erdos39

open Finset
open scoped Classical

private noncomputable def points (A : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (· ∈ A)

private lemma mem_points {A : Set ℕ} {a b x : ℕ} :
    x ∈ points A a b ↔ a < x ∧ x ≤ b ∧ x ∈ A := by
  simp [points, and_assoc]

private lemma card_points (A : Set ℕ) (a b : ℕ) :
    (points A a b).card = (A ∩ Set.Ioc a b).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_points, and_assoc, and_left_comm, and_comm]

private lemma card_prefix (A : Set ℕ) (b : ℕ) :
    (points A 0 b).card = (A ∩ Set.Icc 1 b).ncard := by
  rw [card_points]
  rfl

private lemma sum_block_cards (A : Set ℕ) (L q : ℕ) :
    ∑ i ∈ range q, (points A (i * L) ((i + 1) * L)).card = (points A 0 (q * L)).card := by
  induction q with
  | zero => simp [points]
  | succ q ih =>
    have hdisj : Disjoint (points A 0 (q * L)) (points A (q * L) ((q + 1) * L)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_points.mp hx').1.not_ge (mem_points.mp hx).2.1
    rw [sum_range_succ, ih, ← card_union_of_disjoint hdisj]
    congr 1
    ext x
    have hle : q * L ≤ (q + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ q)
    simp only [mem_union, mem_points]
    constructor
    · rintro (⟨hx₀, hx, hxA⟩ | ⟨hx₀, hx, hxA⟩)
      · exact ⟨hx₀, hx.trans hle, hxA⟩
      · exact ⟨Nat.zero_lt_of_lt hx₀, hx, hxA⟩
    · rintro ⟨hx₀, hx, hxA⟩
      rcases le_or_gt x (q * L) with hxq | hxq
      · exact Or.inl ⟨hx₀, hxq, hxA⟩
      · exact Or.inr ⟨hxq, hx, hxA⟩

/-- The sum of the squared block counts is at most the total number of points
plus twice the number of possible positive differences within a block. -/
theorem sum_sq_block_counts_le (A : Set ℕ) (hA : IsSidon A) (L q : ℕ) :
    ∑ i ∈ range q, (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard ^ 2 ≤
      2 * (L - 1) + (A ∩ Set.Icc 1 (q * L)).ncard := by
  let B i := points A (i * L) ((i + 1) * L)
  let pairs i := ((B i) ×ˢ (B i)).filter (fun p => p.1 < p.2)
  have hpairs {i x y : ℕ} : (x, y) ∈ pairs i ↔ x ∈ B i ∧ y ∈ B i ∧ x < y := by
    simp [pairs, and_assoc]
  have hprefix : IsSidon (points A 0 (q * L) : Set ℕ) :=
    Set.IsSidon.subset hA fun _ hx => (mem_points.mp hx).2.2
  have hsub {i : ℕ} (hi : i ∈ range q) : B i ⊆ points A 0 (q * L) := by
    intro x hx
    obtain ⟨hx₀, hx₁, hxA⟩ := mem_points.mp hx
    exact mem_points.mpr ⟨Nat.zero_lt_of_lt hx₀,
      hx₁.trans (Nat.mul_le_mul_right L (mem_range.mp hi)), hxA⟩
  have hunique {i j x : ℕ} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    obtain ⟨h₁, h₂, -⟩ := mem_points.mp hi
    obtain ⟨h₃, h₄, -⟩ := mem_points.mp hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((h₃.trans_le h₂).not_ge (Nat.mul_le_mul_right L hij))
    · exact hij
    · exact False.elim ((h₁.trans_le h₄).not_ge (Nat.mul_le_mul_right L hij))
  have hgap : ((range q).sigma pairs).card ≤ (Ico 1 L).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ × ℕ => p.2.2 - p.2.1)
    · rintro ⟨i, x, y⟩ h
      obtain ⟨hx, hy, hxy⟩ := hpairs.mp (mem_sigma.mp h).2
      have hx₀ := (mem_points.mp hx).1
      have hy₁ := (mem_points.mp hy).2.1
      rw [Nat.add_mul, Nat.one_mul] at hy₁
      exact mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨i, x, y⟩ h ⟨j, u, v⟩ h' heq
      obtain ⟨hi, hp⟩ := mem_sigma.mp h
      obtain ⟨hj, hp'⟩ := mem_sigma.mp h'
      obtain ⟨hx, hy, hxy⟩ := hpairs.mp hp
      obtain ⟨hu, hv, huv⟩ := hpairs.mp hp'
      obtain ⟨rfl, rfl⟩ := Finset.IsSidon.eq_of_tsub hprefix (hsub hi hy) (hsub hi hx)
        (hsub hj hv) (hsub hj hu) hxy huv heq
      obtain rfl := hunique hx hu
      rfl
  have hchoose : ∑ i ∈ range q, (B i).card.choose 2 ≤ L - 1 := by
    simpa only [card_sigma, pairs, card_product_filter_lt, Nat.card_Ico] using hgap
  have hsq (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
    have hr : (k : ℚ) ^ 2 = 2 * (k.choose 2 : ℚ) + k := by
      rw [Nat.cast_choose_two]
      ring
    exact_mod_cast hr
  calc
    _ = ∑ i ∈ range q, (2 * (B i).card.choose 2 + (B i).card) := by
      apply sum_congr rfl
      intro i _
      rw [← card_points]
      exact hsq _
    _ = 2 * (∑ i ∈ range q, (B i).card.choose 2) + (points A 0 (q * L)).card := by
      rw [sum_add_distrib, ← mul_sum, ← sum_block_cards]
    _ ≤ _ := by rw [card_prefix]; omega

/-- For an array of block counts, the squared prefix sums at the powers of four,
each divided by its prefix length, are controlled by the squared block counts. -/
private lemma sum_sq_four_adic_prefixes_le (b : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (∑ i ∈ range (4 ^ j), b i) ^ 2 / (4 : ℝ) ^ j ≤
      4 * ∑ i ∈ range (4 ^ m), b i ^ 2 := by
  let P j := ∑ i ∈ range (4 ^ j), b i
  let T j := P j ^ 2 / (4 : ℝ) ^ j
  let E j := ∑ i ∈ range (4 ^ j), b i ^ 2
  -- Carry one extra copy of the final term, so the estimate telescopes.
  have bound (k : ℕ) : (∑ j ∈ range k, T j) + 2 * T k ≤ 4 * E k := by
    induction k with
    | zero =>
      simp [T, P, E]
      nlinarith [sq_nonneg (b 0)]
    | succ k ih =>
      let S := Ico (4 ^ k) (4 ^ (k + 1))
      let s := ∑ i ∈ S, b i
      let e := ∑ i ∈ S, b i ^ 2
      have hle : 4 ^ k ≤ (4 : ℕ) ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      have hp : P (k + 1) = P k + s := (sum_range_add_sum_Ico b hle).symm
      have he : E (k + 1) = E k + e := (sum_range_add_sum_Ico (fun i => b i ^ 2) hle).symm
      have hcard : (S.card : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
        exact_mod_cast (show S.card ≤ 4 ^ (k + 1) by
          simp only [S, Nat.card_Ico]
          exact Nat.sub_le ..)
      have hcs : s ^ 2 ≤ (4 : ℝ) ^ (k + 1) * e :=
        (sq_sum_le_card_mul_sum_sq (s := S) (f := b)).trans
          (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun i _ => sq_nonneg (b i)))
      have hstep : 2 * T (k + 1) ≤ T k + 4 * e := by
        dsimp only [T]
        rw [hp, pow_succ (4 : ℝ)]
        rw [pow_succ (4 : ℝ) k] at hcs
        have hw : 0 < (4 : ℝ) ^ k := by positivity
        field_simp
        nlinarith [sq_nonneg (P k - s)]
      rw [sum_range_succ, he]
      linarith
  have hm := bound m
  have hnonneg : 0 ≤ T m := div_nonneg (sq_nonneg _) (by positivity)
  change ∑ j ∈ range (m + 1), T j ≤ 4 * E m
  rw [sum_range_succ]
  linarith

/-- Between the powers 4^m and 4^(2m), every Sidon set has a prefix whose
squared count divided by its length is at most 16/(m+1). -/
theorem exists_sparse_pow_four_prefix (A : Set ℕ) (hA : IsSidon A) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (A ∩ Set.Icc 1 (4 ^ (m + j))).ncard ^ 2 ≤ 16 * 4 ^ (m + j) := by
  let L := 4 ^ m
  let b i := (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard
  let F := points A 0 (L * L)
  have hF : IsSidon (F : Set ℕ) := Set.IsSidon.subset hA fun _ hx => (mem_points.mp hx).2.2
  have hsq := Erdos329.sidon_card_sq hF (fun x hx => Finset.mem_Icc.mpr
    ⟨(mem_points.mp hx).1, (mem_points.mp hx).2.1⟩)
  have hcount : F.card ≤ 2 * L := by
    by_contra! h
    nlinarith [Nat.mul_self_lt_mul_self h]
  have henergy : ∑ i ∈ range L, b i ^ 2 ≤ 4 * L := by
    have h := sum_sq_block_counts_le A hA L L
    rw [← card_prefix] at h
    change ∑ i ∈ range L, b i ^ 2 ≤ 2 * (L - 1) + F.card at h
    omega
  have henergyR : ∑ i ∈ range L, (b i : ℝ) ^ 2 ≤ 4 * (L : ℝ) := by exact_mod_cast henergy
  let T j := (∑ i ∈ range (4 ^ j), (b i : ℝ)) ^ 2 / (4 : ℝ) ^ j
  have hsum : ∑ j ∈ range (m + 1), T j ≤ 16 * (L : ℝ) := by
    have h := sum_sq_four_adic_prefixes_le (fun i => (b i : ℝ)) m
    change ∑ j ∈ range (m + 1), T j ≤ 4 * ∑ i ∈ range L, (b i : ℝ) ^ 2 at h
    linarith
  obtain ⟨j, hj, hmin⟩ :=
    exists_min_image (range (m + 1)) T ⟨0, mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hjbound : (m + 1 : ℝ) * T j ≤ 16 * (L : ℝ) := calc
    _ = ∑ _i ∈ range (m + 1), T j := by simp
    _ ≤ ∑ i ∈ range (m + 1), T i := sum_le_sum hmin
    _ ≤ _ := hsum
  have hprefix : ∑ i ∈ range (4 ^ j), b i = (A ∩ Set.Icc 1 (4 ^ (m + j))).ncard := by
    simp_rw [b, ← card_points]
    rw [sum_block_cards, card_prefix, pow_add, Nat.mul_comm (4 ^ j)]
  have hprefixR : ∑ i ∈ range (4 ^ j), (b i : ℝ) =
      ((A ∩ Set.Icc 1 (4 ^ (m + j))).ncard : ℝ) := by exact_mod_cast hprefix
  dsimp only [T] at hjbound
  rw [hprefixR, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hjbound
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), ?_⟩
  have hright : 16 * (L : ℝ) * (4 : ℝ) ^ j = 16 * (4 : ℝ) ^ (m + j) := by
    dsimp [L]
    push_cast
    rw [pow_add, mul_assoc]
  exact_mod_cast hjbound.trans_eq hright

end ErdosSwarm.Erdos39
