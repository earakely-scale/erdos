import ErdosSwarm.Erdos530Gap.Interval
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sparse four-adic prefixes from short differences

In blocks of length L the smaller endpoint and the positive gap specify an increasing
pair, including its block. Thus the sum of the squared block counts is bounded by the
prefix count plus twice the total number of starts of gaps below L. The four-adic
prefix estimate for Erdős #39 converts this into a sparse prefix for Erdős #28.
-/

namespace ErdosSwarm.Erdos39

open Finset
open Erdos530Gap (differenceStarts)

private lemma sum_card_blocks (S : Finset ℕ) (L q : ℕ) :
    ∑ i ∈ range q, (S ∩ Ioc (i * L) ((i + 1) * L)).card = (S ∩ Icc 1 (q * L)).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hdisj : Disjoint (S ∩ Icc 1 (q * L)) (S ∩ Ioc (q * L) ((q + 1) * L)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact (mem_Ioc.mp (mem_inter.mp hy).2).1.not_ge (mem_Icc.mp (mem_inter.mp hx).2).2
    rw [sum_range_succ, ih, ← card_union_of_disjoint hdisj]
    congr 1
    ext x
    have hle : q * L ≤ (q + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ q)
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioc]
    grind

/-- Within-block pairs with the same positive gap have distinct starting points. -/
private lemma sum_choose_blocks_le (S : Finset ℕ) (L q : ℕ) :
    ∑ i ∈ range q, (S ∩ Ioc (i * L) ((i + 1) * L)).card.choose 2 ≤
      ∑ d ∈ Ico 1 L, (differenceStarts S d).card := by
  let B i := S ∩ Ioc (i * L) ((i + 1) * L)
  let pairs i := (B i ×ˢ B i).filter fun p => p.1 < p.2
  have hpairs {i x y : ℕ} : (x, y) ∈ pairs i ↔ x ∈ B i ∧ y ∈ B i ∧ x < y := by
    simp [pairs, and_assoc]
  have hgap : ((range q).sigma pairs).card ≤ ((Ico 1 L).sigma (differenceStarts S)).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ × ℕ => (⟨p.2.2 - p.2.1, p.2.1⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨i, x, y⟩ h
      obtain ⟨hx, hy, hxy⟩ := hpairs.mp (mem_sigma.mp h).2
      obtain ⟨hxS, hxB⟩ := mem_inter.mp hx
      obtain ⟨hyS, hyB⟩ := mem_inter.mp hy
      have hx₀ := (mem_Ioc.mp hxB).1
      have hy₁ := (mem_Ioc.mp hyB).2
      rw [Nat.add_mul, Nat.one_mul] at hy₁
      exact mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        mem_filter.mpr ⟨hxS, by simpa only [Nat.add_sub_of_le hxy.le] using hyS⟩⟩
    · rintro ⟨i, x, y⟩ h ⟨j, u, v⟩ h' heq
      obtain ⟨hx, _, hxy⟩ := hpairs.mp (mem_sigma.mp h).2
      obtain ⟨hu, _, huv⟩ := hpairs.mp (mem_sigma.mp h').2
      have hgaps : y - x = v - u := congrArg Sigma.fst heq
      have hstarts : x = u := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) heq
      subst u
      obtain rfl : y = v := by omega
      obtain ⟨hix, hxi⟩ := mem_Ioc.mp (mem_inter.mp hx).2
      obtain ⟨hjx, hxj⟩ := mem_Ioc.mp (mem_inter.mp hu).2
      obtain rfl : i = j := by
        rcases lt_trichotomy i j with hij | hij | hji
        · exact False.elim ((hjx.trans_le hxi).not_ge (Nat.mul_le_mul_right L hij))
        · exact hij
        · exact False.elim ((hix.trans_le hxj).not_ge (Nat.mul_le_mul_right L hji))
      rfl
  simpa only [card_sigma, pairs, card_product_filter_lt, B] using hgap

private lemma sq_eq_twice_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- The squared block counts are bounded by the number of points in the blocks
plus twice the total number of starts of positive differences shorter than a block. -/
theorem sum_sq_block_counts_le_differenceStarts (S : Finset ℕ) (L q : ℕ) :
    ∑ i ∈ range q, (S ∩ Ioc (i * L) ((i + 1) * L)).card ^ 2 ≤
      (S ∩ Icc 1 (q * L)).card + 2 * ∑ d ∈ Ico 1 L, (differenceStarts S d).card := by
  simp_rw [sq_eq_twice_choose_add]
  rw [sum_add_distrib, ← mul_sum, sum_card_blocks, add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (sum_choose_blocks_le S L q)) _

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

/-- The squared counts in strict prefixes of lengths `L, 4L, …, 4^m L`, weighted
by the reciprocal number of blocks, are controlled by all gaps shorter than `L`. -/
theorem sum_sq_four_adic_counts_le_differenceStarts (S : Finset ℕ) (L m : ℕ) :
    ∑ j ∈ range (m + 1), ((S ∩ range (4 ^ j * L)).card : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      4 * ((S.card + 2 * ∑ d ∈ Ico 1 L, (differenceStarts S d).card : ℕ) : ℝ) := by
  -- Translating by one takes [0,n) to [1,n] and preserves every difference.
  let T := S.image Nat.succ
  have shiftedCount (n : ℕ) : (T ∩ Icc 1 n).card = (S ∩ range n).card := by
    have h : T ∩ Icc 1 n = (S ∩ range n).image Nat.succ := by
      ext x
      cases x <;> simp [T, mem_image]
    rw [h, card_image_of_injective _ Nat.succ_injective]
  have gap (d : ℕ) : (differenceStarts T d).card = (differenceStarts S d).card := by
    have h : differenceStarts T d = (differenceStarts S d).image Nat.succ := by
      ext x
      cases x <;> simp [T, differenceStarts, mem_image, Nat.succ_add]
    rw [h, card_image_of_injective _ Nat.succ_injective]
  let b i := (T ∩ Ioc (i * L) ((i + 1) * L)).card
  have counts (j : ℕ) :
      ((S ∩ range (4 ^ j * L)).card : ℝ) = ∑ i ∈ range (4 ^ j), (b i : ℝ) := by
    rw [← shiftedCount, ← sum_card_blocks T L]
    push_cast
    rfl
  have blocks := sum_sq_block_counts_le_differenceStarts T L (4 ^ m)
  simp_rw [gap] at blocks
  have total : (T ∩ Icc 1 (4 ^ m * L)).card ≤ S.card := by
    rw [shiftedCount]
    exact card_le_card inter_subset_left
  have energy : ∑ i ∈ range (4 ^ m), b i ^ 2 ≤
      S.card + 2 * ∑ d ∈ Ico 1 L, (differenceStarts S d).card :=
    blocks.trans (Nat.add_le_add_right total _)
  simp_rw [counts]
  apply (sum_sq_four_adic_prefixes_le (fun i => (b i : ℝ)) m).trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast energy) (by norm_num)

/-- The normalized squared counts over all four-adic prefixes are controlled by
the starts of short differences. The interval starts at one and includes its right endpoint. -/
theorem sum_sq_pow_four_prefixes_le_difference_sum (S : Finset ℕ) (m : ℕ) :
    ∑ j ∈ range (m + 1), ((S ∩ Icc 1 (4 ^ (m + j))).card : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      4 * ((4 ^ m + 3 * ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts S d).card : ℕ) : ℝ) := by
  let L := 4 ^ m
  let b i := (S ∩ Ioc (i * L) ((i + 1) * L)).card
  let D := ∑ d ∈ Ico 1 L, (differenceStarts S d).card
  have hchoose : ∑ i ∈ range L, (b i).choose 2 ≤ D := sum_choose_blocks_le S L L
  -- Each nonempty block with k points supplies at least k−1 pairs.
  have hpoints : (S ∩ Icc 1 (L * L)).card ≤ L + D := calc
    _ = ∑ i ∈ range L, b i := (sum_card_blocks S L L).symm
    _ ≤ ∑ i ∈ range L, (1 + (b i).choose 2) := by
      apply sum_le_sum
      intro i _
      cases b i with
      | zero => decide
      | succ k => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left hchoose L
  have henergy : ∑ i ∈ range L, b i ^ 2 ≤ L + 3 * D := calc
    _ ≤ (S ∩ Icc 1 (L * L)).card + 2 * D := sum_sq_block_counts_le_differenceStarts S L L
    _ ≤ _ := by omega
  have henergyR : ∑ i ∈ range L, (b i : ℝ) ^ 2 ≤ ((L + 3 * D : ℕ) : ℝ) := by
    exact_mod_cast henergy
  have counts (j : ℕ) :
      ((S ∩ Icc 1 (4 ^ (m + j))).card : ℝ) = ∑ i ∈ range (4 ^ j), (b i : ℝ) := by
    have h : ∑ i ∈ range (4 ^ j), b i = (S ∩ Icc 1 (4 ^ (m + j))).card := by
      rw [sum_card_blocks S L, pow_add, Nat.mul_comm (4 ^ j)]
    exact_mod_cast h.symm
  simp_rw [counts]
  exact (sum_sq_four_adic_prefixes_le (fun i => (b i : ℝ)) m).trans
    (mul_le_mul_of_nonneg_left henergyR (by norm_num))

/-- A minimum of the normalized squares attains at most their average
on the nonempty range of scales from zero to `m`. -/
theorem exists_pow_four_scale_of_sum_sq_le (p : ℕ → ℕ) {m B : ℕ}
    (h : ∑ j ∈ range (m + 1), (p j : ℝ) ^ 2 / (4 : ℝ) ^ j ≤ B) :
    ∃ j ≤ m, (m + 1) * (p j) ^ 2 ≤ B * 4 ^ j := by
  let T j := (p j : ℝ) ^ 2 / (4 : ℝ) ^ j
  obtain ⟨j, hj, hmin⟩ :=
    exists_min_image (range (m + 1)) T ⟨0, mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hjbound : ((m : ℝ) + 1) * T j ≤ B := calc
    _ = ∑ _i ∈ range (m + 1), T j := by simp
    _ ≤ ∑ i ∈ range (m + 1), T i := sum_le_sum hmin
    _ ≤ _ := h
  dsimp only [T] at hjbound
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hjbound
  exact ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), by exact_mod_cast hjbound⟩

/-- A bound in terms of the total number of short-difference starts.
Only positive gaps below the block length contribute. -/
theorem exists_sparse_pow_four_prefix_of_difference_sum (S : Finset ℕ) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (S ∩ Icc 1 (4 ^ (m + j))).card ^ 2 ≤
      4 * (4 ^ m + 3 * ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts S d).card) * 4 ^ j := by
  apply exists_pow_four_scale_of_sum_sq_le (fun j => (S ∩ Icc 1 (4 ^ (m + j))).card)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_sq_pow_four_prefixes_le_difference_sum S m

/-- If each positive difference below 4^m has at most g starts in S, one of
the prefixes of lengths 4^m through 4^(2m) has squared count at most
4(3g+1) times its length divided by m+1. -/
theorem exists_sparse_pow_four_prefix_of_bounded_differences (S : Finset ℕ) (g m : ℕ)
    (h : ∀ d, 1 ≤ d → d < 4 ^ m → (differenceStarts S d).card ≤ g) :
    ∃ j ≤ m, (m + 1) * (S ∩ Icc 1 (4 ^ (m + j))).card ^ 2 ≤
      4 * (3 * g + 1) * 4 ^ (m + j) := by
  have htotal : ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts S d).card ≤ 4 ^ m * g := calc
    _ ≤ ∑ _d ∈ Ico 1 (4 ^ m), g := sum_le_sum fun d hd =>
      h d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
    _ ≤ _ := by simpa using Nat.mul_le_mul_right g (Nat.sub_le (4 ^ m) 1)
  obtain ⟨j, hj, hprefix⟩ := exists_sparse_pow_four_prefix_of_difference_sum S m
  refine ⟨j, hj, hprefix.trans ?_⟩
  calc
    _ ≤ 4 * (4 ^ m + 3 * (4 ^ m * g)) * 4 ^ j := by gcongr
    _ = _ := by rw [pow_add]; ring

end ErdosSwarm.Erdos39
