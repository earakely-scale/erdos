import ErdosSwarm.Erdos28ExplicitDigitWindows

/-!
# Exact prefix totals for digit blocks (Erdős Problem 28)

Let `B_k = digitBlock q D k` be the numbers written with `k` digits from `D ⊆ range q`.
`digitPrefixTotal q D k` adds the ordered representation counts of `B_k` over the targets
below `q^k`. Equivalently, it counts the ordered pairs from `B_k` whose sum is below `q^k`
(`digitPrefixTotal_eq_card`).

Split each summand at its most significant digit, `x = d * q^k + a` with `d ∈ D` and
`a ∈ B_k` (`mem_digitBlock_succ_iff`). Fix a pair of top digits `(d, e)`. If `d + e < q - 1`,
then every pair of lower parts stays below `q^(k+1)`. If `d + e = q - 1`, exactly the lower
pairs with sum below `q^k` do. If `d + e ≥ q`, no lower pair does. With `h = |D|`, `u` the
number of ordered digit pairs with sum below `q - 1` and `v` the number with sum exactly
`q - 1`, this gives

  `T(0) = 1`,  `T(k+1) = u * (h^2)^k + v * T(k)`,

for every alphabet, the empty one included. For `digits19` and `digits71`, `(h, u, v)` is
`(7, 39, 4)` and `(16, 205, 2)`, so `15 * T₁₉(k) = 13 * 49^k + 2 * 4^k` and
`254 * T₇₁(k) = 205 * 256^k + 49 * 2^k`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- `T(k)`: the ordered representation counts of the `k`-digit block, summed over the
targets below `q^k`. -/
noncomputable def digitPrefixTotal (q : ℕ) (D : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ n ∈ range (q ^ k), sumRep (digitBlock q D k : Set ℕ) n

/-- `u`: the ordered digit pairs whose ordinary sum is below `q - 1`. -/
def digitLowPairs (q : ℕ) (D : Finset ℕ) : ℕ :=
  ((D ×ˢ D).filter fun p => p.1 + p.2 < q - 1).card

/-- `v`: the ordered digit pairs whose ordinary sum is exactly `q - 1`. -/
def digitEdgePairs (q : ℕ) (D : Finset ℕ) : ℕ :=
  ((D ×ˢ D).filter fun p => p.1 + p.2 = q - 1).card

/-- Summing representation counts over the targets below `N` counts the ordered pairs
whose sum is below `N`. -/
theorem sum_range_sumRep_eq_card (B : Finset ℕ) (N : ℕ) :
    ∑ n ∈ range N, sumRep (B : Set ℕ) n =
      ((B ×ˢ B).filter fun p => p.1 + p.2 < N).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) (t := range N)
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2)]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  rw [sumRep_def]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_antidiagonal, mem_product, mem_coe]
  constructor
  · rintro ⟨rfl, ha, hb⟩
    exact ⟨⟨⟨ha, hb⟩, hn'⟩, rfl⟩
  · rintro ⟨⟨⟨ha, hb⟩, -⟩, rfl⟩
    exact ⟨rfl, ha, hb⟩

/-- `T(k)` counts the ordered pairs of `k`-digit numbers whose sum is below `q^k`. -/
theorem digitPrefixTotal_eq_card (q : ℕ) (D : Finset ℕ) (k : ℕ) :
    digitPrefixTotal q D k =
      ((digitBlock q D k ×ˢ digitBlock q D k).filter fun p => p.1 + p.2 < q ^ k).card :=
  sum_range_sumRep_eq_card _ _

/-- The digit block read from the most significant digit:
`B_(k+1) = {d * q^k + a | d ∈ D, a ∈ B_k}`. -/
theorem mem_digitBlock_succ_iff {q : ℕ} {D : Finset ℕ} {k x : ℕ} :
    x ∈ digitBlock q D (k + 1) ↔ ∃ d ∈ D, ∃ a ∈ digitBlock q D k, d * q ^ k + a = x := by
  induction k generalizing x with
  | zero => simp [digitBlock]
  | succ k ih =>
    change x ∈ image₂ (fun a d => q * a + d) (digitBlock q D (k + 1)) D ↔ _
    rw [mem_image₂]
    constructor
    · rintro ⟨b, hb, e, he, rfl⟩
      obtain ⟨d, hd, a, ha, rfl⟩ := ih.mp hb
      exact ⟨d, hd, q * a + e, mem_image₂_of_mem ha he, by ring⟩
    · rintro ⟨d, hd, b, hb, rfl⟩
      obtain ⟨a, ha, e, he, rfl⟩ := mem_image₂.mp hb
      exact ⟨d * q ^ k + a, ih.mpr ⟨d, hd, a, ha, rfl⟩, e, he, by ring⟩

/-- A block of `k` digits from `D ⊆ range q` has exactly `|D|^k` elements. -/
theorem card_digitBlock {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    (digitBlock q D k).card = D.card ^ k := by
  induction k with
  | zero => simp [digitBlock]
  | succ k ih =>
    have himg : digitBlock q D (k + 1) =
        (D ×ˢ digitBlock q D k).image fun p => p.1 * q ^ k + p.2 := by
      ext x
      simp only [mem_digitBlock_succ_iff, mem_image, mem_product, Prod.exists]
      constructor
      · rintro ⟨d, hd, a, ha, rfl⟩
        exact ⟨d, a, ⟨hd, ha⟩, rfl⟩
      · rintro ⟨d, a, ⟨hd, ha⟩, rfl⟩
        exact ⟨d, hd, a, ha, rfl⟩
    rw [himg, card_image_of_injOn, card_product, ih, pow_succ']
    rintro ⟨d, a⟩ h ⟨d', a'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe] at h h' heq
    have ha := mem_range.mp (digitBlock_subset_range hD k h.2)
    have ha' := mem_range.mp (digitBlock_subset_range hD k h'.2)
    have hQ : 0 < q ^ k := by omega
    have hdiv := congrArg (· / q ^ k) heq
    have hmod := congrArg (· % q ^ k) heq
    rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt ha, zero_add, add_comm,
      Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt ha', zero_add] at hdiv
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha'] at hmod
    rw [hdiv, hmod]

private theorem top_digit {Q d a : ℕ} (ha : a < Q) :
    (d * Q + a) / Q = d ∧ (d * Q + a) % Q = a := by
  have hQ : 0 < Q := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt ha, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- The top-digit recurrence `T(k+1) = u * (h^2)^k + v * T(k)`, for every alphabet
`D ⊆ range q` (the empty one included). -/
theorem digitPrefixTotal_succ {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    digitPrefixTotal q D (k + 1) =
      digitLowPairs q D * (D.card ^ 2) ^ k + digitEdgePairs q D * digitPrefixTotal q D k := by
  classical
  have hBlt : ∀ a ∈ digitBlock q D k, a < q ^ k :=
    fun a ha => mem_range.mp (digitBlock_subset_range hD k ha)
  -- Transport the pairs of `B_(k+1)` to (pair of top digits, pair of lower parts).
  have hA : digitPrefixTotal q D (k + 1) =
      (((D ×ˢ D) ×ˢ (digitBlock q D k ×ˢ digitBlock q D k)).filter
        fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          (z.1.1 + z.1.2) * q ^ k + (z.2.1 + z.2.2) < q * q ^ k).card := by
    rw [digitPrefixTotal_eq_card, pow_succ']
    symm
    refine card_nbij' (fun z => (z.1.1 * q ^ k + z.2.1, z.1.2 * q ^ k + z.2.2))
      (fun p => ((p.1 / q ^ k, p.2 / q ^ k), (p.1 % q ^ k, p.2 % q ^ k))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨d, e⟩, ⟨a, b⟩⟩ hz
      simp only [mem_coe, mem_filter, mem_product] at hz ⊢
      obtain ⟨⟨⟨hd, he⟩, ha, hb⟩, hlt⟩ := hz
      refine ⟨⟨mem_digitBlock_succ_iff.mpr ⟨d, hd, a, ha, rfl⟩,
        mem_digitBlock_succ_iff.mpr ⟨e, he, b, hb, rfl⟩⟩, ?_⟩
      rw [add_mul] at hlt
      omega
    · rintro ⟨x, y⟩ hp
      simp only [mem_coe, mem_filter, mem_product] at hp ⊢
      obtain ⟨⟨hx, hy⟩, hlt⟩ := hp
      obtain ⟨d, hd, a, ha, rfl⟩ := mem_digitBlock_succ_iff.mp hx
      obtain ⟨e, he, b, hb, rfl⟩ := mem_digitBlock_succ_iff.mp hy
      obtain ⟨hda, hma⟩ := top_digit (d := d) (hBlt a ha)
      obtain ⟨hdb, hmb⟩ := top_digit (d := e) (hBlt b hb)
      rw [hda, hma, hdb, hmb, add_mul]
      exact ⟨⟨⟨hd, he⟩, ha, hb⟩, by omega⟩
    · rintro ⟨⟨d, e⟩, ⟨a, b⟩⟩ hz
      simp only [mem_coe, mem_filter, mem_product] at hz
      obtain ⟨⟨⟨-, -⟩, ha, hb⟩, -⟩ := hz
      obtain ⟨hda, hma⟩ := top_digit (d := d) (hBlt a ha)
      obtain ⟨hdb, hmb⟩ := top_digit (d := e) (hBlt b hb)
      simp only [hda, hma, hdb, hmb]
    · rintro ⟨x, y⟩ -
      simp only [Nat.div_add_mod']
  -- Count the lower pairs for each pair of top digits.
  have hfib : ∀ d ∈ D ×ˢ D,
      ((digitBlock q D k ×ˢ digitBlock q D k).filter
        fun p => (d.1 + d.2) * q ^ k + (p.1 + p.2) < q * q ^ k).card =
      (if d.1 + d.2 < q - 1 then 1 else 0) * (D.card ^ 2) ^ k +
        (if d.1 + d.2 = q - 1 then 1 else 0) * digitPrefixTotal q D k := by
    rintro ⟨d, e⟩ hde
    obtain ⟨hd, he⟩ := mem_product.mp hde
    have hd' := mem_range.mp (hD hd)
    have he' := mem_range.mp (hD he)
    simp only
    rcases lt_trichotomy (d + e) (q - 1) with hlt | heq | hgt
    · rw [if_pos hlt, if_neg (by omega), filter_true_of_mem, card_product,
        card_digitBlock hD]
      · ring
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        have ha' := hBlt a ha
        have hb' := hBlt b hb
        have h2 := Nat.mul_le_mul_right (q ^ k) (show d + e + 2 ≤ q by omega)
        rw [add_mul] at h2
        simp only
        omega
    · rw [if_neg (by omega), if_pos heq, digitPrefixTotal_eq_card, heq]
      simp only [zero_mul, one_mul, zero_add]
      congr 1
      refine filter_congr fun p _ => ?_
      have hq : (q - 1) * q ^ k + q ^ k = q * q ^ k := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    · rw [if_neg (by omega), if_neg (by omega), filter_false_of_mem]
      · simp
      · rintro ⟨a, b⟩ -
        have h2 := Nat.mul_le_mul_right (q ^ k) (show q ≤ d + e by omega)
        simp only
        omega
  rw [hA, card_filter, sum_product]
  rw [sum_congr rfl fun d hd => (card_filter _ _).symm.trans (hfib d hd)]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← card_filter, ← card_filter]
  rfl

/-- `T(0) = 1` for every radix and alphabet: the empty block `{0}` represents `0` once. -/
theorem digitPrefixTotal_zero (q : ℕ) (D : Finset ℕ) : digitPrefixTotal q D 0 = 1 := by
  rw [digitPrefixTotal_eq_card]
  simp [digitBlock, filter_singleton]

/-- With no digits, every block past length zero is empty, so `T(k+1) = 0`. -/
theorem digitPrefixTotal_empty_succ (q k : ℕ) : digitPrefixTotal q ∅ (k + 1) = 0 := by
  rw [digitPrefixTotal_succ (empty_subset _)]
  simp [digitLowPairs, digitEdgePairs]

theorem digits19_card : digits19.card = 7 := by decide

theorem digits19_lowPairs : digitLowPairs 19 digits19 = 39 := by decide +kernel

theorem digits19_edgePairs : digitEdgePairs 19 digits19 = 4 := by decide +kernel

theorem digits71_card : digits71.card = 16 := by decide

theorem digits71_lowPairs : digitLowPairs 71 digits71 = 205 := by decide +kernel

theorem digits71_edgePairs : digitEdgePairs 71 digits71 = 2 := by decide +kernel

/-- Radix 19: `T₁₉(k+1) = 39 * 49^k + 4 * T₁₉(k)`. -/
theorem digits19_prefixTotal_succ (k : ℕ) :
    digitPrefixTotal 19 digits19 (k + 1) = 39 * 49 ^ k + 4 * digitPrefixTotal 19 digits19 k := by
  rw [digitPrefixTotal_succ digits19_subset, digits19_card, digits19_lowPairs,
    digits19_edgePairs]
  norm_num

/-- Radix 71: `T₇₁(k+1) = 205 * 256^k + 2 * T₇₁(k)`. -/
theorem digits71_prefixTotal_succ (k : ℕ) :
    digitPrefixTotal 71 digits71 (k + 1) = 205 * 256 ^ k + 2 * digitPrefixTotal 71 digits71 k := by
  rw [digitPrefixTotal_succ digits71_subset, digits71_card, digits71_lowPairs,
    digits71_edgePairs]
  norm_num

/-- Radix 19 closed form: `15 * T₁₉(k) = 13 * 49^k + 2 * 4^k`. -/
theorem digits19_prefixTotal (k : ℕ) :
    15 * digitPrefixTotal 19 digits19 k = 13 * 49 ^ k + 2 * 4 ^ k := by
  induction k with
  | zero => simp [digitPrefixTotal_zero]
  | succ k ih =>
    rw [digits19_prefixTotal_succ, pow_succ, pow_succ]
    omega

/-- Radix 71 closed form: `254 * T₇₁(k) = 205 * 256^k + 49 * 2^k`. -/
theorem digits71_prefixTotal (k : ℕ) :
    254 * digitPrefixTotal 71 digits71 k = 205 * 256 ^ k + 49 * 2 ^ k := by
  induction k with
  | zero => simp [digitPrefixTotal_zero]
  | succ k ih =>
    rw [digits71_prefixTotal_succ, pow_succ, pow_succ]
    omega

theorem digits19_prefixTotal_two : digitPrefixTotal 19 digits19 2 = 2083 := by
  have h := digits19_prefixTotal 2
  norm_num at h
  omega

theorem digits71_prefixTotal_two : digitPrefixTotal 71 digits71 2 = 52894 := by
  have h := digits71_prefixTotal 2
  norm_num at h
  omega

end ErdosSwarm.Erdos28Windows
