import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# Exact digit-product counts and moments without carries for Erdős Problem 28

Let `q ≥ 2` and `0 ∈ D ⊆ range q`, and suppose `a + b < q` for all `a, b ∈ D`.
Write `d(r) = sumRep D r` and `R(n) = sumRep (digitFamily q D) n`.

* No ordered digit pair sums to `q + r`, so the carry term of the exact recurrence
  `sumRep_digitBlock_succ_eq` vanishes. Then `R(n)` is the product of `d(r)` over the
  radix-`q` digits `r` of `n`, with the empty product `R(0) = 1`.
* Hence `R(r + q t) = d(r) R(t)` for every `r < q`, and summing over a full radix block
  gives `∑_{n < q^k} R(n)^p = (∑_{r < q} d(r)^p)^k` for every `p` and `k`.

The identities need no coverage hypothesis: a digit with no ordinary representation
contributes a zero factor.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Without carries no ordered digit pair reaches `q + r`. -/
theorem sumRep_radix_add_eq_zero_of_noCarry {q : ℕ} {D : Finset ℕ}
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (r : ℕ) : sumRep (D : Set ℕ) (q + r) = 0 := by
  rw [← cnt_eq_sumRep, cnt, card_eq_zero, filter_eq_empty_iff]
  rintro a ha ⟨hle, hb⟩
  have := hnc a ha _ hb
  omega

/-- The zero digit has the single representation `0 + 0`. -/
theorem sumRep_zero_of_zero_mem {D : Finset ℕ} (h0 : 0 ∈ D) : sumRep (D : Set ℕ) 0 = 1 := by
  rw [← cnt_eq_sumRep, cnt, card_eq_one]
  refine ⟨0, ?_⟩
  ext a
  simp only [mem_filter, mem_singleton, Nat.le_zero, Nat.zero_sub]
  constructor
  · exact fun h => h.2.1
  · rintro rfl
    exact ⟨h0, rfl, h0⟩

/-- Without carries the block count of a word is the product of its ordinary digit counts.
The first entry of `w` is the least significant. -/
theorem sumRep_digitBlock_ofDigits_of_noCarry {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hD : D ⊆ range q) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (w : List ℕ)
    (hw : ∀ r ∈ w, r < q) :
    sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w) =
      (w.map (sumRep (D : Set ℕ))).prod := by
  induction w with
  | nil =>
    rw [List.length_nil, Nat.ofDigits_nil, List.map_nil, List.prod_nil, ← cnt_eq_sumRep]
    rfl
  | cons r w ih =>
    rw [List.length_cons, Nat.ofDigits_cons, add_comm r,
      sumRep_digitBlock_succ_eq hq hD _ _ _ (hw r (by simp)),
      sumRep_radix_add_eq_zero_of_noCarry hnc, ih fun s hs => hw s (by simp [hs])]
    simp

/-- **Exact digit product.** Without carries, the ordered representation count of `n` in the
digit family is the product of the ordinary digit counts over the radix-`q` digits of `n`.
At `n = 0` the digit list is empty and both sides are `1`. -/
theorem sumRep_digitFamily_eq_prod_digits {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (n : ℕ) :
    sumRep (digitFamily q D) n = ((Nat.digits q n).map (sumRep (D : Set ℕ))).prod := by
  have hlt : n < q ^ (Nat.digits q n).length := Nat.lt_base_pow_length_digits hq
  have hprod := sumRep_digitBlock_ofDigits_of_noCarry (by omega) hD hnc (Nat.digits q n)
    fun r hr => Nat.digits_lt_base hq hr
  rw [Nat.ofDigits_digits] at hprod
  rw [sumRep_digitFamily_eq_block_of_lt (by omega) h0 hlt, hprod]

/-- Appending a low digit multiplies the count by that digit's ordinary count. -/
theorem sumRep_digitFamily_add_mul_of_noCarry {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) {r : ℕ} (hr : r < q)
    (t : ℕ) :
    sumRep (digitFamily q D) (r + q * t) = sumRep (D : Set ℕ) r * sumRep (digitFamily q D) t := by
  by_cases h : r = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [Nat.mul_zero, Nat.add_zero, sumRep_zero_of_zero_mem h0, one_mul]
  · have hxy : r ≠ 0 ∨ t ≠ 0 := by tauto
    rw [sumRep_digitFamily_eq_prod_digits hq hD h0 hnc,
      sumRep_digitFamily_eq_prod_digits hq hD h0 hnc, Nat.digits_add q hq r t hr hxy,
      List.map_cons, List.prod_cons]

private theorem sum_range_mul_radix_noCarry {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    (q M : ℕ) :
    ∑ n ∈ range (M * q), f n = ∑ t ∈ range M, ∑ r ∈ range q, f (r + q * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl fun r _ => by rw [Nat.add_comm, Nat.mul_comm]

/-- **Exact moments.** Without carries, the `p`-th moment of the representation count over
`n < q^k` is the `k`-th power of the `p`-th moment of the ordinary digit counts. This holds
for every `p`, in particular for every `p ≥ 1`. -/
theorem sum_range_sumRep_digitFamily_pow_of_noCarry {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (p k : ℕ) :
    ∑ n ∈ range (q ^ k), sumRep (digitFamily q D) n ^ p =
      (∑ r ∈ range q, sumRep (D : Set ℕ) r ^ p) ^ k := by
  induction k with
  | zero =>
    have h1 := sumRep_digitFamily_eq_prod_digits hq hD h0 hnc 0
    rw [Nat.digits_zero, List.map_nil, List.prod_nil] at h1
    rw [pow_zero, pow_zero, sum_range_one, h1, one_pow]
  | succ k ih =>
    rw [pow_succ q k, sum_range_mul_radix_noCarry, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sumRep_digitFamily_add_mul_of_noCarry hq hD h0 hnc (mem_range.mp hr), mul_pow, mul_comm]

end ErdosSwarm.Erdos28Windows
