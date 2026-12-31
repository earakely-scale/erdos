import ErdosSwarm.Erdos28IntPrefix

/-!
# Integer representations with a summand near zero

If an integer set has sparse symmetric intervals as in the four-adic
prefix bound, then for any fixed `C` and any positive integer `K` there
are arbitrarily large `N` for which at most `N / K` integers in `[N, 2N)`
have a representation with either summand of absolute value at most `C N`.
Indeed the other summand must also have absolute value at most `(C+2) N`,
so we can bound the number of such sums by counting pairs in one prefix.

The prefix estimate holds for every integer Sidon set by
`exists_sparse_int_prefix`. It applies in particular to the Sidon basis
constructed in `Erdos28Integers`.

For a basis of the integers and `C ≥ 2`, the sums left over must use
cancellation between large positive and negative summands. This gives
no bound for the limsup in Problem 28 over the naturals.
-/

namespace ErdosSwarm.Erdos28

/-- Sums in `[N, 2N)` with at least one summand of absolute value at most `C N`. -/
def nearSums (A : Set ℤ) (C N : ℕ) : Set ℤ :=
  {n | (N : ℤ) ≤ n ∧ n < 2 * (N : ℤ) ∧ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
    (|a| ≤ (C : ℤ) * N ∨ |b| ≤ (C : ℤ) * N)}

/-- Only the integers in one finite interval are counted. -/
theorem nearSums_finite (A : Set ℤ) (C N : ℕ) : (nearSums A C N).Finite :=
  (Set.finite_Ico (N : ℤ) (2 * N)).subset fun _ hn => ⟨hn.1, hn.2.1⟩

/-- Counting ordered pairs in a symmetric interval bounds the number of near sums. -/
theorem ncard_nearSums_le (A : Set ℤ) {C R N : ℕ} (hR : C + 2 ≤ R) :
    (nearSums A C N).ncard ≤ (A ∩ Set.Ico (-((R : ℤ) * N)) ((R : ℤ) * N)).ncard ^ 2 := by
  let S := A ∩ Set.Ico (-((R : ℤ) * N)) ((R : ℤ) * N)
  have hf : S.Finite := (Set.finite_Ico _ _).inter_of_right _
  have hsub : nearSums A C N ⊆ (fun p : ℤ × ℤ => p.1 + p.2) '' (S ×ˢ S) := by
    rintro n ⟨hl, hu, a, ha, b, hb, hab, hc⟩
    have hr : (C : ℤ) * N + 2 * N ≤ (R : ℤ) * N := by
      rw [← add_mul]
      exact_mod_cast Nat.mul_le_mul_right N hR
    simp only [abs_le] at hc
    exact ⟨(a, b), ⟨⟨ha, by change _ ≤ a ∧ a < _; omega⟩,
      ⟨hb, by change _ ≤ b ∧ b < _; omega⟩⟩, hab⟩
  exact (Set.ncard_le_ncard hsub ((hf.prod hf).image _)).trans
    ((Set.ncard_image_le (hf.prod hf)).trans_eq (Set.ncard_prod.trans (sq _).symm))

/-- The sparse symmetric prefix estimate needed for the counting argument. -/
def SparseIntPrefixes (A : Set ℤ) : Prop :=
  ∀ m : ℕ, ∃ j ≤ m, (m + 1) * (A ∩ Set.Ico (-(4 ^ (m + j) : ℤ)) (4 ^ (m + j))).ncard ^ 2 ≤
    64 * 4 ^ (m + j)

/-- Quantitative form. If `C + 2 ≤ 4^r`, some scale `N = 4^(t+j)` with
`j ≤ r+t` has at most `64 · 4^r · N / (r+t+1)` near sums. -/
theorem exists_nearSums_scale {A : Set ℤ} (h : SparseIntPrefixes A) {C r : ℕ}
    (hr : C + 2 ≤ 4 ^ r) (t : ℕ) :
    ∃ j ≤ r + t, (r + t + 1) * (nearSums A C (4 ^ (t + j))).ncard ≤
      64 * (4 ^ r * 4 ^ (t + j)) := by
  obtain ⟨j, hj, hb⟩ := h (r + t)
  have hpow : (4 : ℕ) ^ (r + t + j) = 4 ^ r * 4 ^ (t + j) := by rw [add_assoc, pow_add]
  have hpow' : (4 : ℤ) ^ (r + t + j) = (↑(4 ^ r : ℕ) : ℤ) * ↑(4 ^ (t + j) : ℕ) := by
    exact_mod_cast hpow
  rw [hpow, hpow'] at hb
  exact ⟨j, hj, (Nat.mul_le_mul_left _ (ncard_nearSums_le A hr)).trans hb⟩

/-- At arbitrarily large scales at most a fraction `1/K` of the interval has a near sum
when `K` is positive. The inequality also holds at `K = 0`. -/
theorem exists_few_nearSums {A : Set ℤ} (h : SparseIntPrefixes A) (C K L : ℕ) :
    ∃ N > L, K * (nearSums A C N).ncard ≤ N := by
  let r := Nat.log 4 (C + 2) + 1
  let R := 4 ^ r
  let t := 64 * K * R + L
  have hr : C + 2 ≤ 4 ^ r := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (C + 2)).le
  obtain ⟨j, _, hcnt⟩ := exists_nearSums_scale h hr t
  let N := 4 ^ (t + j)
  have hN : L < N := lt_of_le_of_lt (show L ≤ t + j by unfold t; omega)
    (Nat.lt_pow_self (by decide : 1 < 4))
  refine ⟨N, hN, Nat.le_of_mul_le_mul_left ?_ (show 0 < r + t + 1 by omega)⟩
  calc
    _ = K * ((r + t + 1) * (nearSums A C N).ncard) := by ring
    _ ≤ K * (64 * (R * N)) := Nat.mul_le_mul_left _ hcnt
    _ = 64 * K * R * N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold t; omega)

/-- For arbitrarily large positive `n`, every representation of `n` uses two
summands of absolute value greater than `C n`. -/
theorem exists_far_sum {A : Set ℤ} (h : SparseIntPrefixes A) (C L : ℕ) :
    ∃ n : ℤ, (L : ℤ) < n ∧ ∀ a ∈ A, ∀ b ∈ A, a + b = n →
      (C : ℤ) * n < |a| ∧ (C : ℤ) * n < |b| := by
  obtain ⟨N, hN, hc⟩ := exists_few_nearSums h (2 * C) 2 L
  have hmiss : ¬ Set.Ico (N : ℤ) (2 * N) ⊆ nearSums A (2 * C) N := by
    intro hsub
    have hi := Set.ncard_le_ncard hsub (nearSums_finite _ _ _)
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico] at hi
    omega
  obtain ⟨n, ⟨hl, hu⟩, hn⟩ := Set.not_subset.mp hmiss
  refine ⟨n, by omega, fun a ha b hb hab => ?_⟩
  have hcn : (C : ℤ) * n ≤ ((↑(2 * C : ℕ) : ℤ) * N) := by
    push_cast
    rw [mul_comm 2 (C : ℤ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hu.le (by positivity)
  constructor
  · exact lt_of_not_ge fun ha' => hn ⟨hl, hu, a, ha, b, hb, hab, Or.inl (ha'.trans hcn)⟩
  · exact lt_of_not_ge fun hb' => hn ⟨hl, hu, a, ha, b, hb, hab, Or.inr (hb'.trans hcn)⟩

/-- A Sidon set of integers has arbitrarily sparse near sums and arbitrarily
large positive targets for which every representation uses large summands. -/
theorem int_escape_of_isSidon {A : Set ℤ} (hA : IsSidon A) :
    (∀ C K L : ℕ, ∃ N > L, K * (nearSums A C N).ncard ≤ N) ∧
    (∀ C L : ℕ, ∃ n : ℤ, (L : ℤ) < n ∧ ∀ a ∈ A, ∀ b ∈ A, a + b = n →
      (C : ℤ) * n < |a| ∧ (C : ℤ) * n < |b|) :=
  ⟨exists_few_nearSums (exists_sparse_int_prefix A hA),
   exists_far_sum (exists_sparse_int_prefix A hA)⟩

open scoped Pointwise in
/-- In particular, the two conclusions hold simultaneously for a basis of ℤ,
where every target has a representation. -/
theorem exists_isSidon_int_escape :
    ∃ A : Set ℤ, IsSidon A ∧ A + A = Set.univ ∧
      (∀ C K L : ℕ, ∃ N > L, K * (nearSums A C N).ncard ≤ N) ∧
      (∀ C L : ℕ, ∃ n : ℤ, (L : ℤ) < n ∧ ∀ a ∈ A, ∀ b ∈ A, a + b = n →
        (C : ℤ) * n < |a| ∧ (C : ℤ) * n < |b|) := by
  obtain ⟨A, ha, hu⟩ := exists_isSidon_int_add_eq_univ
  exact ⟨A, ha, hu, int_escape_of_isSidon ha⟩

end ErdosSwarm.Erdos28
