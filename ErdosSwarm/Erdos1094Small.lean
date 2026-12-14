import FormalConjectures.ErdosProblems.«1094»

/-!
# Erdős Problem 1094 for `n ≤ 1000`

Formal Conjectures asks (`erdos_1094`, research open) whether the set of pairs `(n, k)` with
`0 < k`, `2 * k ≤ n` and `(n.choose k).minFac > max (n / k) k` is finite. The 14 known exceptions
are `(7, 3)`, `(13, 4)`, `(14, 4)`, `(23, 5)`, `(44, 8)`, `(46, 10)`, `(47, 10)`, `(47, 11)`,
`(62, 6)`, `(74, 10)`, `(94, 10)`, `(95, 10)`, `(241, 16)` and `(284, 28)`. This file proves that
they are the only ones with `n ≤ 1000` (`erdos_1094_inter_le_1000`, a statement about the FC set
itself). It does not cover `n > 1000`.

Method:
* For `2 ≤ c`, `max (n / k) k < c.minFac` holds iff no `d` with `2 ≤ d ≤ max (n / k) k` divides
  `c` (`minFac_gt_iff`). `small c M` tests the divisors `2, …, M`.
* `okPair n k c` checks `2 ≤ c` and that `small c (max (n / k) k)` is false exactly when `(n, k)`
  is in the list `exceptions`.
* `scanK n f k c` walks `k, k + 1, …` while `2 * k ≤ n`, with `c = n.choose k`, and updates
  `c` by `n.choose (k + 1) = n.choose k * (n - k) / (k + 1)` (`Nat.choose_succ_right_eq`).
* `checkRange lo len` runs `scanK n (n + 1) 1 n` for `lo ≤ n < lo + len`. The chunks `chunk_0`
  … `chunk_3` cover `n ≤ 1000` and are checked by `decide +kernel`.

No `native_decide`.
-/

namespace ErdosSwarm.Erdos1094Small

/-- The 14 known exceptions. -/
def exceptions : List (ℕ × ℕ) :=
  [(7, 3), (13, 4), (14, 4), (23, 5), (44, 8), (46, 10), (47, 10), (47, 11), (62, 6), (74, 10),
    (94, 10), (95, 10), (241, 16), (284, 28)]

/-- Membership in `exceptions`, with a cheap first test `n ≤ 284` that skips the list scan for
larger `n`. -/
def isExc (n k : ℕ) : Bool :=
  decide (n ≤ 284) && decide ((n, k) ∈ exceptions)

theorem isExc_iff {n k : ℕ} : isExc n k = true ↔ (n, k) ∈ exceptions := by
  have hb : ∀ p ∈ exceptions, p.1 ≤ 284 := by decide
  simp only [isExc, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hb _ h, h⟩⟩

/-- Some `d` with `2 ≤ d ≤ M` divides `c`. -/
def small (c M : ℕ) : Bool :=
  (List.range' 2 (M - 1)).any (fun d => c % d == 0)

theorem small_iff (c M : ℕ) : small c M = true ↔ ∃ d, 2 ≤ d ∧ d ≤ M ∧ d ∣ c := by
  simp only [small, List.any_eq_true, List.mem_range'_1, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, h3⟩
    exact ⟨d, h1, by omega, h3⟩
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, ⟨h1, by omega⟩, h3⟩

theorem minFac_gt_iff {c M : ℕ} (hc : 2 ≤ c) : M < c.minFac ↔ small c M = false := by
  rw [← Bool.not_eq_true, small_iff]
  constructor
  · rintro h ⟨d, hd2, hdM, hdc⟩
    have := Nat.minFac_le_of_dvd hd2 hdc
    omega
  · intro h
    by_contra hle
    exact h ⟨c.minFac, (Nat.minFac_prime (by omega)).two_le, by omega, Nat.minFac_dvd c⟩

/-- `c ≥ 2`, and `c` has a divisor in `[2, max (n / k) k]` exactly when `(n, k)` is no
exception. -/
def okPair (n k c : ℕ) : Bool :=
  decide (2 ≤ c) && (small c (max (n / k) k) == !isExc n k)

theorem okPair_sound {n k c : ℕ} (h : okPair n k c = true) :
    max (n / k) k < c.minFac ↔ (n, k) ∈ exceptions := by
  simp only [okPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hc, hs⟩ := h
  rw [minFac_gt_iff hc, hs, ← isExc_iff]
  cases isExc n k <;> simp

/-- For `k, k + 1, …` while `2 * k ≤ n` (with fuel), `okPair n k c` with `c = n.choose k`. -/
def scanK (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, k, c =>
    if n < 2 * k then true else okPair n k c && scanK n f (k + 1) (c * (n - k) / (k + 1))

theorem scanK_sound (n : ℕ) : ∀ (f k : ℕ), scanK n f k (n.choose k) = true →
    ∀ j, k ≤ j → 2 * j ≤ n → okPair n j (n.choose j) = true
  | 0, k, h => by simp [scanK] at h
  | f + 1, k, h => by
    intro j hkj hj
    simp only [scanK] at h
    split_ifs at h with hn
    · omega
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact h.1
      · have hc : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
          rw [← Nat.choose_succ_right_eq]
          exact Nat.mul_div_cancel _ (Nat.succ_pos k)
        rw [hc] at h
        exact scanK_sound n f (k + 1) h.2 j hlt hj

/-- `scanK n (n + 1) 1 n` for every `n` with `lo ≤ n < lo + len`. -/
def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun n => scanK n (n + 1) 1 n)

theorem checkRange_sound {lo len : ℕ} (h : checkRange lo len = true) {n k : ℕ}
    (hlo : lo ≤ n) (hn : n < lo + len) (hk : 0 < k) (hkn : 2 * k ≤ n) :
    okPair n k (n.choose k) = true := by
  rw [checkRange, List.all_eq_true] at h
  have h1 := h n (List.mem_range'_1.2 ⟨hlo, hn⟩)
  exact scanK_sound n (n + 1) 1 (by rw [Nat.choose_one_right]; exact h1) k hk hkn

theorem chunk_0 : checkRange 0 250 = true := by decide +kernel
theorem chunk_1 : checkRange 250 250 = true := by decide +kernel
theorem chunk_2 : checkRange 500 250 = true := by decide +kernel
theorem chunk_3 : checkRange 750 251 = true := by decide +kernel

theorem okPair_le_1000 {n k : ℕ} (hn : n ≤ 1000) (hk : 0 < k) (hkn : 2 * k ≤ n) :
    okPair n k (n.choose k) = true := by
  rcases Nat.lt_or_ge n 250 with h1 | h1
  · exact checkRange_sound chunk_0 (Nat.zero_le _) h1 hk hkn
  rcases Nat.lt_or_ge n 500 with h2 | h2
  · exact checkRange_sound chunk_1 h1 h2 hk hkn
  rcases Nat.lt_or_ge n 750 with h3 | h3
  · exact checkRange_sound chunk_2 h2 h3 hk hkn
  · exact checkRange_sound chunk_3 h3 (by omega) hk hkn

/-- For `n ≤ 1000`, `(n, k)` satisfies the FC condition iff it is one of the 14 exceptions. -/
theorem iff_mem_exceptions {n k : ℕ} (hn : n ≤ 1000) :
    (0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k) ↔ (n, k) ∈ exceptions := by
  constructor
  · rintro ⟨hk, hkn, hm⟩
    exact (okPair_sound (okPair_le_1000 hn hk hkn)).1 hm
  · intro hm
    have hb : ∀ p ∈ exceptions, 0 < p.2 ∧ 2 * p.2 ≤ p.1 := by decide
    obtain ⟨hk, hkn⟩ := hb _ hm
    exact ⟨hk, hkn, (okPair_sound (okPair_le_1000 hn hk hkn)).2 hm⟩

/-- The FC set of `erdos_1094`, restricted to `n ≤ 1000`, is exactly the 14 known exceptions. -/
theorem erdos_1094_inter_le_1000 :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k} ∩
        {p | p.1 ≤ 1000} =
      {(7, 3), (13, 4), (14, 4), (23, 5), (44, 8), (46, 10), (47, 10), (47, 11), (62, 6),
        (74, 10), (94, 10), (95, 10), (241, 16), (284, 28)} := by
  have hb : ∀ p ∈ exceptions, p.1 ≤ 1000 := by decide
  ext ⟨n, k⟩
  constructor
  · rintro ⟨h, hn⟩
    have hm := (iff_mem_exceptions hn).1 h
    simpa [exceptions] using hm
  · intro h
    have hm : (n, k) ∈ exceptions := by simpa [exceptions] using h
    exact ⟨(iff_mem_exceptions (hb _ hm)).2 hm, hb _ hm⟩

/-- So FC `erdos_1094` is equivalent to its restriction to `n > 1000`. -/
theorem erdos_1094_iff_gt_1000 :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}.Finite ↔
      ({(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k} ∩
        {p | 1000 < p.1}).Finite := by
  set S := {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}
  have hsmall : (S ∩ {p | p.1 ≤ 1000}).Finite := by
    rw [erdos_1094_inter_le_1000]; exact Set.toFinite _
  constructor
  · exact fun h => h.subset Set.inter_subset_left
  · intro h
    refine (hsmall.union h).subset fun p hp => ?_
    rcases Nat.lt_or_ge 1000 p.1 with h1 | h1
    · exact Or.inr ⟨hp, h1⟩
    · exact Or.inl ⟨hp, h1⟩

end ErdosSwarm.Erdos1094Small
