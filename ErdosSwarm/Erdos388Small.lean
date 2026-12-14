import FormalConjectures.ErdosProblems.«388»

/-!
# Erdős Problem 388 for `m₂ ≤ 500`

FC `erdos_388` (research open) asks whether the set of `(m₁, k₁, m₂, k₂)` with `3 < k₁`, `3 < k₂`,
`m₁ + k₁ ≤ m₂` and `(m₁ + 1)⋯(m₁ + k₁) = (m₂ + 1)⋯(m₂ + k₂)` is finite. This file proves that its
members with `m₂ ≤ 500` are exactly `(7, 7, 62, 4)`, i.e. `8⋯14 = 63⋯66 = 17297280`
(`erdos_388_inter_le_500`), and that FC is equivalent to finiteness of the part with
`m₂ > 500` (`erdos_388_iff_gt_500`). It does not cover `m₂ > 500`.

Method: a prime `m₂ + j` (`1 ≤ j ≤ k₂`) would divide the left side, whose factors are all `≤ m₂`;
so the right block contains no prime (`not_prime_of_mem`), and `k₂` stays below the prime gap
after `m₂` (`scanK2`, primes certified by trial division below `52`, `isPrimeSmall_sound`). For
each such `(m₂, k₂)` and each bottom `m < m₂`, `check` multiplies `m + 1, m + 2, …` until the
product reaches `V = (m₂ + 1)⋯(m₂ + k₂)`; a product equal to `V` must be the known solution
(`check_sound`). The scan runs as `decide +kernel` chunks. No `native_decide`.
-/

namespace ErdosSwarm.Erdos388Small

/-- `asc m j = (m + 1)(m + 2)⋯(m + j)`. -/
def asc (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => asc m j * (m + j + 1)

theorem asc_eq (m j : ℕ) : asc m j = ∏ i ∈ Finset.Icc 1 j, (m + i) := by
  induction j with
  | zero => simp [asc]
  | succ j ih =>
    rw [asc, ih, Finset.prod_Icc_succ_top (by omega), Nat.add_assoc]

theorem asc_le_succ (m j : ℕ) : asc m j ≤ asc m (j + 1) := by
  rw [asc]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem asc_mono (m : ℕ) {j k : ℕ} (h : j ≤ k) : asc m j ≤ asc m k := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (asc_le_succ m _)

/-- The one known solution. -/
def known (m k m2 k2 : ℕ) : Bool := m == 7 && k == 7 && m2 == 62 && k2 == 4

/-- From bottom `m`, multiply `m + j + 1` onto `p = asc m j` until `p ≥ V` (or the block would pass
`m2`); a product equal to `V` must be the known solution. -/
def check (m2 k2 V m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, j, p =>
    if V ≤ p then (p != V || known m j m2 k2)
    else if m + j < m2 then check m2 k2 V m f (j + 1) (p * (m + j + 1))
    else true

theorem check_sound (m2 k2 V m : ℕ) (hV : 2 ≤ V) :
    ∀ f j, check m2 k2 V m f j (asc m j) = true → ∀ k, j ≤ k → m + k ≤ m2 → asc m k = V →
      known m k m2 k2 = true
  | 0, j, h => by simp [check] at h
  | f + 1, j, h => by
    intro k hjk hk hak
    simp only [check] at h
    split_ifs at h with h1 h2
    · have heq : asc m j = V := le_antisymm (hak ▸ asc_mono m hjk) h1
      have hj : j = k := by
        by_contra hne
        have hlt : j < k := lt_of_le_of_ne hjk hne
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h0 | hp
          · subst h0; simp [asc] at heq; omega
          · exact hp
        have hmono := asc_mono m (Nat.succ_le_of_lt hlt)
        rw [asc, heq, hak] at hmono
        nlinarith
      subst hj
      simpa [heq] using h
    · have hne : j ≠ k := by rintro rfl; omega
      exact check_sound m2 k2 V m hV f (j + 1) h k (by omega) hk hak
    · have : j = k := by omega
      subst this; omega

def checkPair (m2 k2 V : ℕ) : Bool :=
  decide (2 ≤ V) && (List.range m2).all (fun m => check m2 k2 V m (m2 + 1) 0 1)

theorem checkPair_sound {m2 k2 V : ℕ} (h : checkPair m2 k2 V = true) {m k : ℕ}
    (hk : m + k ≤ m2) (hk1 : 1 ≤ k) (hak : asc m k = V) : known m k m2 k2 = true := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact check_sound m2 k2 V m h.1 (m2 + 1) 0 (h.2 m (by omega)) k (Nat.zero_le _) hk hak

/-- Trial division below `52`, enough for `n < 52 ^ 2`. -/
def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 2704) &&
    (List.range' 2 50).all (fun d => decide (n < d * d) || n % d != 0)

theorem isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hle : n.minFac < 52 := by nlinarith
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases hall n.minFac ⟨hmin2, by omega⟩ with h | h
  · nlinarith
  · exact h hmod

/-- Walk `k = 0, 1, …` with `V = asc m2 k`, checking each `k + 1 ≥ 4`, and stop at the first
prime `m2 + k + 1`. -/
def scanK2 (m2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, k, V =>
    if isPrimeSmall (m2 + k + 1) then true
    else (decide (k + 1 < 4) || checkPair m2 (k + 1) (V * (m2 + k + 1))) &&
      scanK2 m2 f (k + 1) (V * (m2 + k + 1))

theorem scanK2_sound (m2 : ℕ) : ∀ f k, scanK2 m2 f k (asc m2 k) = true →
    ∀ k2, k < k2 → 4 ≤ k2 → (∀ j, k < j → j ≤ k2 → ¬ (m2 + j).Prime) →
      checkPair m2 k2 (asc m2 k2) = true
  | 0, k, h => by simp [scanK2] at h
  | f + 1, k, h => by
    intro k2 hk hk2 hnp
    simp only [scanK2] at h
    split_ifs at h with hp
    · exact absurd (isPrimeSmall_sound hp) (hnp (k + 1) (by omega) (by omega))
    · rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with heq | hlt
      · subst heq
        rcases h.1 with h1 | h1
        · omega
        · exact h1
      · exact scanK2_sound m2 f (k + 1) h.2 k2 hlt hk2 (fun j hj hj2 => hnp j (by omega) hj2)

def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun m2 => scanK2 m2 (m2 + 2) 0 1)

theorem checkRange_sound {lo len : ℕ} (h : checkRange lo len = true) {m2 : ℕ}
    (hlo : lo ≤ m2) (hn : m2 < lo + len) : scanK2 m2 (m2 + 2) 0 (asc m2 0) = true := by
  rw [checkRange, List.all_eq_true] at h
  exact h m2 (List.mem_range'_1.2 ⟨hlo, hn⟩)

theorem chunk_0 : checkRange 0 250 = true := by decide +kernel
theorem chunk_1 : checkRange 250 104 = true := by decide +kernel
theorem chunk_2 : checkRange 354 79 = true := by decide +kernel
theorem chunk_3 : checkRange 433 68 = true := by decide +kernel

theorem scan_le_500 {m2 : ℕ} (hm : m2 ≤ 500) : scanK2 m2 (m2 + 2) 0 (asc m2 0) = true := by
  rcases Nat.lt_or_ge m2 250 with h1 | h1
  · exact checkRange_sound chunk_0 (Nat.zero_le _) h1
  rcases Nat.lt_or_ge m2 354 with h2 | h2
  · exact checkRange_sound chunk_1 h1 h2
  rcases Nat.lt_or_ge m2 433 with h3 | h3
  · exact checkRange_sound chunk_2 h2 h3
  · exact checkRange_sound chunk_3 h3 (by omega)

/-- A prime in the right block would divide a left factor `≤ m₂`. -/
theorem not_prime_of_mem {m1 k1 m2 k2 : ℕ} (hle : m1 + k1 ≤ m2)
    (heq : ∏ i ∈ Finset.Icc 1 k1, (m1 + i) = ∏ j ∈ Finset.Icc 1 k2, (m2 + j))
    {j : ℕ} (hj : 0 < j) (hjk : j ≤ k2) : ¬ (m2 + j).Prime := by
  intro hp
  have hdvd : m2 + j ∣ ∏ i ∈ Finset.Icc 1 k1, (m1 + i) := by
    rw [heq]; exact Finset.dvd_prod_of_mem (fun j => m2 + j) (Finset.mem_Icc.2 ⟨hj, hjk⟩)
  obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
  rw [Finset.mem_Icc] at hi
  have := Nat.le_of_dvd (by omega) hdi
  omega

theorem mem_imp {m1 k1 m2 k2 : ℕ} (hm2 : m2 ≤ 500) (h1 : 3 < k1) (h2 : 3 < k2)
    (hle : m1 + k1 ≤ m2)
    (heq : ∏ i ∈ Finset.Icc 1 k1, (m1 + i) = ∏ j ∈ Finset.Icc 1 k2, (m2 + j)) :
    m1 = 7 ∧ k1 = 7 ∧ m2 = 62 ∧ k2 = 4 := by
  have hpair := scanK2_sound m2 (m2 + 2) 0 (scan_le_500 hm2) k2 (by omega) h2
    (fun j hj hj2 => not_prime_of_mem hle heq hj hj2)
  have hV : asc m1 k1 = asc m2 k2 := by rw [asc_eq, asc_eq]; exact heq
  have hk := checkPair_sound hpair hle (by omega) hV
  simp [known] at hk; exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩

theorem erdos_388_inter_le_500 :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)} ∩
        {x | x.2.2.1 ≤ 500} = {(7, 7, 62, 4)} := by
  ext ⟨m1, k1, m2, k2⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, hle, heq⟩, hm⟩
    exact mem_imp hm h1 h2 hle heq
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num⟩
    rw [← asc_eq, ← asc_eq]; decide

theorem erdos_388_iff_gt_500 :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite ↔
      ({(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
        ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)} ∩
          {x | 500 < x.2.2.1}).Finite := by
  set S := {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}
  have hsmall : (S ∩ {x | x.2.2.1 ≤ 500}).Finite := by
    rw [erdos_388_inter_le_500]; exact Set.toFinite _
  constructor
  · exact fun h => h.subset Set.inter_subset_left
  · intro h
    refine (hsmall.union h).subset fun p hp => ?_
    rcases Nat.lt_or_ge 500 p.2.2.1 with h1 | h1
    · exact Or.inr ⟨hp, h1⟩
    · exact Or.inl ⟨hp, h1⟩

end ErdosSwarm.Erdos388Small
