import FormalConjectures.ErdosProblems.«1093»
import ErdosSwarm.Erdos1094Small

/-!
# Erdős Problem 1093 (parts.ii) for `n ≤ 1000`

FC `erdos_1093.parts.ii` (research open) asks whether the set of pairs `(k, n)` with `2 * k ≤ n`,
`deficiency n k > 1` and every prime factor of `n.choose k` above `k` is finite. This file proves
that its members with `n ≤ 1000` are exactly `(8, 44)`, `(10, 46)`, `(10, 47)`, `(11, 47)`,
`(10, 74)`, `(12, 174)`, `(14, 239)`, `(16, 241)` and `(28, 284)`
(`erdos_1093_parts_ii_inter_le_1000`), and that FC is equivalent to finiteness of the part with
`n > 1000`. It does not cover `n > 1000`.

Method: `m ≠ 0` is `k`-smooth iff `m ∣ (k !) ^ m` (`smooth_iff_dvd`), so `deficiency` is the
computable `defB` (`deficiency_eq`). "Every prime factor of `c` exceeds `k`" is `small c k = false`
(reused from the accepted `Erdos1094Small`). A `decide +kernel` scan in four chunks walks
`k = 2, 3, …` with `C(n, k)` updated by `Nat.choose_succ_right_eq`; `k ≤ 1` is excluded by
`deficiency_le`. No `native_decide`.
-/

namespace ErdosSwarm.Erdos1093Small

open ErdosSwarm.Erdos1094Small (small minFac_gt_iff)

theorem smooth_iff_dvd {m k : ℕ} (hm : m ≠ 0) :
    m ∈ Nat.smoothNumbers (k + 1) ↔ m ∣ (Nat.factorial k) ^ m := by
  rw [Nat.mem_smoothNumbers']
  constructor
  · intro h
    have hf : (Nat.factorial k) ^ m ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero k)
    rw [← Nat.factorization_le_iff_dvd hm hf, Finsupp.le_def]
    intro p
    rw [Nat.factorization_pow]
    by_cases hp : p.Prime
    · by_cases hpm : p ∣ m
      · have hpk : p ≤ k := Nat.lt_succ_iff.mp (h p hp hpm)
        have h1 : 1 ≤ (Nat.factorial k).factorization p :=
          (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero k)).1 (Nat.dvd_factorial hp.pos hpk)
        have h2 := Nat.factorization_lt p hm
        simp only [Finsupp.smul_apply, smul_eq_mul]
        nlinarith
      · rw [Nat.factorization_eq_zero_of_not_dvd hpm]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime m hp]; exact Nat.zero_le _
  · intro h p hp hpm
    have := (Nat.Prime.dvd_factorial hp).1 (hp.dvd_of_dvd_pow (hpm.trans h))
    omega

def smoothB (m k : ℕ) : Bool := m != 0 && (Nat.factorial k ^ m) % m == 0

theorem smoothB_iff (m k : ℕ) : smoothB m k = true ↔ m ∈ Nat.smoothNumbers (k + 1) := by
  by_cases hm : m = 0
  · subst hm; simp [smoothB, Nat.mem_smoothNumbers]
  · rw [smooth_iff_dvd hm, Nat.dvd_iff_mod_eq_zero]; simp [smoothB, hm]

def defB (n k : ℕ) : ℕ := ((List.range k).filter (fun i => smoothB (n - i) k)).length

theorem deficiency_eq (n k : ℕ) : Erdos1093.deficiency n k = defB n k := by
  classical
  unfold Erdos1093.deficiency defB
  rw [Finset.filter_congr (q := fun i => smoothB (n - i) k = true)
    (fun i _ => (smoothB_iff _ _).symm)]
  simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, Bool.decide_eq_true]


theorem deficiency_le (n k : ℕ) : Erdos1093.deficiency n k ≤ k := by
  rw [deficiency_eq, defB]
  exact (List.length_filter_le _ _).trans (by simp)

def hits : List (ℕ × ℕ) :=
  [(8, 44), (10, 46), (10, 47), (11, 47), (10, 74), (12, 174), (14, 239), (16, 241), (28, 284)]

def isHit (k n : ℕ) : Bool := decide (n ≤ 284) && decide ((k, n) ∈ hits)

theorem isHit_iff {k n : ℕ} : isHit k n = true ↔ (k, n) ∈ hits := by
  have hb : ∀ p ∈ hits, p.2 ≤ 284 := by decide
  simp only [isHit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hb _ h, h⟩⟩

theorem primes_gt_iff {c k : ℕ} (hc : 2 ≤ c) :
    (∀ p, p.Prime → p ∣ c → k < p) ↔ small c k = false := by
  rw [← minFac_gt_iff hc]
  constructor
  · intro h; exact h _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd c)
  · intro h p hp hpc; exact lt_of_lt_of_le h (Nat.minFac_le_of_dvd hp.two_le hpc)

def okPair (n k c : ℕ) : Bool :=
  decide (2 ≤ c) && ((!small c k && decide (1 < defB n k)) == isHit k n)

theorem okPair_sound {n k c : ℕ} (h : okPair n k c = true) :
    (Erdos1093.deficiency n k > 1 ∧ ∀ p, p.Prime → p ∣ c → k < p) ↔ (k, n) ∈ hits := by
  simp only [okPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hc, hs⟩ := h
  rw [primes_gt_iff hc, deficiency_eq, ← isHit_iff, ← hs]
  cases small c k <;> simp [and_comm]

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

def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun n => scanK n (n + 1) 2 (n * (n - 1) / 2))

theorem checkRange_sound {lo len : ℕ} (h : checkRange lo len = true) {n k : ℕ}
    (hlo : lo ≤ n) (hn : n < lo + len) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    okPair n k (n.choose k) = true := by
  rw [checkRange, List.all_eq_true] at h
  have h1 := h n (List.mem_range'_1.2 ⟨hlo, hn⟩)
  exact scanK_sound n (n + 1) 2 (by rw [Nat.choose_two_right]; exact h1) k hk hkn


theorem chunk_0 : checkRange 0 300 = true := by decide +kernel
theorem chunk_1 : checkRange 300 200 = true := by decide +kernel
theorem chunk_2 : checkRange 500 250 = true := by decide +kernel
theorem chunk_3 : checkRange 750 251 = true := by decide +kernel

theorem okPair_le_1000 {n k : ℕ} (hn : n ≤ 1000) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    okPair n k (n.choose k) = true := by
  rcases Nat.lt_or_ge n 300 with h1 | h1
  · exact checkRange_sound chunk_0 (Nat.zero_le _) h1 hk hkn
  rcases Nat.lt_or_ge n 500 with h2 | h2
  · exact checkRange_sound chunk_1 h1 h2 hk hkn
  rcases Nat.lt_or_ge n 750 with h3 | h3
  · exact checkRange_sound chunk_2 h2 h3 hk hkn
  · exact checkRange_sound chunk_3 h3 (by omega) hk hkn

theorem mem_iff {k n : ℕ} (hn : n ≤ 1000) :
    (2 * k ≤ n ∧ Erdos1093.deficiency n k > 1 ∧ ∀ p, p.Prime → p ∣ n.choose k → k < p) ↔
      (k, n) ∈ hits := by
  constructor
  · rintro ⟨hkn, hd, hp⟩
    have hk : 2 ≤ k := by have := deficiency_le n k; omega
    exact (okPair_sound (okPair_le_1000 hn hk hkn)).1 ⟨hd, hp⟩
  · intro hm
    have hb : ∀ p ∈ hits, 2 ≤ p.1 ∧ 2 * p.1 ≤ p.2 := by decide
    obtain ⟨hk, hkn⟩ := hb _ hm
    exact ⟨hkn, (okPair_sound (okPair_le_1000 hn hk hkn)).2 hm⟩

theorem erdos_1093_parts_ii_inter_le_1000 :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p} ∩ {x | x.2 ≤ 1000} =
      {(8, 44), (10, 46), (10, 47), (11, 47), (10, 74), (12, 174), (14, 239), (16, 241),
        (28, 284)} := by
  have hb : ∀ p ∈ hits, p.2 ≤ 1000 := by decide
  ext ⟨k, n⟩
  constructor
  · rintro ⟨h, hn⟩
    have hm := (mem_iff hn).1 h
    simpa [hits] using hm
  · intro h
    have hm : (k, n) ∈ hits := by simpa [hits] using h
    exact ⟨(mem_iff (hb _ hm)).2 hm, hb _ hm⟩

theorem erdos_1093_parts_ii_iff_gt_1000 :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}.Finite ↔
      ({x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k > 1 ∧
        ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p} ∩ {x | 1000 < x.2}).Finite := by
  set S := {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}
  have hsmall : (S ∩ {x | x.2 ≤ 1000}).Finite := by
    rw [erdos_1093_parts_ii_inter_le_1000]; exact Set.toFinite _
  constructor
  · exact fun h => h.subset Set.inter_subset_left
  · intro h
    refine (hsmall.union h).subset fun p hp => ?_
    rcases Nat.lt_or_ge 1000 p.2 with h1 | h1
    · exact Or.inr ⟨hp, h1⟩
    · exact Or.inl ⟨hp, h1⟩

end ErdosSwarm.Erdos1093Small
