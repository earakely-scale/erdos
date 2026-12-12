import ErdosSwarm.Erdos28BaseFiveDivisibility
import ErdosSwarm.Erdos28DigitPrefixTotals

/-!
# Divisibility of base-five representation counts for Erdős #28

Let `R(n)` count ordered representations of `n` by two integers with digits in
`{0, 1, 3}` in base five. For each `m ≥ 2`, the low-to-high word
`3, 1, 2, …, 2, 0, 4` with `m - 2` twos makes both carry counts multiples
of `m`, whatever the incoming pair. Later digits preserve these multiples.
Consequently each group of `m + 2` digits excludes at least one word from
the exceptional set. Every fixed positive integer divides `R(n)` on a set
of natural density one.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Read from low to high, this word forces both carry counts to be divisible by `m ≥ 2`. -/
def baseFiveModulusWord (m : ℕ) : List ℕ :=
  [3, 1] ++ List.replicate (m - 2) 2 ++ [0, 4]

/-- The width used to group digits into blocks for modulus `m`. -/
theorem length_baseFiveModulusWord {m : ℕ} (hm : 2 ≤ m) :
    (baseFiveModulusWord m).length = m + 2 := by
  simp [baseFiveModulusWord]
  omega

/-- Every entry of the word is a base-five digit. -/
theorem lt_five_of_mem_baseFiveModulusWord {m r : ℕ} (hr : r ∈ baseFiveModulusWord m) :
    r < 5 := by
  simp [baseFiveModulusWord, List.mem_replicate] at hr
  omega

private theorem foldl_twos (j a b : ℕ) :
    (List.replicate j 2).foldl (fun p r => baseFiveStep r p) (a, b) =
      (a + 2 * j * b, b) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.foldl_cons]
    change (List.replicate j 2).foldl _ (a + 2 * b, b) = _
    rw [ih]
    congr 1
    ring

/-- The first digit clears the overflow. The following digits multiply the
resulting ordinary count by exactly `4 * m` and again leave zero overflow. -/
theorem foldl_baseFiveModulusWord {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    (baseFiveModulusWord m).foldl (fun p r => baseFiveStep r p) (a, b) =
      (4 * m * (2 * a + b), 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  simp only [baseFiveModulusWord, Nat.add_sub_cancel, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change baseFiveStep 4 (baseFiveStep 0 ((List.replicate j 2).foldl _
    (2 * (2 * a + b), 2 * a + b))) = _
  rw [foldl_twos]
  simp only [baseFiveStep]
  congr 1
  ring

/-- Appending high digits acts on the two counts by the corresponding sequence
of carry transitions, including when the word has leading zeros. -/
theorem baseFivePair_append_word (w : List ℕ) (hw : ∀ r ∈ w, r < 5)
    {k n : ℕ} (hn : n < 5 ^ k) :
    baseFivePair (k + w.length) (n + 5 ^ k * Nat.ofDigits 5 w) =
      w.foldl (fun p r => baseFiveStep r p) (baseFivePair k n) := by
  induction w generalizing k n with
  | nil => simp
  | cons r w ih =>
    have hr := hw r (by simp)
    have hw' : ∀ d ∈ w, d < 5 := fun d hd => hw d (List.mem_cons_of_mem r hd)
    have hn' : n + 5 ^ k * r < 5 ^ (k + 1) := calc
      _ < 5 ^ k + 5 ^ k * r := Nat.add_lt_add_right hn _
      _ = 5 ^ k * (r + 1) := by ring
      _ ≤ 5 ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hr
    rw [List.foldl_cons, ← baseFivePair_succ hn hr, ← ih hw' hn']
    congr 1
    · simp only [List.length_cons]; omega
    · rw [Nat.ofDigits_cons, pow_succ]; ring

/-- A common divisor of the two carry counts persists through any further digits. -/
theorem dvd_foldl_baseFiveStep {m : ℕ} (w : List ℕ) (hw : ∀ r ∈ w, r < 5) {p : ℕ × ℕ}
    (hp : m ∣ p.1 ∧ m ∣ p.2) :
    let s := w.foldl (fun p r => baseFiveStep r p) p
    m ∣ s.1 ∧ m ∣ s.2 := by
  induction w generalizing p with
  | nil => exact hp
  | cons r w ih =>
    apply ih (fun d hd => hw d (List.mem_cons_of_mem r hd))
    obtain ⟨ha, hb⟩ := hp
    have ha' := dvd_mul_of_dvd_right ha 2
    have hb' := dvd_mul_of_dvd_right hb 2
    have hr := hw r (by simp)
    interval_cases r
    · exact ⟨ha, hb'⟩
    · exact ⟨dvd_add ha' hb, ha⟩
    · exact ⟨dvd_add ha hb', hb⟩
    · exact ⟨dvd_add ha' hb, dvd_zero _⟩
    · exact ⟨dvd_add ha' hb', dvd_zero _⟩

private theorem baseFivePair_append_block {k n l d : ℕ} (hn : n < 5 ^ k) (hd : d < 5 ^ l) :
    baseFivePair (k + l) (n + 5 ^ k * d) =
      (Nat.digitsAppend 5 l d).foldl (fun p r => baseFiveStep r p) (baseFivePair k n) := by
  have h := baseFivePair_append_word (Nat.digitsAppend 5 l d)
    (Nat.lt_of_mem_digitsAppend (by decide) l) hn
  rwa [Nat.length_digitsAppend (by decide) l hd,
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 5) l).2 hd] at h

/-- If one carry count escapes divisibility, every aligned block avoids a word
that would have made both counts divisible. -/
theorem mem_blocks_avoiding_word {m : ℕ} (w : List ℕ) (hw : ∀ r ∈ w, r < 5)
    (hword : ∀ p : ℕ × ℕ, let s := w.foldl (fun p r => baseFiveStep r p) p
      m ∣ s.1 ∧ m ∣ s.2) {k n : ℕ} (hn : n < (5 ^ w.length) ^ k)
    (hbad : ¬ (m ∣ (baseFivePair (w.length * k) n).1 ∧
                m ∣ (baseFivePair (w.length * k) n).2)) :
    n ∈ digitBlock (5 ^ w.length) ((range (5 ^ w.length)).erase (Nat.ofDigits 5 w)) k := by
  let Q := 5 ^ w.length
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digitBlock]
  | succ k ih =>
    let a := n % Q ^ k
    let d := n / Q ^ k
    have hpos : 0 < Q ^ k := by dsimp [Q]; positivity
    have ha : a < Q ^ k := Nat.mod_lt _ hpos
    have ha' : a < 5 ^ (w.length * k) := by simpa only [pow_mul] using ha
    have hd : d < Q := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa only [pow_succ'] using hn)
    have hsplit : a + Q ^ k * d = n := Nat.mod_add_div _ _
    have heval := baseFivePair_append_block (l := w.length) ha' hd
    rw [pow_mul, hsplit] at heval
    rw [Nat.mul_succ, heval] at hbad
    have hlow := ih ha (fun h => hbad (dvd_foldl_baseFiveStep (Nat.digitsAppend 5 w.length d)
      (Nat.lt_of_mem_digitsAppend (by decide) _) h))
    have hne : d ≠ Nat.ofDigits 5 w := by
      intro heq
      rw [heq, (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 5) w.length).1
        ⟨rfl, hw⟩] at hbad
      exact hbad (hword _)
    exact mem_digitBlock_succ_iff.mpr ⟨d, mem_erase.mpr ⟨hne, mem_range.mpr hd⟩,
      a, hlow, by simpa only [Nat.mul_comm d, Nat.add_comm _ a] using hsplit⟩

/-- Each block of `m + 2` digits has at most `5^(m + 2) - 1` choices if the final
representation count is to escape divisibility by `m`. -/
theorem card_baseFive_not_dvd_le_pow {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ((range ((5 ^ (m + 2)) ^ k)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      (5 ^ (m + 2) - 1) ^ k := by
  let w := baseFiveModulusWord m
  have hw : ∀ r ∈ w, r < 5 := fun _ => lt_five_of_mem_baseFiveModulusWord
  have hword (p : ℕ × ℕ) :
      let s := w.foldl (fun p r => baseFiveStep r p) p
      m ∣ s.1 ∧ m ∣ s.2 := by
    obtain ⟨a, b⟩ := p
    dsimp only [w]
    rw [foldl_baseFiveModulusWord hm]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, dvd_zero _⟩
  have hlen : w.length = m + 2 := length_baseFiveModulusWord hm
  rw [← hlen]
  calc
    _ ≤ (digitBlock (5 ^ w.length) ((range (5 ^ w.length)).erase (Nat.ofDigits 5 w)) k).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn, hbad⟩ := mem_filter.mp hn
      have hlt := mem_range.mp hn
      refine mem_blocks_avoiding_word w hw hword hlt fun hp => hbad ?_
      rw [sumRep_digitFamily_eq_block_of_lt (k := w.length * k) (by decide) (by decide)
        (by simpa only [pow_mul] using hlt)]
      exact hp.1
    _ = _ := by
      have hmem := mem_range.mpr (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hw)
      rw [card_digitBlock (erase_subset _ _), card_erase_of_mem hmem, card_range]

/-- Every fixed positive modulus divides the base-five representation count on
a set of natural density one. -/
theorem hasDensity_one_dvd_sumRep_baseFive {m : ℕ} (hm : 0 < m) :
    {n : ℕ | m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 := by
  by_cases h : m = 1
  · simp [h]
  have hm2 : 2 ≤ m := by omega
  let Q : ℕ := 5 ^ (m + 2)
  let S := {n : ℕ | m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}
  have hQ : 1 < Q := one_lt_pow₀ (by decide : 1 < (5 : ℕ)) (by omega)
  have hzero : Sᶜ.HasDensity 0 := by
    refine hasDensity_zero_of_relative_radix_bound hQ (C := 1) (B := (Q - 1 : ℕ)) (m := Q)
      (by norm_num) (by positivity) (by exact_mod_cast (by omega : Q - 1 < Q))
      (fun k => by simp) fun k => ?_
    have heq : Sᶜ ∩ Set.Iio (Q ^ k) =
        ↑((range (Q ^ k)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n) := by
      ext n
      simp [S, and_comm]
    rw [Set.inter_univ, heq, Set.ncard_coe_finset, one_mul]
    exact_mod_cast card_baseFive_not_dvd_le_pow hm2 k
  change S.HasDensity 1
  simpa using Erdos5.hasDensity_diff (Set.subset_univ _) hzero Set.HasDensity.univ_nat_hasDensity_one

end ErdosSwarm.Erdos28Windows
