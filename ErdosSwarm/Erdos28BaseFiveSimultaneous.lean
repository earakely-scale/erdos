import ErdosSwarm.Erdos28BaseFiveIntervalCounts
import ErdosSwarm.Erdos28BaseFiveShortWord

/-!
# Simultaneous divisibility on intervals for Erdős #28

Let `R(n)` count ordered representations by the base-five digit family
`{0, 1, 3}`. For each modulus up to `h`, pad its forcing word to the same
width `L = 2 * Nat.log 2 (h - 1) + 4`. With `Q = 5^L`, any interval of
length `Q^J` contains each residue modulo `Q^J` once. A failure for one
modulus must avoid its word in each of the `J` blocks. Summing over the
moduli bounds failures of divisibility by their least common multiple.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Divisibility of both low carry counts persists through the high digits of `n`. -/
private theorem dvd_sumRep_of_dvd_low_pair {m k n : ℕ}
    (hp : m ∣ (baseFivePair k (n % 5 ^ k)).1 ∧ m ∣ (baseFivePair k (n % 5 ^ k)).2) :
    m ∣ sumRep (digitFamily 5 {0, 1, 3}) n := by
  let c := n / 5 ^ k
  have hc : c < 5 ^ c := Nat.lt_pow_self (by decide)
  have hpos : 0 < 5 ^ k := by positivity
  have hext := (Erdos28BaseFiveIntervals.dvd_baseFivePair_extend (Nat.mod_lt n hpos)
    hp.1 hp.2 c c hc).1
  rw [show n % 5 ^ k + 5 ^ k * c = n from Nat.mod_add_div ..] at hext
  have hn : n < 5 ^ (k + c) := by
    rw [pow_add, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hpos).mp hc
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn]
  exact hext

/-- Reduce an interval of block length modulo its length. Each exceptional residue
has only `5^w.length - 1` choices for each aligned block. -/
private theorem card_interval_not_dvd_of_word {m : ℕ} (w : List ℕ) (hw : ∀ r ∈ w, r < 5)
    (hword : ∀ p : ℕ × ℕ, let s := w.foldl (fun p r => baseFiveStep r p) p
      m ∣ s.1 ∧ m ∣ s.2) (H J : ℕ) :
    let Q := 5 ^ w.length
    ((Ico H (H + Q ^ J)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      (Q - 1) ^ J := by
  let Q := 5 ^ w.length
  let P := Q ^ J
  change ((Ico H (H + P)).filter _).card ≤ (Q - 1) ^ J
  calc
    _ ≤ (digitBlock Q ((range Q).erase (Nat.ofDigits 5 w)) J).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n % P)
      · intro n hn
        have hpos : 0 < P := by dsimp [P, Q]; positivity
        apply mem_blocks_avoiding_word w hw hword (Nat.mod_lt n hpos)
        intro hp
        exact (mem_filter.mp hn).2 (dvd_sumRep_of_dvd_low_pair (k := w.length * J)
          (by simpa only [pow_mul] using hp))
      · intro a ha b hb hab
        obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp (mem_filter.mp ha).1
        obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp (mem_filter.mp hb).1
        exact (show Nat.ModEq P a b from hab).eq_of_abs_lt (by rw [abs_lt]; omega)
    _ = _ := by
      have hd : Nat.ofDigits 5 w ∈ range Q :=
        mem_range.mpr (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hw)
      rw [card_digitBlock (erase_subset _ _), card_erase_of_mem hd, card_range]

private theorem card_interval_not_dvd_of_word_le {m L : ℕ} (w : List ℕ)
    (hw : ∀ r ∈ w, r < 5) (hlen : w.length ≤ L)
    (hword : ∀ p : ℕ × ℕ, let s := w.foldl (fun p r => baseFiveStep r p) p
      m ∣ s.1 ∧ m ∣ s.2) (H J : ℕ) :
    ((Ico H (H + (5 ^ L) ^ J)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      (5 ^ L - 1) ^ J := by
  let zeros := List.replicate (L - w.length) 0
  have hz : ∀ r ∈ zeros, r < 5 := fun r hr => by rw [List.eq_of_mem_replicate hr]; decide
  have hlen' : (w ++ zeros).length = L := by simp [zeros, Nat.add_sub_of_le hlen]
  rw [← hlen']
  apply card_interval_not_dvd_of_word
  · intro r hr
    exact (List.mem_append.mp hr).elim (hw r) (hz r)
  · intro p
    simp only [List.foldl_append]
    exact dvd_foldl_baseFiveStep zeros hz (hword p)

/-- In any interval of length `Q^J`, at most `(h - 1) * (Q - 1)^J` targets
fail divisibility by the least common multiple of the integers from one to `h`. -/
theorem card_Ico_not_dvd_lcm_sumRep_baseFive_le {h : ℕ} (hh : 2 ≤ h) (H J : ℕ) :
    let Q := 5 ^ (2 * Nat.log 2 (h - 1) + 4)
    ((Ico H (H + Q ^ J)).filter fun n =>
      ¬ (Icc 1 h).lcm id ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ (h - 1) * (Q - 1) ^ J := by
  let L := 2 * Nat.log 2 (h - 1) + 4
  let Q := 5 ^ L
  let bad (m : ℕ) := (Ico H (H + Q ^ J)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n
  have hm_bound (m : ℕ) (hm : m ∈ Icc 2 h) : (bad m).card ≤ (Q - 1) ^ J := by
    obtain ⟨hm₂, hmh⟩ := mem_Icc.mp hm
    apply card_interval_not_dvd_of_word_le (L := L) (baseFiveShortWord m)
      (fun _ => lt_five_of_mem_baseFiveShortWord)
    · rw [length_baseFiveShortWord]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.log_mono_right (Nat.sub_le_sub_right hmh 1))) 4
    · rintro ⟨a, b⟩
      rw [foldl_baseFiveShortWord hm₂]
      exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, dvd_zero _⟩
  calc
    _ ≤ ((Icc 2 h).biUnion bad).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn, hbad⟩ := mem_filter.mp hn
      simp only [Finset.lcm_dvd_iff, id_eq] at hbad
      push Not at hbad
      obtain ⟨m, hm, hmn⟩ := hbad
      obtain ⟨hm₁, hmh⟩ := mem_Icc.mp hm
      have hne : m ≠ 1 := by rintro rfl; exact hmn (one_dvd _)
      exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨by omega, hmh⟩, mem_filter.mpr ⟨hn, hmn⟩⟩
    _ ≤ (Icc 2 h).card * (Q - 1) ^ J := card_biUnion_le_card_mul _ _ _ hm_bound
    _ = _ := by
      rw [Nat.card_Icc, Nat.sub_add_comm hh]
      congr 1
      omega

private theorem two_mul_pred_pow_le {Q : ℕ} (hQ : 0 < Q) :
    2 * (Q - 1) ^ Q ≤ Q ^ Q := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
  simp only [Nat.succ_sub_one]
  calc
    2 * q ^ (q + 1) = q ^ (q + 1) + q * q ^ q := by rw [two_mul, pow_succ']
    _ ≤ q ^ (q + 1) + (q + 1) * q ^ q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ q)) _
    _ ≤ (q + 1) ^ (q + 1) := by
      simpa using pow_add_mul_le_add_pow (a := q) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (q + 1)

/-- Taking `J = h * Q` gives an exceptional proportion at most `(h - 1) / 2^h`,
uniformly in the starting point of the interval. -/
theorem proportion_Ico_not_dvd_lcm_sumRep_baseFive_le {h : ℕ} (hh : 2 ≤ h) (H : ℕ) :
    let Q := 5 ^ (2 * Nat.log 2 (h - 1) + 4)
    (((Ico H (H + Q ^ (h * Q))).filter fun n =>
      ¬ (Icc 1 h).lcm id ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card : ℝ) /
      (Q : ℝ) ^ (h * Q) ≤ ((h : ℝ) - 1) / 2 ^ h := by
  let Q := 5 ^ (2 * Nat.log 2 (h - 1) + 4)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hp : 2 ^ h * (Q - 1) ^ (h * Q) ≤ Q ^ (h * Q) := calc
    _ = (2 * (Q - 1) ^ Q) ^ h := by rw [mul_pow, ← pow_mul, Nat.mul_comm Q h]
    _ ≤ (Q ^ Q) ^ h := Nat.pow_le_pow_left (two_mul_pred_pow_le hQ) h
    _ = _ := by rw [← pow_mul, Nat.mul_comm Q h]
  have hc := Nat.mul_le_mul_right (2 ^ h) (card_Ico_not_dvd_lcm_sumRep_baseFive_le hh H (h * Q))
  have hcount := hc.trans (show (h - 1) * (Q - 1) ^ (h * Q) * 2 ^ h ≤
      (h - 1) * Q ^ (h * Q) by
    rw [mul_assoc, mul_comm ((Q - 1) ^ (h * Q)) (2 ^ h)]
    exact Nat.mul_le_mul_left _ hp)
  apply (div_le_div_iff₀ (pow_pos (by exact_mod_cast hQ : (0 : ℝ) < Q) _) (by positivity)).mpr
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ h),
    Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcount

end ErdosSwarm.Erdos28Windows
