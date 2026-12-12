import ErdosSwarm.Erdos28BaseFiveModuli

/-!
# Uniform interval counts for growing divisors of base-five representation numbers (Erdős #28)

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie in
`{0, 1, 3}`. Fix `m ≥ 2`, put `L = m + 2` and `Q = 5^L`. Read from low to high, the word
`3, 1, (m - 2 copies of 2), 0, 4` of length `L` sends the carry pair `(a, b)` to
`(4m(2a + b), 0)` (`foldl_baseFiveModulusWord`, from the first step). Every digit transition is linear with natural coefficients. So each
occurrence of the word among the `j` aligned low `L`-digit blocks of `n` adds a factor `m` to
`R(n)`.

On an interval `[H, H + Q^j)` the low `j` blocks run through each residue modulo `Q^j` once.
So the number of `n` there with `m^t ∤ R(n)` is at most the number of block words with fewer
than `t` copies of the special block, namely `∑_{i < min t (j + 1)} C(j, i) (Q - 1)^(j - i)`.
Dividing by `Q^j`, this proportion is at most `2^t (1 - 1/(2Q))^j`.
-/

namespace ErdosSwarm.Erdos28BaseFiveIntervals

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

private theorem add_mul_lt_pow {k l n c : ℕ} (hn : n < 5 ^ k) (hc : c < 5 ^ l) :
    n + 5 ^ k * c < 5 ^ (k + l) := by
  have h : 5 ^ k * (c + 1) ≤ 5 ^ k * 5 ^ l := Nat.mul_le_mul_left _ hc
  rw [pow_add]
  linarith

/-- Each carry transition preserves a common divisor of the pair. -/
theorem dvd_baseFiveStep_of_dvd {d : ℕ} (r : ℕ) {p : ℕ × ℕ} (ha : d ∣ p.1) (hb : d ∣ p.2) :
    d ∣ (baseFiveStep r p).1 ∧ d ∣ (baseFiveStep r p).2 := by
  have ha' := dvd_mul_of_dvd_right ha 2
  have hb' := dvd_mul_of_dvd_right hb 2
  match r with
  | 0 => exact ⟨ha, hb'⟩
  | 1 => exact ⟨dvd_add ha' hb, ha⟩
  | 2 => exact ⟨dvd_add ha hb', hb⟩
  | 3 => exact ⟨dvd_add ha' hb, dvd_zero _⟩
  | _ + 4 => exact ⟨dvd_add ha' hb', dvd_zero _⟩

/-- Extending by any `l` high digits preserves a common divisor of the pair. -/
theorem dvd_baseFivePair_extend {d k n : ℕ} (hn : n < 5 ^ k)
    (ha : d ∣ (baseFivePair k n).1) (hb : d ∣ (baseFivePair k n).2) :
    ∀ l c, c < 5 ^ l → d ∣ (baseFivePair (k + l) (n + 5 ^ k * c)).1 ∧
      d ∣ (baseFivePair (k + l) (n + 5 ^ k * c)).2
  | 0, c, hc => by
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    simpa using And.intro ha hb
  | l + 1, c, hc => by
    have hmod : c % 5 ^ l < 5 ^ l := Nat.mod_lt _ (by positivity)
    obtain ⟨h1, h2⟩ := dvd_baseFivePair_extend hn ha hb l (c % 5 ^ l) hmod
    have hlt := add_mul_lt_pow hn hmod
    have hr : c / 5 ^ l < 5 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hc)
    have heq : n + 5 ^ k * c = (n + 5 ^ k * (c % 5 ^ l)) + 5 ^ (k + l) * (c / 5 ^ l) := by
      conv_lhs => rw [← Nat.mod_add_div c (5 ^ l)]
      rw [pow_add]
      ring
    rw [← add_assoc, heq, baseFivePair_succ hlt hr]
    exact dvd_baseFiveStep_of_dvd _ h1 h2

/-- The special block `3, 1, (m - 2 copies of 2), 0, 4` of `baseFiveModulusWord`, as a number
below `Q = 5^(m+2)`. -/
def wordValue (m : ℕ) : ℕ := Nat.ofDigits 5 (baseFiveModulusWord m)

theorem wordValue_lt {m : ℕ} (hm : 2 ≤ m) : wordValue m < 5 ^ (m + 2) := by
  rw [← length_baseFiveModulusWord hm]
  exact Nat.ofDigits_lt_base_pow_length (by decide) fun _ hr =>
    lt_five_of_mem_baseFiveModulusWord hr

/-- The word identity at the level of representation counts: above any `k` low digits, the
special block sends the pair `(A, B)` to `(4m(2A + B), 0)`. -/
theorem baseFivePair_wordValue {m k n : ℕ} (hm : 2 ≤ m) (hn : n < 5 ^ k) :
    baseFivePair (k + (m + 2)) (n + 5 ^ k * wordValue m) =
      (4 * m * (2 * (baseFivePair k n).1 + (baseFivePair k n).2), 0) := by
  have h := baseFivePair_append_word (baseFiveModulusWord m)
    (fun _ hr => lt_five_of_mem_baseFiveModulusWord hr) hn
  rw [length_baseFiveModulusWord hm] at h
  rw [wordValue, h, foldl_baseFiveModulusWord hm]

/-- One `L`-digit block: the special block adds a factor `m`, every other block keeps the
common divisor. -/
theorem dvd_baseFivePair_block {m d k n c : ℕ} (hm : 2 ≤ m) (hn : n < 5 ^ k)
    (hc : c < 5 ^ (m + 2)) (ha : d ∣ (baseFivePair k n).1) (hb : d ∣ (baseFivePair k n).2) :
    (d * m ^ (if c = wordValue m then 1 else 0)) ∣
        (baseFivePair (k + (m + 2)) (n + 5 ^ k * c)).1 ∧
      (d * m ^ (if c = wordValue m then 1 else 0)) ∣
        (baseFivePair (k + (m + 2)) (n + 5 ^ k * c)).2 := by
  split_ifs with h
  · subst h
    rw [baseFivePair_wordValue hm hn, pow_one]
    refine ⟨?_, dvd_zero _⟩
    rw [mul_comm d m, show 4 * m * (2 * (baseFivePair k n).1 + (baseFivePair k n).2) =
      m * (4 * (2 * (baseFivePair k n).1 + (baseFivePair k n).2)) by ring]
    exact Nat.mul_dvd_mul_left m (Dvd.dvd.mul_left (dvd_add (Dvd.dvd.mul_left ha 2) hb) 4)
  · rw [pow_zero, mul_one]
    exact dvd_baseFivePair_extend hn ha hb (m + 2) c hc

/-- The number of the `j` aligned low blocks of `r` (each of `m + 2` base-five digits) that
equal the special block. -/
def blockHits (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, r => (if r % 5 ^ (m + 2) = wordValue m then 1 else 0) + blockHits m j (r / 5 ^ (m + 2))

/-- Each special block among the `j` low blocks contributes a factor `m` to both counts. -/
theorem dvd_baseFivePair_blocks {m : ℕ} (hm : 2 ≤ m) :
    ∀ j k n r d, n < 5 ^ k → r < (5 ^ (m + 2)) ^ j →
      d ∣ (baseFivePair k n).1 → d ∣ (baseFivePair k n).2 →
      d * m ^ blockHits m j r ∣ (baseFivePair (k + (m + 2) * j) (n + 5 ^ k * r)).1 ∧
        d * m ^ blockHits m j r ∣ (baseFivePair (k + (m + 2) * j) (n + 5 ^ k * r)).2
  | 0, k, n, r, d, _, hr, ha, hb => by
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simpa [blockHits] using And.intro ha hb
  | j + 1, k, n, r, d, hn, hr, ha, hb => by
    have hQ : 0 < 5 ^ (m + 2) := by positivity
    have hc : r % 5 ^ (m + 2) < 5 ^ (m + 2) := Nat.mod_lt _ hQ
    have hr' : r / 5 ^ (m + 2) < (5 ^ (m + 2)) ^ j :=
      Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hr)
    obtain ⟨h1, h2⟩ := dvd_baseFivePair_block hm hn hc ha hb
    have hn' := add_mul_lt_pow hn hc
    obtain ⟨g1, g2⟩ := dvd_baseFivePair_blocks hm j _ _ _ _ hn' hr' h1 h2
    have hk : k + (m + 2) * (j + 1) = k + (m + 2) + (m + 2) * j := by ring
    have heq : n + 5 ^ k * r = (n + 5 ^ k * (r % 5 ^ (m + 2))) +
        5 ^ (k + (m + 2)) * (r / 5 ^ (m + 2)) := by
      conv_lhs => rw [← Nat.mod_add_div r (5 ^ (m + 2))]
      rw [pow_add]
      ring
    have hd : d * m ^ blockHits m (j + 1) r =
        d * m ^ (if r % 5 ^ (m + 2) = wordValue m then 1 else 0) *
          m ^ blockHits m j (r / 5 ^ (m + 2)) := by
      rw [blockHits, pow_add, mul_assoc]
    rw [hk, heq, hd]
    exact ⟨g1, g2⟩

/-- `m` to the number of special low blocks divides the representation count. -/
theorem pow_blockHits_dvd_sumRep {m : ℕ} (hm : 2 ≤ m) (j n : ℕ) :
    m ^ blockHits m j (n % (5 ^ (m + 2)) ^ j) ∣ sumRep (digitFamily 5 {0, 1, 3}) n := by
  set r := n % (5 ^ (m + 2)) ^ j
  set h := n / (5 ^ (m + 2)) ^ j
  have hQj : (5 ^ (m + 2)) ^ j = 5 ^ ((m + 2) * j) := (pow_mul 5 (m + 2) j).symm
  have hr : r < (5 ^ (m + 2)) ^ j := Nat.mod_lt _ (by positivity)
  have hbase : baseFivePair 0 0 = (1, 0) := baseFivePair_zero
  obtain ⟨g1, g2⟩ := dvd_baseFivePair_blocks hm j 0 0 r 1 (by simp) hr (by simp [hbase])
    (by simp [hbase])
  simp only [zero_add, pow_zero, one_mul] at g1 g2
  have hr5 : r < 5 ^ ((m + 2) * j) := hQj ▸ hr
  obtain ⟨e1, -⟩ := dvd_baseFivePair_extend hr5 g1 g2 h h (Nat.lt_pow_self (by decide))
  have hn : n = r + 5 ^ ((m + 2) * j) * h := by
    rw [← hQj]
    exact (Nat.mod_add_div n _).symm
  have hlt : n < 5 ^ ((m + 2) * j + h) := by
    rw [hn]
    exact add_mul_lt_pow hr5 (Nat.lt_pow_self (by decide))
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hlt]
  rw [hn]
  simpa only [baseFivePair] using e1

/-- `R(n)` is the first count after running the base-five digits of `n` from `(1, 0)`. -/
theorem sumRep_baseFive_eq_foldl (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n =
      ((Nat.digits 5 n).foldl (fun p r => baseFiveStep r p) (1, 0)).1 := by
  have h := baseFivePair_append_word (Nat.digits 5 n)
    (fun _ hr => Nat.digits_lt_base (by decide) hr) (k := 0) (n := 0) (by decide)
  rw [baseFivePair_zero, zero_add, pow_zero, one_mul, zero_add, Nat.ofDigits_digits] at h
  rw [← h]
  simp only [baseFivePair]
  exact sumRep_digitFamily_eq_block_of_lt (by decide) (by decide)
    (Nat.lt_base_pow_length_digits (by decide : 1 < 5))

/-- Number of residues below `Q^j` with fewer than `t` special blocks. -/
def fewHits (m j t : ℕ) : ℕ :=
  ∑ r ∈ range ((5 ^ (m + 2)) ^ j), if blockHits m j r < t then 1 else 0

private theorem sum_ite_eq_point {Q w : ℕ} (hw : w < Q) (A B : ℕ) :
    ∑ c ∈ range Q, (if c = w then A else B) = A + (Q - 1) * B := by
  rw [← add_sum_erase _ _ (mem_range.mpr hw), if_pos rfl]
  rw [sum_congr rfl fun c hc => if_neg (ne_of_mem_erase hc), sum_const, card_erase_of_mem
    (mem_range.mpr hw), card_range, smul_eq_mul]

theorem fewHits_succ {m : ℕ} (hm : 2 ≤ m) (j t : ℕ) :
    fewHits m (j + 1) (t + 1) = (5 ^ (m + 2) - 1) * fewHits m j (t + 1) + fewHits m j t := by
  have hQ : 0 < 5 ^ (m + 2) := by positivity
  unfold fewHits
  rw [pow_succ, sum_range_mul_radix, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hsplit : ∀ c ∈ range (5 ^ (m + 2)),
      (if blockHits m (j + 1) (c + 5 ^ (m + 2) * s) < t + 1 then 1 else 0) =
        if c = wordValue m then (if blockHits m j s < t then 1 else 0)
          else (if blockHits m j s < t + 1 then 1 else 0) := by
    intro c hc
    have hc' := mem_range.mp hc
    have hmod : (c + 5 ^ (m + 2) * s) % 5 ^ (m + 2) = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']
    have hdiv : (c + 5 ^ (m + 2) * s) / 5 ^ (m + 2) = s := by
      rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hc', zero_add]
    rw [blockHits, hmod, hdiv]
    split_ifs <;> omega
  rw [sum_congr rfl hsplit, sum_ite_eq_point (wordValue_lt hm)]
  ring

theorem fewHits_eq_majorant {m : ℕ} (hm : 2 ≤ m) (j l : ℕ) :
    fewHits m j (l + 1) = digitBinomialMajorant 1 (5 ^ (m + 2) - 1) j l := by
  induction j generalizing l with
  | zero =>
    rw [digitBinomialMajorant_zero_left, fewHits, pow_zero, sum_range_one]
    simp [blockHits]
  | succ j ih =>
    rw [fewHits_succ hm]
    cases l with
    | zero =>
      have h0 : fewHits m j 0 = 0 := by simp [fewHits]
      rw [h0, ih, digitBinomialMajorant_succ_zero, add_zero]
    | succ l => rw [ih, ih, digitBinomialMajorant_succ_succ, one_mul]

/-- The exact count of residues below `Q^j` with fewer than `t` special blocks. -/
theorem fewHits_eq_sum_choose {m : ℕ} (hm : 2 ≤ m) (j t : ℕ) :
    fewHits m j t =
      ∑ i ∈ range (min t (j + 1)), j.choose i * (5 ^ (m + 2) - 1) ^ (j - i) := by
  have hext : ∑ i ∈ range (min t (j + 1)), j.choose i * (5 ^ (m + 2) - 1) ^ (j - i) =
      ∑ i ∈ range t, j.choose i * (5 ^ (m + 2) - 1) ^ (j - i) := by
    apply sum_subset
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i hi hi'
      simp only [mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [hext]
  cases t with
  | zero => simp [fewHits]
  | succ l =>
    rw [fewHits_eq_majorant hm, digitBinomialMajorant]
    simp

private theorem card_filter_Ico_mod_le (H N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico H (H + N)).filter fun n => P (n % N)).card ≤ ((range N).filter P).card := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  refine card_le_card_of_injOn (fun n => n % N) ?_ ?_
  · intro n hn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hn ⊢
    exact ⟨Nat.mod_lt _ hN, hn.2⟩
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at ha hb
    simp only at hab
    rcases le_total a b with h | h
    · have hd : N ∣ b - a := Nat.sub_mod_eq_zero_of_mod_eq hab.symm |> Nat.dvd_of_mod_eq_zero
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : N ∣ a - b := Nat.sub_mod_eq_zero_of_mod_eq hab |> Nat.dvd_of_mod_eq_zero
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega

/-- Failures of `m^t ∣ R(n)` in any interval of length `Q^j` are at most the residues with
fewer than `t` special blocks. -/
theorem card_Ico_not_pow_dvd_le_fewHits {m : ℕ} (hm : 2 ≤ m) (H j t : ℕ) :
    ((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ t ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ fewHits m j t := by
  calc
    _ ≤ ((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
          fun n => blockHits m j (n % (5 ^ (m + 2)) ^ j) < t).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn, hbad⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn, lt_of_not_ge fun h => hbad ?_⟩
      exact (pow_dvd_pow m h).trans (pow_blockHits_dvd_sumRep hm j n)
    _ ≤ ((range ((5 ^ (m + 2)) ^ j)).filter fun r => blockHits m j r < t).card :=
      card_filter_Ico_mod_le H _ (fun r => blockHits m j r < t)
    _ = fewHits m j t := by
      rw [fewHits, sum_boole, Nat.cast_id]

/-- **Uniform interval count.** For `m ≥ 2`, `Q = 5^(m+2)` and every offset `H`, the targets
`n ∈ [H, H + Q^j)` with `m^t ∤ R(n)` number at most
`∑_{i < min t (j+1)} C(j, i) (Q - 1)^(j - i)`. -/
theorem card_Ico_not_pow_dvd_sumRep_baseFive_le {m : ℕ} (hm : 2 ≤ m) (H j t : ℕ) :
    ((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ t ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      ∑ i ∈ range (min t (j + 1)), j.choose i * (5 ^ (m + 2) - 1) ^ (j - i) :=
  (card_Ico_not_pow_dvd_le_fewHits hm H j t).trans_eq (fewHits_eq_sum_choose hm j t)

private theorem fewHits_le_geometric {m : ℕ} (hm : 2 ≤ m) (j t : ℕ) :
    (fewHits m j t : ℝ) ≤ 2 ^ t * ((5 : ℝ) ^ (m + 2) - 1 / 2) ^ j := by
  have hQ1 : (1 : ℝ) ≤ (5 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
  have hcast : ((5 ^ (m + 2) - 1 : ℕ) : ℝ) = (5 : ℝ) ^ (m + 2) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    ring
  induction j generalizing t with
  | zero =>
    cases t with
    | zero => simp [fewHits]
    | succ l =>
      rw [fewHits, pow_zero, sum_range_one]
      simpa [blockHits] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := l + 1))
  | succ j ih =>
    cases t with
    | zero =>
      rw [show fewHits m (j + 1) 0 = 0 by simp [fewHits], Nat.cast_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    | succ l =>
      rw [fewHits_succ hm]
      push_cast
      rw [hcast]
      have hx : 0 ≤ (5 : ℝ) ^ (m + 2) - 1 := by linarith
      calc
        _ ≤ ((5 : ℝ) ^ (m + 2) - 1) * (2 ^ (l + 1) * ((5 : ℝ) ^ (m + 2) - 1 / 2) ^ j) +
            2 ^ l * ((5 : ℝ) ^ (m + 2) - 1 / 2) ^ j :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (l + 1)) hx) (ih l)
        _ = _ := by rw [pow_succ 2, pow_succ ((5 : ℝ) ^ (m + 2) - 1 / 2)]; ring

/-- **Exponential form.** The proportion of failures of `m^t ∣ R(n)` in any interval of length
`Q^j` is at most `2^t (1 - 1/(2Q))^j`. -/
theorem card_Ico_not_pow_dvd_sumRep_baseFive_div_le {m : ℕ} (hm : 2 ≤ m) (H j t : ℕ) :
    (((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ t ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card : ℝ) /
        ((5 : ℝ) ^ (m + 2)) ^ j ≤
      2 ^ t * (1 - 1 / (2 * (5 : ℝ) ^ (m + 2))) ^ j := by
  have hQ : (0 : ℝ) < (5 : ℝ) ^ (m + 2) := by positivity
  have hQj : (0 : ℝ) < ((5 : ℝ) ^ (m + 2)) ^ j := by positivity
  rw [div_le_iff₀ hQj]
  calc
    _ ≤ (fewHits m j t : ℝ) := Nat.cast_le.mpr (card_Ico_not_pow_dvd_le_fewHits hm H j t)
    _ ≤ 2 ^ t * ((5 : ℝ) ^ (m + 2) - 1 / 2) ^ j := fewHits_le_geometric hm j t
    _ = _ := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp

end ErdosSwarm.Erdos28BaseFiveIntervals
