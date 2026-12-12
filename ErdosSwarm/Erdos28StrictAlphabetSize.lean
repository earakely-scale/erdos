import ErdosSwarm.Erdos28DigitAlphabetSize
import ErdosSwarm.Erdos28DigitCarryMoments
import ErdosSwarm.Erdos28DigitCarryMixture

/-!
# Strictness of the alphabet-size bound for Erdős #28

Count ordered pairs of digit words by their sum modulo the block radix. At each low
residue, the fraction of pairs whose sum has no carry determines a mixture of two
adjacent counts for the next digit. A uniform deficit in the mean log of this mixture
accumulates with each digit. For a proper covering alphabet it yields a strict upper
bound on the typical representation exponent.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

variable {q : ℕ} {D : Finset ℕ}

/-- Ordered pairs of length-`k` digit words whose sum is `n` modulo `q^k`. -/
def digitBlockResidueCount (q : ℕ) (D : Finset ℕ) (k n : ℕ) : ℕ :=
  (digitResiduePairs (q ^ k) (digitBlock q D k) n).card

/-- Append one high digit. A low sum of `n` leaves the desired high residue at `r`,
whereas a sum of `q^k + n` moves it to the cyclic predecessor of `r`. -/
theorem digitBlockResidueCount_succ (hD : D ⊆ range q) {k n r : ℕ}
    (hn : n < q ^ k) (hr : r < q) :
    digitBlockResidueCount q D (k + 1) (n + q ^ k * r) =
      sumRep (digitBlock q D k : Set ℕ) n * (digitResiduePairs q D r).card +
      sumRep (digitBlock q D k : Set ℕ) (q ^ k + n) *
        (digitResiduePairs q D ((r + q - 1) % q)).card := by
  have hQ : 0 < q ^ k := by omega
  have hnr : n + q ^ k * r < q ^ (k + 1) := calc
    _ < q ^ k * (r + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ q ^ k * q := Nat.mul_le_mul_left _ hr
    _ = _ := (pow_succ q k).symm
  have step (t : ℕ) :
      sumRep (digitBlock q D (k + 1) : Set ℕ) (q ^ k * t + n) =
        sumRep (digitBlock q D k : Set ℕ) n * sumRep (D : Set ℕ) t +
        (if t = 0 then 0 else sumRep (digitBlock q D k : Set ℕ) (q ^ k + n) *
          sumRep (D : Set ℕ) (t - 1)) := by
    have hblock : digitBlock q D (k + 1) =
        image₂ (fun a d => q ^ k * a + d) D (digitBlock q D k) := by
      rw [Nat.add_comm k 1, digitBlock_add_length]
      simp [digitBlock]
    rw [hblock, sumRep_place_eq hQ (digitBlock_subset_range hD k) D t n hn]
  rw [digitBlockResidueCount, card_digitResiduePairs_eq_add (digitBlock_subset_range hD _) hnr,
    show q ^ (k + 1) + (n + q ^ k * r) = q ^ k * (q + r) + n by rw [pow_succ]; ring,
    Nat.add_comm n (q ^ k * r), step r, step (q + r), if_neg (by omega : q + r ≠ 0),
    card_digitResiduePairs_eq_add hD hr]
  cases r with
  | zero =>
    have hpred : (0 + q - 1) % q = q - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, card_digitResiduePairs_eq_add hD (by omega), sumRep_top_eq_zero hD]
    simp only [if_true, Nat.add_zero]
    ring
  | succ r =>
    have hpred : (r + 1 + q - 1) % q = r := by
      rw [show r + 1 + q - 1 = r + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, card_digitResiduePairs_eq_add hD (by omega)]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
      show q + (r + 1) - 1 = q + r by omega]
    ring

/-- Each low residue gives one carry weight for all choices of the next high digit. -/
private theorem exists_log_digitBlockResidueCount_succ (hq : 0 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {j n : ℕ} (hn : n < q ^ j) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r < q,
      Real.log (digitBlockResidueCount q D (j + 1) (n + q ^ j * r)) =
        Real.log (digitBlockResidueCount q D j n) + Real.log (digitResidueMixture q D θ r) := by
  let A : ℝ := sumRep (digitBlock q D j : Set ℕ) n
  let B : ℝ := sumRep (digitBlock q D j : Set ℕ) (q ^ j + n)
  let P (r : ℕ) : ℝ := (digitResiduePairs q D r).card
  have hA : 0 < A := Nat.cast_pos.mpr (one_le_sumRep_digitBlock hq hcover hn)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hAB : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  have hC : (digitBlockResidueCount q D j n : ℝ) = A + B := by
    dsimp only [digitBlockResidueCount, A, B]
    rw [card_digitResiduePairs_eq_add (digitBlock_subset_range hD _) hn, Nat.cast_add]
  let θ := A / (A + B)
  have hθ : 0 < θ := div_pos hA hAB
  have hθ' : θ ≤ 1 := (div_le_one hAB).mpr (le_add_of_nonneg_right hB)
  have hθA : (A + B) * θ = A := by dsimp [θ]; field_simp
  have hθB : (A + B) * (1 - θ) = B := by rw [mul_sub, mul_one, hθA]; ring
  refine ⟨θ, ⟨hθ.le, hθ'⟩, ?_⟩
  intro r hr
  have hP : 0 < P r := by
    apply Nat.cast_pos.mpr
    rw [card_digitResiduePairs_eq_add hD hr]
    exact (one_le_sumRep_digit hcover hr).trans (Nat.le_add_right _ _)
  have hfactor : (digitBlockResidueCount q D (j + 1) (n + q ^ j * r) : ℝ) =
      (A + B) * (θ * P r + (1 - θ) * P ((r + q - 1) % q)) := by
    rw [digitBlockResidueCount_succ hD hn hr, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      mul_add, ← mul_assoc, hθA, ← mul_assoc, hθB]
  rw [hC, hfactor, Real.log_mul hAB.ne' (add_pos_of_pos_of_nonneg (mul_pos hθ hP)
    (mul_nonneg (sub_nonneg.mpr hθ') (Nat.cast_nonneg _))).ne']
  rfl

/-- An upper bound on the mean log mixture is an upper bound per digit at every block length. -/
private theorem digitBlockLogMean_le_of_mixture (hq : 0 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {H : ℝ}
    (hmean : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) /
      q ≤ H) (k : ℕ) : digitBlockLogMean q D k ≤ (k : ℝ) * H := by
  let C (j n : ℕ) : ℝ := digitBlockResidueCount q D j n
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have high_digit (j n : ℕ) (hn : n < q ^ j) :
      ∑ r ∈ range q, Real.log (C (j + 1) (n + q ^ j * r)) ≤ q * (Real.log (C j n) + H) := by
    obtain ⟨θ, hθ, hlog⟩ := exists_log_digitBlockResidueCount_succ hq hD hcover hn
    calc
      _ = ∑ r ∈ range q, (Real.log (C j n) + Real.log (digitResidueMixture q D θ r)) :=
        sum_congr rfl fun r hr => hlog r (mem_range.mp hr)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add]
        apply add_le_add_right
        simpa only [mul_comm H] using (div_le_iff₀ hqR).mp (hmean θ hθ)
  have total (j : ℕ) : ∑ n ∈ range (q ^ j), Real.log (C j n) ≤ (q : ℝ) ^ j * (j * H) := by
    induction j with
    | zero => simp [C, digitBlockResidueCount, digitResiduePairs, digitBlock, filter_singleton]
    | succ j ih =>
      calc
        _ = ∑ n ∈ range (q ^ j), ∑ r ∈ range q, Real.log (C (j + 1) (n + q ^ j * r)) := by
          rw [pow_succ' q j, sum_range_mul_radix, sum_comm]
        _ ≤ ∑ n ∈ range (q ^ j), q * (Real.log (C j n) + H) :=
          sum_le_sum fun n hn => high_digit j n (mem_range.mp hn)
        _ = (q : ℝ) * ((∑ n ∈ range (q ^ j), Real.log (C j n)) + (q : ℝ) ^ j * H) := by
          rw [← mul_sum, sum_add_distrib]
          simp
        _ ≤ (q : ℝ) * ((q : ℝ) ^ j * (j * H) + (q : ℝ) ^ j * H) :=
          mul_le_mul_of_nonneg_left (add_le_add_left ih _) hqR.le
        _ = _ := by rw [Nat.cast_succ, pow_succ]; ring
  -- An ordinary block representation is one of the pairs counted at its residue.
  obtain ⟨a, ha, b, _, hab⟩ := hcover 0 hq
  have h0 : 0 ∈ D := (show a = 0 by omega) ▸ ha
  apply (div_le_iff₀ (pow_pos hqR k)).mpr
  calc
    _ ≤ ∑ n ∈ range (q ^ k), Real.log (C k n) := by
      apply sum_le_sum
      intro n hn
      have hn := mem_range.mp hn
      rw [sumRep_digitFamily_eq_block_of_lt hq h0 hn]
      apply Real.log_le_log (Nat.cast_pos.mpr (one_le_sumRep_digitBlock hq hcover hn))
      dsimp only [C, digitBlockResidueCount]
      rw [card_digitResiduePairs_eq_add (digitBlock_subset_range hD k) hn]
      exact_mod_cast Nat.le_add_right _ _
    _ ≤ _ := (total k).trans_eq (mul_comm _ _)

/-- One positive deficit per digit works at every block length for a proper covering alphabet. -/
theorem exists_digitBlockLogMean_card_gap (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, digitBlockLogMean q D k ≤
      (k : ℝ) * (2 * Real.log D.card - Real.log q - δ) := by
  obtain ⟨δ, hδ, hmean⟩ := exists_digitResidueMixture_log_gap hq hD hcover hproper
  exact ⟨δ, hδ, digitBlockLogMean_le_of_mixture (by omega) hD hcover hmean⟩

/-- The alphabet-size bound for the typical exponent is strict for every proper covering alphabet. -/
theorem digitLogExponent_lt_card (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    digitLogExponent q D < (2 * Real.log D.card - Real.log q) / Real.log q := by
  obtain ⟨δ, hδ, hmean⟩ := exists_digitBlockLogMean_card_gap hq hD hcover hproper
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  calc
    digitLogExponent q D ≤ (2 * Real.log D.card - Real.log q - δ) / Real.log q := by
      apply le_of_tendsto (tendsto_digitBlockLogMean_div hq hD hcover)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      change digitBlockLogMean q D k / ((k : ℝ) * Real.log q) ≤ _
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hlog.le
      exact (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k : ℝ))).mpr
        ((hmean k).trans_eq (mul_comm _ _))
    _ < _ := div_lt_div_of_pos_right (sub_lt_self _ hδ) hlog

/-- Among covering alphabets, equality in the alphabet-size bound characterizes the full alphabet. -/
theorem digitLogExponent_eq_card_iff (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    digitLogExponent q D = (2 * Real.log D.card - Real.log q) / Real.log q ↔ D = range q := by
  constructor
  · intro heq
    by_contra hproper
    exact (digitLogExponent_lt_card hq hD hcover hproper).ne heq
  · rintro rfl
    rw [digitLogExponent_range hq, card_range, show 2 * Real.log q - Real.log q = Real.log q by ring,
      div_self (Real.log_pos (by exact_mod_cast hq)).ne']

end ErdosSwarm.Erdos28Windows
