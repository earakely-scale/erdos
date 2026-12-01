import ErdosSwarm.Erdos69
import ErdosSwarm.Erdos69CRT

/-!
# Mean of the overlap correction

For a progression with step coprime to the dilation, each prime factor appears
in at most one residue class. Counting these classes bounds the overlap
correction in the rationality argument.
-/

namespace ErdosSwarm.Erdos69

private theorem cast_card_inter_primeFactors {a n : ℕ} (hn : n ≠ 0) :
    ((a.primeFactors ∩ n.primeFactors).card : ℝ) =
      ∑ p ∈ a.primeFactors, if p ∣ n then (1 : ℝ) else 0 := by
  have hfilter : a.primeFactors ∩ n.primeFactors = a.primeFactors.filter (· ∣ n) := by
    ext p
    by_cases hp : p ∈ a.primeFactors
    · simp [hp, hn, Nat.mem_primeFactors, (Nat.mem_primeFactors.mp hp).1]
    · simp [hp]
  rw [hfilter, Finset.card_filter]
  push_cast
  rfl

private theorem sum_affine_indicator_le {p b d M : ℕ} (hc : p.Coprime d) :
    (∑ t ∈ Finset.range M, if p ∣ b + d * t then (1 : ℝ) else 0) ≤ (M : ℝ) / p + 1 := by
  have h : (((Finset.range M).filter fun t ↦ p ∣ b + d * t).card : ℝ) ≤
      ((M / p : ℕ) : ℝ) + 1 := by exact_mod_cast affine_dvd_count_le (b := b) (M := M) hc
  have hsum : (∑ t ∈ Finset.range M, if p ∣ b + d * t then (1 : ℝ) else 0) =
      (((Finset.range M).filter fun t ↦ p ∣ b + d * t).card : ℝ) := by
    simp
  rw [hsum]
  exact h.trans (by gcongr; exact Nat.cast_div_le)

/-- Sum of corrections on an affine progression with step coprime to the dilation. -/
theorem sum_overlapTail_le {a b d M : ℕ} (hb : 0 < b) (hc : a.Coprime d) :
    (∑ t ∈ Finset.range M, overlapTail a (b + d * t)) ≤
      2 * ∑ p ∈ a.primeFactors, ((M : ℝ) / p + 1) := by
  let f (t k : ℕ) : ℝ := ((a.primeFactors ∩ (k + (b + d * t)).primeFactors).card : ℝ) / 2 ^ k
  let C : ℝ := ∑ p ∈ a.primeFactors, ((M : ℝ) / p + 1)
  have hf (t : ℕ) : Summable (f t) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) _
      (summable_div_two_pow (a.primeFactors.card : ℝ))
    intro k
    dsimp [f]
    have hcard : (a.primeFactors ∩ (k + (b + d * t)).primeFactors).card ≤ a.primeFactors.card :=
      Finset.card_le_card Finset.inter_subset_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hpt (k : ℕ) : (∑ t ∈ Finset.range M, f t k) ≤ C / 2 ^ k := by
    have hcard (t : ℕ) :
        ((a.primeFactors ∩ (k + (b + d * t)).primeFactors).card : ℝ) =
          ∑ p ∈ a.primeFactors, if p ∣ k + b + d * t then (1 : ℝ) else 0 := by
      simpa only [Nat.add_assoc] using
        (cast_card_inter_primeFactors (a := a) (n := k + (b + d * t)) (by omega))
    simp only [f, hcard, ← Finset.sum_div]
    rw [Finset.sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro p hp
    exact sum_affine_indicator_le (hc.of_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
  change (∑ t ∈ Finset.range M, ∑' k, f t k) ≤ 2 * C
  rw [← Summable.tsum_finsetSum (fun t _ ↦ hf t), ← tsum_div_two_pow C]
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg (fun t _ ↦ by dsimp [f]; positivity)) hpt (summable_div_two_pow C)
  exact hs.tsum_le_tsum hpt (summable_div_two_pow C)

end ErdosSwarm.Erdos69
