import ErdosSwarm.Erdos28BaseFiveCarry
import ErdosSwarm.Erdos28DigitBinomialCounts
import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# Small representation counts for the base-five digits `{0, 1, 3}`

Let `E_k(B)` count targets below `5^k` with at most `B` ordered representations.
The digits 1, 3 and 4 at least double the ordinary count. Among words avoiding
the digit 1, the overflow stays zero and precisely the digits 3 and 4 double it.
For caps between consecutive powers of two these facts give binomial lower and
upper bounds with the same exponential and polynomial orders in the block length.

At caps one and two the counts are exactly `2^k` and `(k+2) 2^k - 1`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Number of targets below `5^k` with at most `B` ordered representations by
two numbers whose base-five digits all lie in `{0, 1, 3}`. -/
noncomputable def baseFiveSmallCount (k B : ℕ) : ℕ :=
  ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ B).card

private def small (B : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 ≤ B then 1 else 0

private def pureSmall (B : ℕ) (p : ℕ × ℕ) : ℕ := if p.2 = 0 then small B p else 0

private noncomputable def mass (k : ℕ) (w : ℕ × ℕ → ℕ) : ℕ :=
  ∑ n ∈ range (5 ^ k), w (baseFivePair k n)

private def nextWeight (w : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  ∑ r ∈ range 5, w (baseFiveStep r p)

private theorem smallCount_eq_mass (k B : ℕ) : baseFiveSmallCount k B = mass k (small B) := by
  unfold baseFiveSmallCount mass small
  rw [sum_boole, Nat.cast_id]
  congr 1
  apply filter_congr
  intro n hn
  rw [sumRep_digitFamily_eq_block_of_lt (by decide : 0 < 5) (by decide) (mem_range.mp hn)]
  rfl

private theorem mass_zero (w : ℕ × ℕ → ℕ) : mass 0 w = w (1, 0) := by
  simp [mass, baseFivePair_zero]

private theorem mass_succ (k : ℕ) (w : ℕ × ℕ → ℕ) :
    mass (k + 1) w = mass k (nextWeight w) := by
  unfold mass nextWeight
  rw [pow_succ' 5 k, sum_range_mul_radix, sum_comm]
  apply sum_congr rfl
  intro n hn
  exact sum_congr rfl fun r hr => congrArg w (baseFivePair_succ (mem_range.mp hn) (mem_range.mp hr))

private theorem mass_mono {u v : ℕ × ℕ → ℕ} (k : ℕ)
    (h : ∀ a b : ℕ, 0 < a → u (a, b) ≤ v (a, b)) : mass k u ≤ mass k v := by
  refine sum_le_sum fun n hn => h _ _ ?_
  exact one_le_sumRep_digitBlock (by decide : 0 < 5) (by decide) (mem_range.mp hn)

private theorem mass_congr {u v : ℕ × ℕ → ℕ} (k : ℕ)
    (h : ∀ a b : ℕ, 0 < a → u (a, b) = v (a, b)) : mass k u = mass k v :=
  le_antisymm (mass_mono k fun a b ha => (h a b ha).le)
    (mass_mono k fun a b ha => (h a b ha).ge)

private theorem mass_linear (k c d : ℕ) (u v : ℕ × ℕ → ℕ) :
    mass k (fun p => c * u p + d * v p) = c * mass k u + d * mass k v := by
  simp only [mass, sum_add_distrib, ← mul_sum]

private theorem small_le_of_le {p q : ℕ × ℕ} {B C : ℕ} (h : p.1 ≤ B → q.1 ≤ C) :
    small B p ≤ small C q := by
  unfold small
  split_ifs <;> omega

private theorem small_succ_le (k B : ℕ) :
    mass (k + 1) (small B) ≤ 2 * mass k (small B) + 3 * mass k (small (B / 2)) := by
  rw [mass_succ, ← mass_linear]
  apply mass_mono
  intro a b _
  have h₁ : small B (baseFiveStep 1 (a, b)) ≤ small (B / 2) (a, b) :=
    small_le_of_le (by simp [baseFiveStep]; omega)
  have h₂ : small B (baseFiveStep 2 (a, b)) ≤ small B (a, b) :=
    small_le_of_le (by simp [baseFiveStep]; omega)
  have h₃ : small B (baseFiveStep 3 (a, b)) ≤ small (B / 2) (a, b) :=
    small_le_of_le (by simp [baseFiveStep]; omega)
  have h₄ : small B (baseFiveStep 4 (a, b)) ≤ small (B / 2) (a, b) :=
    small_le_of_le (by simp [baseFiveStep]; omega)
  simp only [nextWeight, sum_range_succ, sum_range_zero, zero_add]
  change small B (a, b) + _ + _ + _ + _ ≤ _
  omega

private theorem pureSmall_succ_ge (k B : ℕ) :
    2 * mass k (pureSmall B) + 2 * mass k (pureSmall (B / 2)) ≤ mass (k + 1) (pureSmall B) := by
  rw [mass_succ, ← mass_linear]
  apply mass_mono
  intro a b ha
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h : 2 * a ≤ B ↔ a ≤ B / 2 := by omega
    simp [nextWeight, sum_range_succ, baseFiveStep, pureSmall, small, h, ha.ne']
    split_ifs <;> omega
  · simp [pureSmall, hb.ne']

private theorem mass_small_zero (k : ℕ) : mass k (small 0) = 0 := by
  unfold mass
  apply sum_eq_zero
  intro n hn
  have ha : 0 < (baseFivePair k n).1 :=
    one_le_sumRep_digitBlock (by decide : 0 < 5) (by decide) (mem_range.mp hn)
  simp [small, ha.not_ge]

private theorem mass_small_le {k B l : ℕ} (hB : B < 2 ^ (l + 1)) :
    mass k (small B) ≤ digitBinomialMajorant 3 2 k l := by
  induction k generalizing B l with
  | zero =>
    rw [mass_zero, digitBinomialMajorant_zero_left]
    simp only [small]
    split <;> decide
  | succ k ih =>
    apply (small_succ_le k B).trans
    cases l with
    | zero =>
      have hz : B / 2 = 0 := by norm_num at hB; omega
      rw [hz, mass_small_zero, mul_zero, add_zero, digitBinomialMajorant_succ_zero]
      exact Nat.mul_le_mul_left 2 (ih hB)
    | succ l =>
      have hh : B / 2 < 2 ^ (l + 1) := by rw [pow_succ] at hB; omega
      rw [digitBinomialMajorant_succ_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (ih hB)) (Nat.mul_le_mul_left 3 (ih hh))

private theorem le_mass_pureSmall {k B l : ℕ} (hB : 2 ^ l ≤ B) :
    digitBinomialMajorant 2 2 k l ≤ mass k (pureSmall B) := by
  induction k generalizing B l with
  | zero =>
    have h : 1 ≤ B := (Nat.one_le_two_pow).trans hB
    simp [digitBinomialMajorant_zero_left, mass_zero, pureSmall, small, h]
  | succ k ih =>
    apply le_trans _ (pureSmall_succ_ge k B)
    cases l with
    | zero =>
      rw [digitBinomialMajorant_succ_zero]
      exact (Nat.mul_le_mul_left 2 (ih hB)).trans (Nat.le_add_right _ _)
    | succ l =>
      have hh : 2 ^ l ≤ B / 2 := by rw [pow_succ] at hB; omega
      rw [digitBinomialMajorant_succ_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (ih hB)) (Nat.mul_le_mul_left 2 (ih hh))

private theorem mass_pureSmall_le (k B : ℕ) : mass k (pureSmall B) ≤ mass k (small B) := by
  apply mass_mono
  intro a b _
  simp only [pureSmall]
  split <;> omega

/-- At cap level `l`, at most `l` digits can belong to `{1, 3, 4}`. Taking only
`3, 4` as doubling digits gives the lower bound. -/
theorem baseFiveSmallCount_bounds {B l : ℕ} (hlo : 2 ^ l ≤ B) (hhi : B < 2 ^ (l + 1)) (k : ℕ) :
    digitBinomialMajorant 2 2 k l ≤ baseFiveSmallCount k B ∧
      baseFiveSmallCount k B ≤ digitBinomialMajorant 3 2 k l := by
  rw [smallCount_eq_mass]
  exact ⟨(le_mass_pureSmall hlo).trans (mass_pureSmall_le k B), mass_small_le hhi⟩

/-- Exactly `2^k` targets have one ordered representation. -/
theorem baseFiveSmallCount_one (k : ℕ) : baseFiveSmallCount k 1 = 2 ^ k := by
  obtain ⟨hl, hu⟩ := baseFiveSmallCount_bounds (B := 1) (l := 0) (by decide) (by decide) k
  simpa [digitBinomialMajorant_zero_right] using le_antisymm hu hl

private theorem mass_pureSmall_one (k : ℕ) : mass k (pureSmall 1) = 2 ^ k := by
  apply le_antisymm
  · rw [← baseFiveSmallCount_one k, smallCount_eq_mass]
    exact mass_pureSmall_le k 1
  · simpa only [digitBinomialMajorant_zero_right] using
      (le_mass_pureSmall (k := k) (B := 1) (l := 0) (by decide))

/-- At cap two, a positive overflow can survive only a zero digit. A digit one
creates a positive overflow within the cap precisely from the state `(1, 0)`. -/
private theorem nextWeight_two (a b : ℕ) (ha : 0 < a) :
    nextWeight (pureSmall 2) (a, b) = 2 * pureSmall 2 (a, b) + 2 * pureSmall 1 (a, b) ∧
    nextWeight (small 2) (a, b) = small 2 (a, b) + pureSmall 2 (a, b) + 3 * pureSmall 1 (a, b) := by
  simp only [nextWeight, sum_range_succ, sum_range_zero, zero_add]
  rcases eq_or_ne b 0 with rfl | hb
  · have h : 2 * a ≤ 2 ↔ a ≤ 1 := by omega
    simp [baseFiveStep, pureSmall, small, h, ha.ne']
    split_ifs <;> omega
  · have h₁ : ¬ 2 * a + b ≤ 2 := by omega
    have h₂ : ¬ a + 2 * b ≤ 2 := by omega
    have h₄ : ¬ 2 * a + 2 * b ≤ 2 := by omega
    simp [baseFiveStep, pureSmall, small, hb, ha.ne', h₁, h₂, h₄]

private theorem mass_pureSmall_two (k : ℕ) : mass k (pureSmall 2) = (k + 1) * 2 ^ k := by
  induction k with
  | zero => simp [mass_zero, pureSmall, small]
  | succ k ih =>
    rw [mass_succ, mass_congr (v := fun p => 2 * pureSmall 2 p + 2 * pureSmall 1 p) k
      (fun a b ha => (nextWeight_two a b ha).1),
      mass_linear, ih, mass_pureSmall_one, pow_succ]
    ring

/-- The number of targets with at most two ordered representations is
`(k+2) 2^k - 1`, including the empty block. -/
theorem baseFiveSmallCount_two (k : ℕ) : baseFiveSmallCount k 2 + 1 = (k + 2) * 2 ^ k := by
  rw [smallCount_eq_mass]
  induction k with
  | zero => simp [mass_zero, small]
  | succ k ih =>
    rw [mass_succ, mass_congr (v := fun p => small 2 p + pureSmall 2 p + 3 * pureSmall 1 p) k
      (fun a b ha => (nextWeight_two a b ha).2)]
    have dist : mass k (fun p => small 2 p + pureSmall 2 p + 3 * pureSmall 1 p) =
        mass k (small 2) + mass k (pureSmall 2) + 3 * mass k (pureSmall 1) := by
      simp only [mass, sum_add_distrib, ← mul_sum]
    rw [dist, mass_pureSmall_two, mass_pureSmall_one, pow_succ]
    calc
      _ = (mass k (small 2) + 1) + (k + 1) * 2 ^ k + 3 * 2 ^ k := by omega
      _ = _ := by rw [ih]; ring

/-- Compute the count directly from the five digit transitions, starting at the
empty block. This finite expression also applies to cap zero. -/
theorem baseFiveSmallCount_eq_iterate (k B : ℕ) :
    baseFiveSmallCount k B =
      ((fun (w : ℕ × ℕ → ℕ) p => ∑ r ∈ range 5, w (baseFiveStep r p))^[k])
        (fun p => if p.1 ≤ B then 1 else 0) (1, 0) := by
  have eval (j : ℕ) (w : ℕ × ℕ → ℕ) : mass j w = ((nextWeight^[j]) w) (1, 0) := by
    induction j generalizing w with
    | zero => exact mass_zero w
    | succ j ih => rw [mass_succ, ih, Function.iterate_succ_apply]
  exact (smallCount_eq_mass k B).trans (eval k (small B))

end ErdosSwarm.Erdos28Windows
