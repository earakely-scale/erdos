import ErdosSwarm.Erdos28StrictAlphabetSize
import ErdosSwarm.Erdos28DigitCarryMixture

/-!
# Base-five carry transitions for the digit alphabet `{0, 1, 3}` (Erdős #28)

Let `Q = 5^k`. For `n < Q` write `A` and `B` for the ordered representation counts of `n` and
`Q + n` by two words of `digitBlock 5 {0, 1, 3} k`. Prepending the high digit `r < 5` to the
target replaces `(A, B)` by `(A, 2B)`, `(2A + B, A)`, `(A + 2B, B)`, `(2A + B, 0)` or
`(2A + 2B, 0)`. The digits `3` and `4` therefore clear the overflow count.

With `u = θ(1 - θ)` the five carry mixtures multiply to `2(2 + u)(3 + 4u)`. So for `θ ∈ [0, 1]`
their logarithms sum to a value between `log 12` and `log 18`. The lower value occurs exactly at
`θ ∈ {0, 1}` and the upper value exactly at `θ = 1/2`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Split a target by its high digit `t` above `k` low digits. A low sum of `n` leaves `t` for
the high digits, and a low sum of `q^k + n` leaves `t - 1`. -/
theorem sumRep_digitBlock_succ_high {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) {k n : ℕ}
    (hn : n < q ^ k) (t : ℕ) :
    sumRep (digitBlock q D (k + 1) : Set ℕ) (q ^ k * t + n) =
      sumRep (digitBlock q D k : Set ℕ) n * sumRep (D : Set ℕ) t +
      (if t = 0 then 0 else sumRep (digitBlock q D k : Set ℕ) (q ^ k + n) *
        sumRep (D : Set ℕ) (t - 1)) := by
  have hQ : 0 < q ^ k := by omega
  have hblock : digitBlock q D (k + 1) =
      image₂ (fun a d => q ^ k * a + d) D (digitBlock q D k) := by
    rw [Nat.add_comm k 1, digitBlock_add_length]
    simp [digitBlock]
  rw [hblock, sumRep_place_eq hQ (digitBlock_subset_range hD k) D t n hn]

/-- The representation counts of `n` and of `5^k + n` (one incoming overflow) by two words of
length `k` over the base-five digits `{0, 1, 3}`. -/
noncomputable def baseFivePair (k n : ℕ) : ℕ × ℕ :=
  (sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n,
    sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) (5 ^ k + n))

/-- The transition for the high digit `r`, in increasing order of `r < 5`. -/
def baseFiveStep (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match r with
  | 0 => (p.1, 2 * p.2)
  | 1 => (2 * p.1 + p.2, p.1)
  | 2 => (p.1 + 2 * p.2, p.2)
  | 3 => (2 * p.1 + p.2, 0)
  | _ => (2 * p.1 + 2 * p.2, 0)

private theorem sumRep_baseFive (t : ℕ) :
    sumRep (({0, 1, 3} : Finset ℕ) : Set ℕ) t = cnt {0, 1, 3} t :=
  (cnt_eq_sumRep _ _).symm

/-- The five base-five carry transitions for the digits `{0, 1, 3}`. -/
theorem baseFivePair_succ {k n r : ℕ} (hn : n < 5 ^ k) (hr : r < 5) :
    baseFivePair (k + 1) (n + 5 ^ k * r) = baseFiveStep r (baseFivePair k n) := by
  have hD : ({0, 1, 3} : Finset ℕ) ⊆ range 5 := by decide
  have h₁ : n + 5 ^ k * r = 5 ^ k * r + n := by ring
  have h₂ : 5 ^ (k + 1) + (n + 5 ^ k * r) = 5 ^ k * (5 + r) + n := by ring
  simp only [baseFivePair]
  rw [h₁, ← h₁, h₂, sumRep_digitBlock_succ_high hD hn, h₁,
    sumRep_digitBlock_succ_high hD hn, sumRep_baseFive, sumRep_baseFive, sumRep_baseFive,
    sumRep_baseFive]
  generalize sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n = A
  generalize sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) (5 ^ k + n) = B
  have c0 : cnt {0, 1, 3} 0 = 1 := by decide
  have c1 : cnt {0, 1, 3} 1 = 2 := by decide
  have c2 : cnt {0, 1, 3} 2 = 1 := by decide
  have c3 : cnt {0, 1, 3} 3 = 2 := by decide
  have c4 : cnt {0, 1, 3} 4 = 2 := by decide
  have c5 : cnt {0, 1, 3} 5 = 0 := by decide
  have c6 : cnt {0, 1, 3} 6 = 1 := by decide
  have c7 : cnt {0, 1, 3} 7 = 0 := by decide
  have c8 : cnt {0, 1, 3} 8 = 0 := by decide
  have c9 : cnt {0, 1, 3} 9 = 0 := by decide
  interval_cases r <;> simp [baseFiveStep, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] <;> ring

/-- The empty block: `0` has one representation and the overflow target `1` has none. -/
theorem baseFivePair_zero : baseFivePair 0 0 = (1, 0) := by
  simp only [baseFivePair, digitBlock, pow_zero, Nat.add_zero, ← cnt_eq_sumRep]
  decide

/-- The digits `3` and `4` clear the overflow count. -/
theorem baseFivePair_succ_snd_eq_zero {k n r : ℕ} (hn : n < 5 ^ k) (hr : r = 3 ∨ r = 4) :
    (baseFivePair (k + 1) (n + 5 ^ k * r)).2 = 0 := by
  rcases hr with rfl | rfl <;> rw [baseFivePair_succ hn (by norm_num)] <;> rfl

private theorem card_baseFive_pairs :
    (digitResiduePairs 5 {0, 1, 3} 0).card = 1 ∧ (digitResiduePairs 5 {0, 1, 3} 1).card = 3 ∧
      (digitResiduePairs 5 {0, 1, 3} 2).card = 1 ∧ (digitResiduePairs 5 {0, 1, 3} 3).card = 2 ∧
      (digitResiduePairs 5 {0, 1, 3} 4).card = 2 := by
  decide

/-- The five base-five carry mixtures for the digits `{0, 1, 3}`. -/
theorem digitResidueMixture_baseFive (θ : ℝ) :
    digitResidueMixture 5 {0, 1, 3} θ 0 = 2 - θ ∧ digitResidueMixture 5 {0, 1, 3} θ 1 = 1 + 2 * θ ∧
      digitResidueMixture 5 {0, 1, 3} θ 2 = 3 - 2 * θ ∧
      digitResidueMixture 5 {0, 1, 3} θ 3 = 1 + θ ∧ digitResidueMixture 5 {0, 1, 3} θ 4 = 2 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := card_baseFive_pairs
  simp only [digitResidueMixture]
  norm_num [c0, c1, c2, c3, c4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- With `u = θ(1 - θ)`, the five carry mixtures multiply to `2(2 + u)(3 + 4u)`. -/
theorem prod_digitResidueMixture_baseFive (θ : ℝ) :
    ∏ r ∈ range 5, digitResidueMixture 5 {0, 1, 3} θ r =
      2 * (2 + θ * (1 - θ)) * (3 + 4 * (θ * (1 - θ))) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := digitResidueMixture_baseFive θ
  simp only [prod_range_succ, prod_range_zero, one_mul, m0, m1, m2, m3, m4]
  ring

private theorem sum_log_baseFive_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) =
      Real.log (2 * (2 + θ * (1 - θ)) * (3 + 4 * (θ * (1 - θ)))) := by
  rw [← prod_digitResidueMixture_baseFive, Real.log_prod]
  intro r hr
  exact (digitResidueMixture_pos (by norm_num) (by decide) hθ (mem_range.mp hr)).ne'

/-- For `θ ∈ [0, 1]` the logarithms of the five carry mixtures sum to a value between
`log 12` and `log 18`. -/
theorem sum_log_digitResidueMixture_baseFive {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.log 12 ≤ ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) ∧
      ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) ≤ Real.log 18 := by
  obtain ⟨h0, h1⟩ := hθ
  have hu : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
  have hu' : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  rw [sum_log_baseFive_eq ⟨h0, h1⟩]
  constructor
  · exact Real.log_le_log (by norm_num) (by nlinarith)
  · exact Real.log_le_log (by positivity) (by nlinarith)

/-- The lower bound `log 12` is attained exactly at `θ = 0` and `θ = 1`. -/
theorem sum_log_digitResidueMixture_baseFive_eq_log_twelve_iff {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) = Real.log 12 ↔
      θ = 0 ∨ θ = 1 := by
  obtain ⟨h0, h1⟩ := hθ
  have hu : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
  rw [sum_log_baseFive_eq ⟨h0, h1⟩, Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by norm_num))]
  constructor
  · intro h
    have hu0 : θ * (1 - θ) = 0 := by nlinarith
    rcases mul_eq_zero.mp hu0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- The upper bound `log 18` is attained exactly at `θ = 1/2`. -/
theorem sum_log_digitResidueMixture_baseFive_eq_log_eighteen_iff {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) = Real.log 18 ↔
      θ = 1 / 2 := by
  obtain ⟨h0, h1⟩ := hθ
  have hu : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
  rw [sum_log_baseFive_eq ⟨h0, h1⟩, Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by norm_num))]
  constructor
  · intro h
    have hq : (4 * (θ * (1 - θ)) - 1) * (θ * (1 - θ) + 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp hq with h' | h'
    · have : (θ - 1 / 2) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · nlinarith
  · rintro rfl
    norm_num

end ErdosSwarm.Erdos28Windows
