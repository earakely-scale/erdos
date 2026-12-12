import ErdosSwarm.Erdos28BaseFiveCarry

/-!
# Renewal formula for the base-five representation counts in Erdős #28

For the alphabet `{0, 1, 3}`, a high digit of three or four sends the pair of
representation counts to a positive multiple of `(1, 0)`. A function invariant
under positive rescaling therefore forgets the digits before that reset.
Summing according to the number of digits since the last reset gives an exact
formula at every block length and a convergent series with explicit tail bounds.
The suffix expansion is the one used in `experiments/erdos28/base-five-exponent/`.
-/

namespace ErdosSwarm.Erdos28Windows

open Filter Finset
open scoped Topology

/-- A function of the two carry counts that depends only on their ratio. -/
def BaseFiveScaleInvariant (f : ℕ × ℕ → ℝ) : Prop :=
  ∀ c a b : ℕ, 0 < c → f (c * a, c * b) = f (a, b)

/-- Contribution of the three possible next digits that do not reset every carry pair.
Each digit still has weight one fifth. -/
noncomputable def baseFiveSuffixOp (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (∑ r ∈ range 3, f (baseFiveStep r p)) / 5

/-- Contribution from a suffix of length `j` containing only zero, one and two. -/
noncomputable def baseFiveSuffixTerm (f : ℕ × ℕ → ℝ) (j : ℕ) : ℝ :=
  ((baseFiveSuffixOp^[j]) f) (1, 0)

/-- Mean of a function of the carry pair over all targets of length `k`. -/
noncomputable def baseFiveCarryMean (f : ℕ × ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ range (5 ^ k), f (baseFivePair k n)) / (5 : ℝ) ^ k

private theorem suffixOp_invariant {f : ℕ × ℕ → ℝ} (hf : BaseFiveScaleInvariant f) :
    BaseFiveScaleInvariant (baseFiveSuffixOp f) := by
  intro c a b hc
  unfold baseFiveSuffixOp
  congr 1
  apply sum_congr rfl
  intro r hr
  have hr := mem_range.mp hr
  have scale : baseFiveStep r (c * a, c * b) =
      (c * (baseFiveStep r (a, b)).1, c * (baseFiveStep r (a, b)).2) := by
    interval_cases r <;> simp [baseFiveStep, Nat.mul_add, Nat.mul_left_comm]
  rw [scale, hf c _ _ hc]

private theorem sum_baseFiveStep {f : ℕ × ℕ → ℝ} (hf : BaseFiveScaleInvariant f)
    {a b : ℕ} (ha : 0 < a) :
    ∑ r ∈ range 5, f (baseFiveStep r (a, b)) = 5 * baseFiveSuffixOp f (a, b) + 2 * f (1, 0) := by
  have reset (c : ℕ) (hc : 0 < c) : f (c, 0) = f (1, 0) := by
    simpa using hf c 1 0 hc
  rw [sum_range_succ (n := 4), sum_range_succ (n := 3)]
  rw [show baseFiveStep 3 (a, b) = (2 * a + b, 0) from rfl,
    show baseFiveStep 4 (a, b) = (2 * a + 2 * b, 0) from rfl,
    reset (2 * a + b) (by omega), reset (2 * a + 2 * b) (by omega)]
  unfold baseFiveSuffixOp
  ring

private theorem baseFiveCarryMean_succ {f : ℕ × ℕ → ℝ} (hf : BaseFiveScaleInvariant f) (k : ℕ) :
    baseFiveCarryMean f (k + 1) = baseFiveCarryMean (baseFiveSuffixOp f) k + (2 / 5) * f (1, 0) := by
  have split : ∑ n ∈ range (5 ^ (k + 1)), f (baseFivePair (k + 1) n) =
      ∑ n ∈ range (5 ^ k), (5 * baseFiveSuffixOp f (baseFivePair k n) + 2 * f (1, 0)) := by
    rw [pow_succ' 5 k, sum_range_mul_radix, sum_comm]
    apply sum_congr rfl
    intro n hn
    have hn := mem_range.mp hn
    have ha : 0 < (baseFivePair k n).1 :=
      one_le_sumRep_digitBlock (by decide : 0 < 5) (by decide) hn
    calc
      _ = ∑ r ∈ range 5, f (baseFiveStep r (baseFivePair k n)) :=
        sum_congr rfl fun r hr => congrArg f (baseFivePair_succ hn (mem_range.mp hr))
      _ = _ := sum_baseFiveStep hf ha
  unfold baseFiveCarryMean
  rw [split, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_succ]
  field_simp

/-- Decompose a uniform block by the last occurrence of three or four. The first term covers
blocks with no reset, including the empty block. -/
theorem baseFiveCarryMean_eq_suffix {f : ℕ × ℕ → ℝ} (hf : BaseFiveScaleInvariant f) (k : ℕ) :
    baseFiveCarryMean f k = baseFiveSuffixTerm f k +
      (2 / 5) * ∑ j ∈ range k, baseFiveSuffixTerm f j := by
  induction k generalizing f with
  | zero => simp [baseFiveCarryMean, baseFiveSuffixTerm, baseFivePair_zero]
  | succ k ih =>
    rw [baseFiveCarryMean_succ hf, ih (suffixOp_invariant hf), sum_range_succ']
    simp only [baseFiveSuffixTerm, Function.iterate_succ_apply, Function.iterate_zero_apply]
    ring

private theorem suffixOp_mem {f : ℕ × ℕ → ℝ} {L U : ℝ}
    (hb : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) {p : ℕ × ℕ} (hp : 0 < p.1) :
    baseFiveSuffixOp f p ∈ Set.Icc ((3 / 5) * L) ((3 / 5) * U) := by
  have bounds (r : ℕ) (hr : r ∈ range 3) := by
    apply hb (baseFiveStep r p)
    have hr := mem_range.mp hr
    interval_cases r <;> simp [baseFiveStep] <;> omega
  have hlo := sum_le_sum fun r hr => (bounds r hr).1
  have hhi := sum_le_sum fun r hr => (bounds r hr).2
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hlo hhi
  unfold baseFiveSuffixOp
  constructor <;> linarith

/-- The mass of all possible length-`j` suffixes is `(3/5)^j`. Only states with a positive
ordinary count enter the estimate. -/
theorem baseFiveSuffixTerm_mem {f : ℕ × ℕ → ℝ} {L U : ℝ}
    (hb : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) (j : ℕ) :
    baseFiveSuffixTerm f j ∈ Set.Icc ((3 / 5 : ℝ) ^ j * L) ((3 / 5 : ℝ) ^ j * U) := by
  have allStates (i : ℕ) (p : ℕ × ℕ) (hp : 0 < p.1) :
      ((baseFiveSuffixOp^[i]) f) p ∈ Set.Icc ((3 / 5 : ℝ) ^ i * L) ((3 / 5 : ℝ) ^ i * U) := by
    induction i generalizing p with
    | zero => simpa using hb p hp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      simpa only [pow_succ', mul_assoc] using suffixOp_mem ih hp
  exact allStates j (1, 0) (by decide)

/-- Absolute convergence of the suffix contributions for any bounded function on the
positive states. -/
theorem summable_baseFiveSuffixTerm {f : ℕ × ℕ → ℝ} {L U : ℝ}
    (hb : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) : Summable (baseFiveSuffixTerm f) := by
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
  apply (hgeo.mul_right (max (-L) U)).of_norm_bounded
  intro j
  obtain ⟨hl, hu⟩ := baseFiveSuffixTerm_mem hb j
  have hpos : 0 ≤ (3 / 5 : ℝ) ^ j := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (le_max_left (-L) U) hpos
    linarith
  · exact hu.trans (mul_le_mul_of_nonneg_left (le_max_right (-L) U) hpos)

/-- The limiting carry mean is the sum of the contributions after the last reset. -/
theorem tendsto_baseFiveCarryMean {f : ℕ × ℕ → ℝ} {L U : ℝ} (hf : BaseFiveScaleInvariant f)
    (hb : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) :
    Tendsto (baseFiveCarryMean f) atTop (𝓝 ((2 / 5) * ∑' j, baseFiveSuffixTerm f j)) := by
  have hs := summable_baseFiveSuffixTerm hb
  have h := hs.tendsto_atTop_zero.add
    ((tendsto_const_nhds (x := (2 / 5 : ℝ))).mul hs.hasSum.tendsto_sum_nat)
  simpa only [zero_add, ← baseFiveCarryMean_eq_suffix hf] using h

/-- At depth `m` the uncomputed tail has mass `(3/5)^m`. -/
theorem baseFiveSuffixSeries_mem {f : ℕ × ℕ → ℝ} {L U : ℝ}
    (hb : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) (m : ℕ) :
    (2 / 5) * ∑' j, baseFiveSuffixTerm f j ∈ Set.Icc
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm f j + (3 / 5 : ℝ) ^ m * L)
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm f j + (3 / 5 : ℝ) ^ m * U) := by
  have hs := summable_baseFiveSuffixTerm hb
  have ht := (summable_nat_add_iff m).mpr hs
  have hgeo : HasSum (fun j : ℕ => (3 / 5 : ℝ) ^ j) (5 / 2) := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num) using 1
    norm_num
  have tail (c : ℝ) : HasSum (fun j : ℕ => (3 / 5 : ℝ) ^ (j + m) * c)
      ((5 / 2) * ((3 / 5 : ℝ) ^ m * c)) := by
    simpa only [pow_add, mul_assoc] using hgeo.mul_right ((3 / 5 : ℝ) ^ m * c)
  have lo := (tail L).summable.tsum_le_tsum (fun j => (baseFiveSuffixTerm_mem hb (j + m)).1) ht
  have hi := ht.tsum_le_tsum (fun j => (baseFiveSuffixTerm_mem hb (j + m)).2) (tail U).summable
  rw [(tail L).tsum_eq] at lo
  rw [(tail U).tsum_eq] at hi
  rw [← hs.sum_add_tsum_nat_add m]
  constructor <;> linarith

end ErdosSwarm.Erdos28Windows
