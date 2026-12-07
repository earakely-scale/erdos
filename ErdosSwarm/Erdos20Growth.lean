import ErdosSwarm.Erdos20TwentyTriples
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential growth of sunflower-free families

For `k ≥ 2` and `n ≥ 1`, the largest size of a rank-`n` family with no `k`-petal
sunflower is `f n k - 1`. For fixed `k`, the `n`th roots converge in the extended
nonnegative reals. Fekete's block argument uses the product bound to combine `n / d`
blocks of rank `d`, with rank-one families filling the remainder.
-/

namespace ErdosSwarm.Erdos20

open _root_.Erdos20 (f)
open Filter
open scoped ENNReal NNReal Topology

/-- The `n`th root of the predecessor of the sunflower threshold, with subtraction in `ℕ`. -/
noncomputable def rankRoot (n k : ℕ) : ℝ≥0∞ :=
  ((f n k - 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))

/-- The supremum of the positive-rank roots for a fixed petal count. -/
noncomputable def growthRate (k : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ+, rankRoot n k

theorem rankRoot_le_growthRate (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    rankRoot n k ≤ growthRate k :=
  le_iSup (fun d : ℕ+ ↦ rankRoot d k) ⟨n, hn⟩

private theorem pred_f_le_of_rank_le {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk : 2 ≤ k) :
    f a k - 1 ≤ f b k - 1 := by
  have hpad : 1 ≤ f 1 k - 1 := by rw [f_one hk]; omega
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    exact ih.trans ((Nat.le_mul_of_pos_right _ hpad).trans
      (pred_f_mul_le_pred_f_add (ha.trans hb) le_rfl hk))

private theorem tendsto_block_root (a d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (a : ℝ≥0∞) ^ ((n / d : ℕ) / (n : ℝ))) atTop
      (𝓝 ((a : ℝ≥0∞) ^ (1 / (d : ℝ)))) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
    simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1 / (d : ℝ) by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_const_nhds (x := (a : ℝ≥0))).nnrpow hratio (.inr (by positivity))
  simpa (disch := positivity) only [Function.comp_def, ENNReal.coe_rpow_of_nonneg,
    ENNReal.coe_natCast] using (ENNReal.continuous_coe.tendsto _).comp hpow

/-- The positive-rank roots converge to their supremum, including when it is infinite. -/
theorem tendsto_rankRoot {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n ↦ rankRoot n k) atTop (𝓝 (growthRate k)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hd⟩ := lt_iSup_iff.mp (show b < ⨆ d : ℕ+, rankRoot d k from hb)
    have hlim := tendsto_block_root (f d k - 1) d d.pos
    filter_upwards [hlim.eventually_const_lt hd, eventually_ge_atTop (d : ℕ)] with n hlt hn
    have hq := Nat.div_pos hn d.pos
    have hblocks := (pred_f_pow_le_pred_f_mul d.pos hk hq).trans
      (pred_f_le_of_rank_le (Nat.mul_pos d.pos hq) (Nat.mul_div_le n d) hk)
    apply hlt.trans_le
    rw [rankRoot, ← mul_one_div, ENNReal.rpow_natCast_mul]
    exact ENNReal.rpow_le_rpow (by exact_mod_cast hblocks) (by positivity)
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (rankRoot_le_growthRate k hn).trans_lt hb

/-- A natural base `C` bounds the growth rate exactly when `C ^ n` bounds every
positive-rank family size `f n k - 1`. -/
theorem growthRate_le_natCast_iff {k C : ℕ} :
    growthRate k ≤ C ↔ ∀ n ≥ 1, f n k - 1 ≤ C ^ n := by
  have hroot (n : ℕ) (hn : 1 ≤ n) : rankRoot n k ≤ C ↔ f n k - 1 ≤ C ^ n := by
    rw [rankRoot, one_div, ENNReal.rpow_inv_le_iff (Nat.cast_pos.mpr hn), ENNReal.rpow_natCast]
    norm_cast
  constructor
  · intro h n hn
    exact (hroot n hn).mp ((rankRoot_le_growthRate k hn).trans h)
  · intro h
    exact iSup_le fun n : ℕ+ ↦ (hroot n n.pos).mpr (h n n.pos)

/-- Finiteness of the growth rate is equivalent to a uniform exponential bound. -/
theorem growthRate_lt_top_iff (k : ℕ) :
    growthRate k < ⊤ ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 1, f n k - 1 ≤ C ^ n := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt h.ne
    exact ⟨C, Nat.cast_pos.mp (zero_le.trans_lt hC), growthRate_le_natCast_iff.mp hC.le⟩
  · rintro ⟨C, _, hC⟩
    exact (growthRate_le_natCast_iff.mpr hC).trans_lt (ENNReal.natCast_lt_top C)

/-- Two distinct sets form a sunflower, giving growth rate one for two petals. -/
theorem growthRate_two : growthRate 2 = 1 := by
  have htwo (n : ℕ) : f n 2 ≤ 2 := by
    apply Nat.sInf_le
    intro α F ⟨_, hF⟩
    obtain ⟨A, B, hAB, hsub⟩ :=
      (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hF).1.pair_subset
    exact ⟨{A, B}, hsub, Set.ncard_pair hAB, A ∩ B,
      Set.pairwise_pair.mpr fun _ ↦ ⟨rfl, Set.inter_comm B A⟩⟩
  apply le_antisymm
  · have h : growthRate 2 ≤ (↑(1 : ℕ) : ℝ≥0∞) := growthRate_le_natCast_iff.mpr
      (fun n _ ↦ by have := htwo n; simp only [one_pow]; omega)
    simpa using h
  · simpa [rankRoot, f_one (k := 2) le_rfl] using rankRoot_le_growthRate 2 (n := 1) le_rfl

/-- The twenty-triple construction gives a cube-root lower bound for three petals. -/
theorem cubeRoot_twenty_le_growthRate_three :
    (20 : ℝ≥0∞) ^ (1 / 3 : ℝ) ≤ growthRate 3 := by
  have hbase : 20 ≤ f 3 3 - 1 := by have := twenty_lt_f_three_three; omega
  apply le_trans _ (rankRoot_le_growthRate 3 (n := 3) (by decide))
  exact ENNReal.rpow_le_rpow (by exact_mod_cast hbase) (by norm_num)

end ErdosSwarm.Erdos20
