import FormalConjectures.ErdosProblems.«264»

/-!
# Erdős #264 `parts.i`: `2^n` is not an irrationality sequence

FC `Erdos264.erdos_264.parts.i` (Kovač–Tao 2024): there is a bounded sequence of nonzero integers
`b n` with `2^n + b n ≠ 0` such that `∑ 1 / (2^n + b n)` is rational.

We take `b n ∈ {1, …, 6}` and write `f n j = 1 / (2^n + j)`. The values `f n 1 > ⋯ > f n 6` have
consecutive gaps `1 / ((2^n + j)(2^n + j + 1)) ≤ 1 / ((N + 1)(N + 2))` with `N = 2^n`, and this is at
most `f (n+1) 1 - f (n+1) 6 = 5 / ((2N + 1)(2N + 6))` (`gap_le`). Let `Lt n = ∑_{k ≥ n} f k 6` and
`Ut n = ∑_{k ≥ n} f k 1` be the smallest and largest tails. If `Lt n ≤ r ≤ Ut n`, then some
`j ∈ [1, 6]` has `Lt (n+1) ≤ r - f n j ≤ Ut (n+1)` (`exists_step`): take the least `j` with
`f n j ≤ r - Lt (n+1)`. Iterating from `r = x` (`state`) gives residuals squeezed between two tails
that tend to `0`, so `∑ f n (b n) = x` for every `x ∈ [Lt 0, Ut 0]` (`hasSum_choice`). Since
`Lt 0 < Ut 0`, a rational `x` is available.
-/

namespace ErdosSwarm.Erdos264

open Filter Topology

/-- `f n j = 1 / (2^n + j)`. -/
noncomputable def f (n j : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n + j)

theorem f_pos (n j : ℕ) : 0 < f n j := by
  unfold f; positivity

theorem f_le (n j : ℕ) : f n j ≤ (1 / 2 : ℝ) ^ n := by
  unfold f
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg j))

theorem f_anti {n i j : ℕ} (h : i ≤ j) : f n j ≤ f n i := by
  unfold f
  gcongr

theorem summable_of_le {c : ℕ → ℕ} : Summable fun n => f n (c n) :=
  Summable.of_nonneg_of_le (fun n => (f_pos n (c n)).le) (fun n => f_le n (c n))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The smallest tail, `∑_{k ≥ n} 1 / (2^k + 6)`. -/
noncomputable def Lt (n : ℕ) : ℝ := ∑' k, f (k + n) 6

/-- The largest tail, `∑_{k ≥ n} 1 / (2^k + 1)`. -/
noncomputable def Ut (n : ℕ) : ℝ := ∑' k, f (k + n) 1

theorem summable_tail (n j : ℕ) : Summable fun k => f (k + n) j :=
  (summable_nat_add_iff n).mpr (summable_of_le (c := fun _ => j))

theorem tail_succ (n j : ℕ) : ∑' k, f (k + n) j = f n j + ∑' k, f (k + (n + 1)) j := by
  rw [(summable_tail n j).tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  omega

theorem Lt_succ (n : ℕ) : Lt n = f n 6 + Lt (n + 1) := tail_succ n 6

theorem Ut_succ (n : ℕ) : Ut n = f n 1 + Ut (n + 1) := tail_succ n 1

theorem Lt_le_Ut (n : ℕ) : Lt n ≤ Ut n :=
  (summable_tail n 6).tsum_le_tsum (fun k => f_anti (by norm_num)) (summable_tail n 1)

/-- The gap between consecutive values of `f n` is at most the range of `f (n+1)` on `[1, 6]`. -/
theorem gap_le (n j : ℕ) (hj : 1 ≤ j) : f n j - f n (j + 1) ≤ f (n + 1) 1 - f (n + 1) 6 := by
  unfold f
  have hN : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [pow_succ]
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hN hj' (by norm_num) (by positivity), mul_nonneg (sub_nonneg.2 hN)
    (sub_nonneg.2 hj'), mul_nonneg (mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hj')) (sub_nonneg.2 hN)]

theorem range_le (n : ℕ) : f n 1 - f n 6 ≤ Ut n - Lt n := by
  rw [Ut_succ, Lt_succ]
  linarith [Lt_le_Ut (n + 1)]

/-- One greedy step: a residual between the two tails at `n` can be cut by some `f n j`,
`1 ≤ j ≤ 6`, to a residual between the two tails at `n + 1`. -/
theorem exists_step (n : ℕ) (r : ℝ) (h1 : Lt n ≤ r) (h2 : r ≤ Ut n) :
    ∃ j, 1 ≤ j ∧ j ≤ 6 ∧ Lt (n + 1) ≤ r - f n j ∧ r - f n j ≤ Ut (n + 1) := by
  classical
  have hP : ∃ i, f n (i + 1) ≤ r - Lt (n + 1) := ⟨5, by rw [Lt_succ] at h1; linarith⟩
  have hfi := Nat.find_spec hP
  have hi5 : Nat.find hP ≤ 5 := Nat.find_min' hP (by rw [Lt_succ] at h1; linarith)
  have hmin : ∀ m < Nat.find hP, ¬ f n (m + 1) ≤ r - Lt (n + 1) := fun m hm => Nat.find_min hP hm
  generalize Nat.find hP = i at hfi hi5 hmin
  refine ⟨i + 1, by omega, by omega, by linarith, ?_⟩
  rcases i with _ | i'
  · rw [Ut_succ] at h2; linarith
  · have hlt := hmin i' (by omega)
    have hg := gap_le n (i' + 1) (by omega)
    have hr := range_le (n + 1)
    push Not at hlt
    linarith

/-- The greedy residuals for a target `x ∈ [Lt 0, Ut 0]`. -/
noncomputable def state (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) :
    (n : ℕ) → {r : ℝ // Lt n ≤ r ∧ r ≤ Ut n}
  | 0 => ⟨x, hx⟩
  | n + 1 =>
    let s := state x hx n
    let h := exists_step n s.1 s.2.1 s.2.2
    ⟨s.1 - f n h.choose, h.choose_spec.2.2⟩

/-- The greedy choice `b n ∈ [1, 6]`. -/
noncomputable def choice (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) (n : ℕ) : ℕ :=
  (exists_step n (state x hx n).1 (state x hx n).2.1 (state x hx n).2.2).choose

theorem choice_mem (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) (n : ℕ) :
    1 ≤ choice x hx n ∧ choice x hx n ≤ 6 :=
  let h := (exists_step n (state x hx n).1 (state x hx n).2.1 (state x hx n).2.2).choose_spec
  ⟨h.1, h.2.1⟩

theorem state_succ (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) (n : ℕ) :
    (state x hx (n + 1)).1 = (state x hx n).1 - f n (choice x hx n) := rfl

theorem sum_range_choice (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k (choice x hx k) = x - (state x hx n).1 := by
  induction n with
  | zero => simp [state]
  | succ n ih => rw [Finset.sum_range_succ, ih, state_succ]; ring

theorem tendsto_Lt : Tendsto Lt atTop (𝓝 0) := tendsto_sum_nat_add fun k => f k 6

theorem tendsto_Ut : Tendsto Ut atTop (𝓝 0) := tendsto_sum_nat_add fun k => f k 1

/-- Every `x ∈ [Lt 0, Ut 0]` is `∑ 1 / (2^n + b n)` for the greedy `b n ∈ [1, 6]`. -/
theorem hasSum_choice (x : ℝ) (hx : Lt 0 ≤ x ∧ x ≤ Ut 0) :
    HasSum (fun n => f n (choice x hx n)) x := by
  have hr : Tendsto (fun n => (state x hx n).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_Lt tendsto_Ut
      (fun n => (state x hx n).2.1) (fun n => (state x hx n).2.2)
  have hs : Tendsto (fun n => ∑ k ∈ Finset.range n, f k (choice x hx k)) atTop (𝓝 x) := by
    simp_rw [sum_range_choice]
    simpa using (tendsto_const_nhds (x := x)).sub hr
  have hsum := (summable_of_le (c := choice x hx)).hasSum
  rwa [tendsto_nhds_unique hsum.tendsto_sum_nat hs] at hsum

theorem Lt_lt_Ut : Lt 0 < Ut 0 := by
  have h : f 0 6 < f 0 1 := by unfold f; norm_num
  rw [Ut_succ, Lt_succ]
  linarith [Lt_le_Ut 1]

/-- FC `Erdos264.erdos_264.parts.i`. -/
theorem parts_i : type_of% @_root_.Erdos264.erdos_264.parts.i := by
  intro h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn Lt_lt_Ut
  have hx : Lt 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Ut 0 := ⟨hq1.le, hq2.le⟩
  have hc := choice_mem (q : ℝ) hx
  have key : (∑' n, (1 : ℝ) / ((((2 ^ n : ℕ) : ℤ) : ℝ) + (((choice (q : ℝ) hx n : ℕ) : ℤ) : ℝ)))
      = q := by
    refine HasSum.tsum_eq ?_
    convert hasSum_choice (q : ℝ) hx using 1
    funext n
    unfold f
    push_cast
    rfl
  have := h (fun n => (choice (q : ℝ) hx n : ℤ))
    ⟨6, by rintro _ ⟨n, rfl⟩; simp only; exact_mod_cast (hc n).2⟩
    ⟨1, by rintro _ ⟨n, rfl⟩; simp only; exact_mod_cast (hc n).1⟩
    (by
      rintro ⟨n, hn⟩
      have : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) + (choice (q : ℝ) hx n : ℤ) := by positivity
      simp only at hn
      omega)
    (by
      rintro ⟨n, hn⟩
      have := (hc n).1
      simp only at hn
      omega)
  beta_reduce at this
  rw [key] at this
  exact Rat.not_irrational q this

end ErdosSwarm.Erdos264
