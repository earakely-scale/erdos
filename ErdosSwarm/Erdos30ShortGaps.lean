import ErdosSwarm.Erdos30

/-!
# Testing Erdős Problem 30 along a sequence with short gaps

Let `u` be a sequence of naturals tending to infinity whose gaps are `O(u j ^ (1 / 2 + ε))`. Then
`h N = √N + O(N ^ ε)` holds for all `N` if and only if it holds along `u`. The perfect squares of
`Erdos30Squares.lean`, with gaps `O(√(u j))`, are one such sequence. The sequence need not be
monotone.

These are only reformulations: they give no new bound for `h`.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

/-- A sequence tending to infinity steps over every large `N` at some late index. -/
private theorem eventually_exists_le_lt {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ j ≥ J, u j ≤ N ∧ N < u (j + 1) := by
  filter_upwards [eventually_ge_atTop (u J)] with N hN
  by_contra! H
  have hle : ∀ j ≥ J, u j ≤ N := fun j hj => Nat.le_induction hN (fun j hj ih => H j hj ih) j hj
  obtain ⟨j, hj, hlt⟩ := ((eventually_ge_atTop J).and (hu.eventually_gt_atTop N)).exists
  exact absurd (hle j hj) (not_le.2 hlt)

/-- For `ε ≥ 1 / 2` the estimate `h N = √N + O(N ^ ε)` is trivial. -/
private theorem isBigO_h_sub_sqrt_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε := by
  refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun N hN => ?_)
  have h1 : Real.sqrt N ≤ (N : ℝ) ^ ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hε
  have h2 := h_le_two_sqrt N
  have h3 : (0 : ℝ) ≤ h N := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul, abs_le]
  constructor <;> linarith

/-- If `u` tends to infinity with gaps `O(u j ^ (1 / 2 + ε))`, then `h N = √N + O(N ^ ε)` holds for
all `N` if and only if it holds along `u`. -/
theorem isBigO_h_sub_sqrt_iff_of_gaps {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hgap : (fun j : ℕ => (u (j + 1) : ℝ) - u j) =O[atTop] fun j : ℕ => (u j : ℝ) ^ (1 / 2 + ε)) :
    ((fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      (fun j : ℕ => (h (u j) : ℝ) - Real.sqrt (u j)) =O[atTop] fun j : ℕ => (u j : ℝ) ^ ε := by
  refine ⟨fun H => H.comp_tendsto hu, fun H => ?_⟩
  rcases le_total (1 / 2) ε with hhalf | hhalf
  · exact isBigO_h_sub_sqrt_of_half_le hhalf
  obtain ⟨C, hC, hCb⟩ := H.exists_nonneg
  obtain ⟨D, hD, hDb⟩ := hgap.exists_nonneg
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hCb.bound.and (hDb.bound.and (hu.eventually_ge_atTop 1)))
  refine IsBigO.of_bound (C * (1 + D) ^ ε + D) ?_
  filter_upwards [eventually_exists_le_lt hu J] with N ⟨j, hj, hjN, hNj⟩
  obtain ⟨h1, h2, h3⟩ := hJ j hj
  have h4 := (hJ (j + 1) (by omega)).1
  have ha : (1 : ℝ) ≤ u j := by exact_mod_cast h3
  have haN : (u j : ℝ) ≤ N := by exact_mod_cast hjN
  have hNb : (N : ℝ) ≤ u (j + 1) := by exact_mod_cast hNj.le
  have hpow : (u j : ℝ) ^ ε ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) haN hε
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 h2 h4
  have hgap' : (u (j + 1) : ℝ) - u j ≤ D * (u j : ℝ) ^ (1 / 2 + ε) := (le_abs_self _).trans h2
  -- the next term is at most `(1 + D) * N`, so its error term is comparable with `N ^ ε`
  have hnext : (u (j + 1) : ℝ) ^ ε ≤ (1 + D) ^ ε * (N : ℝ) ^ ε := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε
    have h5 : (u j : ℝ) ^ (1 / 2 + ε) ≤ u j := by
      simpa using Real.rpow_le_rpow_of_exponent_le ha (show 1 / 2 + ε ≤ 1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (h5.trans haN) hD]
  -- the square root grows by at most `D * N ^ ε` over the gap
  have hsqrt : Real.sqrt (u (j + 1)) - Real.sqrt (u j) ≤ D * (N : ℝ) ^ ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hD)
    have hs : 0 < Real.sqrt (u j) := Real.sqrt_pos.2 (by linarith)
    have ht : Real.sqrt (u j) ≤ Real.sqrt (u (j + 1)) := Real.sqrt_le_sqrt (haN.trans hNb)
    rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow] at hgap'
    refine le_of_mul_le_mul_left ?_ hs
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (u j)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (u (j + 1)))]
  have hlo : (h (u j) : ℝ) ≤ h N := Nat.cast_le.2 (h_mono hjN)
  have hhi : (h N : ℝ) ≤ h (u (j + 1)) := Nat.cast_le.2 (h_mono hNj.le)
  have hs1 := Real.sqrt_le_sqrt haN
  have hs2 := Real.sqrt_le_sqrt hNb
  have hC1 := mul_le_mul_of_nonneg_left hpow hC
  have hC2 := mul_le_mul_of_nonneg_left hnext hC
  have hone : C * (N : ℝ) ^ ε ≤ C * ((1 + D) ^ ε * (N : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by linarith) hε)) hC
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, abs_le]
  constructor
  · linarith [(abs_le.1 h1).1]
  · linarith [(abs_le.1 h4).2]

/-- If `u` tends to infinity with gaps `O(u j ^ (1 / 2 + ε))` for every `ε > 0`, then the conjecture
in Problem 30 is equivalent to its restriction to the values of `u`. -/
theorem forall_isBigO_h_sub_sqrt_iff_of_gaps {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hgap : ∀ ε > (0 : ℝ),
      (fun j : ℕ => (u (j + 1) : ℝ) - u j) =O[atTop] fun j : ℕ => (u j : ℝ) ^ (1 / 2 + ε)) :
    (∀ ε > (0 : ℝ), (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ∀ ε > (0 : ℝ),
        (fun j : ℕ => (h (u j) : ℝ) - Real.sqrt (u j)) =O[atTop] fun j : ℕ => (u j : ℝ) ^ ε :=
  forall₂_congr fun ε hε => isBigO_h_sub_sqrt_iff_of_gaps hε.le hu (hgap ε hε)

end ErdosSwarm.Erdos30
