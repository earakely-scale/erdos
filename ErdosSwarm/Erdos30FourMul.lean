import ErdosSwarm.Erdos30

/-!
# Erdős Problem 30: the conjecture as `h(4N) = 2 h(N) + O(N^ε)` together with `h ~ √N`

`h N` is the largest size of a Sidon subset of `{1, …, N}`, and #30 asks whether
`h N = √N + O(N^ε)` for every `ε > 0`. For `ε < 1/2` this bound holds if and only if `h N ~ √N` and
`h (4 N) - 2 h N = O(N^ε)`. The second condition does not mention `√N`.

**Proof.** Forward: `√(4N) = 2 √N`, so apply the bound at `N` and at `4N`. Backward: put
`e N = |h N - √N|` and let `C` be the constant of the second condition. As `4^ε < 2`, the function
`g N = e N - B N^ε` with `B = C / (2 - 4^ε)` satisfies `2 g(N) ≤ g(4N)` for large `N`, hence
`2^k g(N) ≤ e(4^k N)`. By `h ~ √N` the right side is `o(2^k)` as `k → ∞`, so `g N ≤ 0`.

This is only an equivalence: it proves neither side and gives no new bound for `h`. The statement for
every `ε > 0` is the open conjecture.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

private theorem cast_four_mul_rpow (ε : ℝ) (N : ℕ) :
    ((4 * N : ℕ) : ℝ) ^ ε = 4 ^ ε * (N : ℝ) ^ ε := by
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  norm_num

private theorem sqrt_cast_four_mul (N : ℕ) : Real.sqrt ((4 * N : ℕ) : ℝ) = 2 * Real.sqrt N := by
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
  congr 1
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem rpow_isLittleO_sqrt {ε : ℝ} (hε : ε < 1 / 2) :
    (fun N : ℕ => (N : ℝ) ^ ε) =o[atTop] fun N : ℕ => Real.sqrt N := by
  simp_rw [Real.sqrt_eq_rpow]
  refine IsLittleO.comp_tendsto (k := fun N : ℕ => (N : ℝ)) (f := fun x : ℝ => x ^ ε)
    (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) ?_ tendsto_natCast_atTop_atTop
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx _).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.2 hε)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

/-- If `h N = √N + O(N^ε)`, then `h (4 N) = 2 h N + O(N^ε)`. -/
theorem isBigO_h_four_mul_sub {ε : ℝ}
    (H : (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) :
    (fun N : ℕ => (h (4 * N) : ℝ) - 2 * h N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε := by
  have h4 : Tendsto (fun N : ℕ => 4 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h1 : (fun N : ℕ => (h (4 * N) : ℝ) - Real.sqrt ((4 * N : ℕ) : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ ε := by
    refine (H.comp_tendsto h4).trans ?_
    refine (isBigO_const_mul_self ((4 : ℝ) ^ ε) (fun N : ℕ => (N : ℝ) ^ ε) atTop).congr_left ?_
    exact fun N => (cast_four_mul_rpow ε N).symm
  refine (h1.sub (H.const_mul_left 2)).congr_left fun N => ?_
  rw [sqrt_cast_four_mul]
  ring

/-- For `ε < 1/2`, the bound `h N = √N + O(N^ε)` holds if and only if `h N ~ √N` and
`h (4 N) = 2 h N + O(N^ε)`. -/
theorem isBigO_h_sub_sqrt_iff_four_mul {ε : ℝ} (hε : ε < 1 / 2) :
    ((fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ((fun N : ℕ => (h N : ℝ)) ~[atTop] fun N : ℕ => Real.sqrt N) ∧
        (fun N : ℕ => (h (4 * N) : ℝ) - 2 * h N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε := by
  refine ⟨fun H => ⟨H.trans_isLittleO (rpow_isLittleO_sqrt hε),
    isBigO_h_four_mul_sub H⟩, fun ⟨H1, H2⟩ => ?_⟩
  obtain ⟨C, hC, H3⟩ := H2.exists_pos
  obtain ⟨M, hM⟩ := eventually_atTop.1 H3.bound
  have hq : (4 : ℝ) ^ ε < 2 := by
    calc (4 : ℝ) ^ ε < 4 ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hε
      _ = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨B, hB⟩ : ∃ B, B * (2 - (4 : ℝ) ^ ε) = C :=
    ⟨C / (2 - 4 ^ ε), div_mul_cancel₀ _ (by linarith)⟩
  have hB0 : 0 < B := pos_of_mul_pos_left (hB ▸ hC) (by linarith)
  have step : ∀ N ≥ M, 2 * (|(h N : ℝ) - Real.sqrt N| - B * (N : ℝ) ^ ε) ≤
      |(h (4 * N) : ℝ) - Real.sqrt ((4 * N : ℕ) : ℝ)| - B * ((4 * N : ℕ) : ℝ) ^ ε := by
    intro N hN
    have h1 := hM N hN
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 2 * |(h N : ℝ) - Real.sqrt N| ≤
        |(h (4 * N) : ℝ) - Real.sqrt ((4 * N : ℕ) : ℝ)| + |(h (4 * N) : ℝ) - 2 * h N| := by
      rw [sqrt_cast_four_mul, ← abs_two, ← abs_mul, abs_two]
      refine le_trans (le_of_eq ?_) (abs_sub _ _)
      congr 1
      ring
    rw [cast_four_mul_rpow]
    rw [← hB] at h1
    linarith
  have iter : ∀ k : ℕ, ∀ N ≥ M, 2 ^ k * (|(h N : ℝ) - Real.sqrt N| - B * (N : ℝ) ^ ε) ≤
      |(h (4 ^ k * N) : ℝ) - Real.sqrt ((4 ^ k * N : ℕ) : ℝ)| := by
    intro k
    induction k with
    | zero =>
      intro N _
      have : 0 ≤ B * (N : ℝ) ^ ε := by positivity
      simp only [pow_zero, one_mul]
      linarith
    | succ k ih =>
      intro N hN
      have h1 := ih (4 * N) (by omega)
      rw [← mul_assoc, ← pow_succ] at h1
      refine le_trans ?_ h1
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step N hN) (by positivity)
  refine IsBigO.of_bound B (eventually_atTop.2 ⟨M + 1, fun N hN => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_contra! hg
  have hN0 : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  obtain ⟨g, hgd⟩ : ∃ g, g = |(h N : ℝ) - Real.sqrt N| - B * (N : ℝ) ^ ε := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  have hlim : Tendsto (fun k : ℕ => 4 ^ k * N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4)).atTop_mul_const' (by omega)
  obtain ⟨k, hk⟩ := (hlim.eventually
    (H1.isLittleO.bound (by positivity : 0 < g / (2 * Real.sqrt N)))).exists
  have h1 := iter k N (by omega)
  have h2 : Real.sqrt ((4 ^ k * N : ℕ) : ℝ) = 2 ^ k * Real.sqrt N := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    congr 1
    rw [show ((4 ^ k : ℕ) : ℝ) = (2 ^ k) ^ 2 by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hk
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have h3 : g / (2 * Real.sqrt N) * Real.sqrt ((4 ^ k * N : ℕ) : ℝ) = 2 ^ k * g / 2 := by
    rw [h2]
    field_simp
  rw [h3] at hk
  rw [← hgd] at h1
  have : 0 < 2 ^ k * g := by positivity
  linarith

/-- The conjecture of #30 holds if and only if `h N ~ √N` and `h (4 N) = 2 h N + O(N^ε)` for every
`ε > 0`. This proves neither side: the conjecture is open. -/
theorem forall_isBigO_h_sub_sqrt_iff_four_mul :
    (∀ ε > (0 : ℝ), (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ((fun N : ℕ => (h N : ℝ)) ~[atTop] fun N : ℕ => Real.sqrt N) ∧
        ∀ ε > (0 : ℝ),
          (fun N : ℕ => (h (4 * N) : ℝ) - 2 * h N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε := by
  refine ⟨fun H => ⟨((isBigO_h_sub_sqrt_iff_four_mul (by norm_num)).1 (H (1 / 4) (by norm_num))).1,
    fun ε hε => isBigO_h_four_mul_sub (H ε hε)⟩, fun ⟨H1, H2⟩ ε hε => ?_⟩
  have h1 := (isBigO_h_sub_sqrt_iff_four_mul (ε := min ε (1 / 4))
    ((min_le_right _ _).trans_lt (by norm_num))).2 ⟨H1, H2 _ (lt_min hε (by norm_num))⟩
  refine h1.trans (IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun N hN => ?_⟩))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (min_le_left _ _)

end ErdosSwarm.Erdos30
