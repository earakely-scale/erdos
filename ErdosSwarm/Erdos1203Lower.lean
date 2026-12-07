import FormalConjectures.ErdosProblems.«1203»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős Problem 1203: the easy lower bound `F(n) ≥ 1 - o(1)`

`F n = ⨆ k, ω(n + k) · log log k / log k` (a supremum in `ℝ`, so it is `0` unless the family is
bounded above).

* **The family is bounded** (`bddAbove_term`). The `r = ω(m)` distinct primes of `m` have product
  at least `r!`, so `r! ≤ m` (`factorial_omega_le`), and `r (log r - 1) ≤ log r!`
  (`mul_log_sub_one_le`). For `k ≥ n + 3` this gives `ω(n + k) · log log k / log k ≤ 4`
  (`term_le_four`).
* **A good `k`** (`log_psi_div_log_le_F`). Take `n + k = lcm(1, …, x)`. Its distinct primes are the
  primes `≤ x`, so `ω = π(x)`, and `log lcm(1, …, x) = ψ(x) ≤ π(x) log x` (Mathlib's Chebyshev
  file). Since `t ↦ log t / t` decreases on `[e, ∞)` and `log k ≤ ψ(x)`,
  the summand at `k` is at least `π(x) log ψ(x) / ψ(x) ≥ log ψ(x) / log x`.
* **Chebyshev** (`psi_ge`): `ψ(x) ≥ x log 2 - log(x + 1) ≥ x / 2` for `x ≥ 112`, so
  `log ψ(x) / log x ≥ 1 - log 2 / log x`, which exceeds `1 - ε` for large `x`.

The bound holds for every `n`, not only eventually.
-/

open Filter Real Finset Chebyshev
open scoped ArithmeticFunction.omega

namespace ErdosSwarm.Erdos1203

/-- The summand of `Erdos1203.F n` at `k`. -/
noncomputable def term (n k : ℕ) : ℝ :=
  (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

theorem F_eq (n : ℕ) : Erdos1203.F n = ⨆ k : ℕ, term n k := rfl

/-- `ω m` is the number of prime factors of `m`. -/
theorem omega_eq_card (m : ℕ) : ω m = #m.primeFactors := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- A finset of `r` positive integers has product at least `r!`. -/
theorem factorial_card_le_prod (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (#s).factorial ≤ ∏ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem has, prod_insert has, Nat.factorial_succ]
    have hpos : ∀ x ∈ s, 0 < x := fun x hx => hs x (mem_insert_of_mem hx)
    have hcard : #s + 1 ≤ a := by
      have hsub : s ⊆ Ico 1 a := fun x hx => mem_Ico.2 ⟨hpos x hx, ha x hx⟩
      have := card_le_card hsub
      simp only [Nat.card_Ico] at this
      have : 0 < a := hs a (mem_insert_self a s)
      omega
    exact Nat.mul_le_mul hcard (ih hpos)

/-- `ω(m)! ≤ m` for `m ≠ 0`. -/
theorem factorial_omega_le {m : ℕ} (hm : m ≠ 0) : (ω m).factorial ≤ m := by
  rw [omega_eq_card]
  calc (#m.primeFactors).factorial ≤ ∏ p ∈ m.primeFactors, p :=
        factorial_card_le_prod _ fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- `r (log r - 1) ≤ log r!`, from `r^r / r! ≤ e^r`. -/
theorem mul_log_sub_one_le (r : ℕ) : (r : ℝ) * (log r - 1) ≤ log (r.factorial) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h := Real.pow_div_factorial_le_exp (x := (r : ℝ)) (by positivity) r
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hp : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hp.ne' hf.ne', Real.log_pow] at h2
  linarith

/-- `log y ≤ y / 2` for `y > 0`. -/
theorem log_le_half {y : ℝ} (hy : 0 < y) : log y ≤ y / 2 := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hy.le] at h1
  nlinarith [sq_nonneg (√y - 2), Real.sq_sqrt hy.le]

theorem one_lt_log_of_three_le {k : ℝ} (hk : 3 ≤ k) : 1 < log k := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

/-- For `k ≥ 3` and `n ≤ k`, the summand is at most `4`. -/
theorem term_le_four {n k : ℕ} (hk : 3 ≤ k) (hnk : n ≤ k) : term n k ≤ 4 := by
  unfold term
  set r := ω (n + k) with hr_def
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set L := log (k : ℝ) with hL_def
  have hL1 : 1 < L := one_lt_log_of_three_le hk3
  have hlogL : 0 < log L := Real.log_pos hL1
  have hfac : (r.factorial : ℝ) ≤ 2 * k := by
    have : r.factorial ≤ n + k := factorial_omega_le (m := n + k) (by omega)
    exact_mod_cast (show r.factorial ≤ 2 * k by omega)
  have hlogfac : log (r.factorial) ≤ 2 * L := by
    have h2 : log (r.factorial : ℝ) ≤ log (2 * k) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos r) hfac
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have : log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hmul := mul_log_sub_one_le r
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  by_contra! h
  have hr : (0 : ℝ) < r := by
    by_contra! h0
    nlinarith
  have hlt : 4 * L / log L < r := by rwa [div_lt_iff₀ hlogL]
  have hlogr : log (4 * L / log L) < log r := Real.log_lt_log (by positivity) hlt
  rw [Real.log_div (by positivity) hlogL.ne', Real.log_mul (by norm_num) (by linarith)] at hlogr
  have hll := log_le_half hlogL
  have hlog4 : 1 < log 4 := one_lt_log_of_three_le (by norm_num)
  have h3 : (r : ℝ) * (log L / 2) < r * (log r - 1) :=
    mul_lt_mul_of_pos_left (by linarith) hr
  linarith

/-- For each `n` the family `k ↦ ω(n + k) log log k / log k` is bounded above. -/
theorem bddAbove_term (n : ℕ) : BddAbove (Set.range (term n)) := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iio (n + 3)).image (term n)).bddAbove
  refine ⟨max B 4, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < n + 3
  · exact le_max_of_le_left (hB ⟨k, hk, rfl⟩)
  · exact le_max_of_le_right (term_le_four (by omega) (by omega))

theorem omega_lcmUpto (x : ℕ) : ω (Nat.lcmUpto x) = Nat.primeCounting x := by
  rw [omega_eq_card, Nat.primeFactors_lcmUpto, Nat.primesLE_card_eq_primeCounting]

theorem le_lcmUpto {x : ℕ} (hx : 1 ≤ x) : x ≤ Nat.lcmUpto x :=
  Nat.le_of_dvd (Nat.lcmUpto_pos x) (Finset.dvd_lcm (s := Icc 1 x) (f := id)
    (mem_Icc.2 ⟨hx, le_rfl⟩))

/-- If `n + 27 ≤ lcm(1, …, x)`, the summand at `k = lcm(1, …, x) - n` is at least
`log ψ(x) / log x`. -/
theorem log_psi_div_log_le_F (n x : ℕ) (hx : 2 ≤ x) (hm : n + 27 ≤ Nat.lcmUpto x) :
    log (ψ x) / log x ≤ Erdos1203.F n := by
  set m := Nat.lcmUpto x with hm_def
  set k := m - n with hk_def
  have hnk : n + k = m := by omega
  refine le_trans ?_ (le_ciSup (bddAbove_term n) k)
  unfold term
  rw [hnk, hm_def, omega_lcmUpto]
  set r : ℝ := (Nat.primeCounting x : ℝ) with hr_def
  set b := ψ (x : ℝ) with hb_def
  have hb : b = log (m : ℝ) := psi_eq_log_lcmUpto x
  have hbr : b ≤ r * log x := psi_le_primeCounting_mul_log x
  have hk27 : (27 : ℝ) ≤ k := by exact_mod_cast (show 27 ≤ k by omega)
  have hloga : exp 1 ≤ log (k : ℝ) := by
    have h3 : (3 : ℝ) ≤ 3 * log 3 := by
      have := one_lt_log_of_three_le (k := 3) le_rfl
      linarith
    have h27 : log (27 : ℝ) = 3 * log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hle : log (27 : ℝ) ≤ log k := Real.log_le_log (by norm_num) hk27
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hab : log (k : ℝ) ≤ b := by
    rw [hb]
    exact Real.log_le_log (by linarith) (by exact_mod_cast (show k ≤ m by omega))
  have he : exp 1 ≤ b := le_trans hloga hab
  have hanti : log b / b ≤ log (log (k : ℝ)) / log (k : ℝ) :=
    Real.log_div_self_antitoneOn hloga he hab
  have hbpos : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlogb : 0 ≤ log b := Real.log_nonneg (le_trans (by
    have := Real.add_one_le_exp (1 : ℝ); linarith) he)
  have hlogx : 0 < log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hr0 : 0 ≤ r := by positivity
  calc log b / log x ≤ r * (log b / b) := by
        rw [div_le_iff₀ hlogx]
        have h1 : 1 ≤ r * log x / b := (one_le_div hbpos).2 hbr
        calc log b = log b * 1 := (mul_one _).symm
          _ ≤ log b * (r * log x / b) := mul_le_mul_of_nonneg_left h1 hlogb
          _ = r * (log b / b) * log x := by field_simp
    _ ≤ r * (log (log (k : ℝ)) / log (k : ℝ)) := mul_le_mul_of_nonneg_left hanti hr0

/-- Chebyshev: `x / 2 ≤ ψ(x)` for `x ≥ 112`. -/
theorem half_le_psi {x : ℕ} (hx : 112 ≤ x) : (x : ℝ) / 2 ≤ ψ x := by
  have h := psi_ge x
  have hx' : (112 : ℝ) ≤ x := by exact_mod_cast hx
  have hexp := Real.quadratic_le_exp_of_nonneg (x := (x : ℝ) / 8) (by positivity)
  have hlog : log ((x : ℝ) + 1) ≤ x / 8 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    nlinarith
  have := Real.log_two_gt_d9
  norm_num at this
  nlinarith

/-- **Erdős #1203, lower bound.** For every `ε > 0` and every `n`, `F n ≥ 1 - ε`. -/
theorem one_sub_le_F {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 1 - ε ≤ Erdos1203.F n := by
  set x := max (max 112 (n + 27)) ⌈exp (log 2 / ε)⌉₊ with hx_def
  have hx112 : 112 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxn : n + 27 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxe : exp (log 2 / ε) ≤ x := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  refine le_trans ?_ (log_psi_div_log_le_F n x (by omega)
    (le_trans hxn (le_lcmUpto (by omega))))
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlogx : 0 < log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hψ := half_le_psi hx112
  have hlogψ : log (x : ℝ) - log 2 ≤ log (ψ x) := by
    rw [← Real.log_div hxpos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hψ
  have hε' : log 2 ≤ ε * log x := by
    have := (Real.le_log_iff_exp_le hxpos).2 hxe
    rw [div_le_iff₀ hε] at this
    linarith
  rw [le_div_iff₀ hlogx]
  nlinarith

theorem lower_bound : type_of% @Erdos1203.erdos_1203.variants.lower_bound := by
  intro ε hε
  exact Filter.Eventually.of_forall fun n => one_sub_le_F hε n

end ErdosSwarm.Erdos1203
