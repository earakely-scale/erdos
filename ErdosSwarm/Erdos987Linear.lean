import FormalConjectures.ErdosProblems.«987»

/-!
# Erdős #987: the van der Corput sequence has `A_k ≤ k` (Clunie's linear upper bound)

With `A x k = limsup_n ‖∑_{j < n} e (k x_j)‖`, Formal Conjectures states three linear upper
bounds, each for every `k ≥ 1`:
* `erdos_987.variants.linear_upper_bound` (Clunie): some `x : ℕ → [0, 1)` has `A x k ≤ k`;
* `erdos_987.variants.linear_upper_bound_clunie`: some `x : ℕ → (0, 1)` has `A x k ≤ k + 1`;
* `erdos_987.variants.linear_upper_bound_weak`: some `x : ℕ → (0, 1)` has `A x k ≤ 2k`.

Witness: the base-2 van der Corput sequence `vdc` (`vdc 0 = 0`, `vdc (2q) = vdc q / 2`,
`vdc (2q + 1) = vdc q / 2 + 1 / 2`) for `[0, 1)`, and `x_j = vdc (j + 1)` for `(0, 1)`.

Proof. Let `F t n = ∑_{j < n} e (t · vdc j)` and write `k = 2^v · u` with `u` odd.
* The low `v` binary digits of `j` add integers to `k · vdc j`, so
  `e (k · vdc j) = g (⌊j / 2^v⌋)` with `g a = e (u · vdc a)`.
* Hence, for `n = 2^v · A + r` with `r < 2^v`, `F k n = 2^v · F u A + r · g A`.
* Pairing `2j` with `2j + 1` and `e (u / 2) = −1` give `F u (2q) = 0`,
  `F u (2q + 1) = g (2q)` and `g (2q + 1) = −g (2q)`.
* So `F k n` is `r · g A` (`A` even) or `(2^v − r) · g (2q)` (`A = 2q + 1`), and
  `‖F k n‖ ≤ 2^v ≤ k` for every `n`.
The shifted sums are `F k (n + 1) − 1`, of norm at most `k + 1 ≤ 2k`. The limsup of a sequence
bounded by `c` is at most `c`.
-/

namespace ErdosSwarm.Erdos987

open Finset Filter
open scoped ExponentialSum

/-- The base-2 van der Corput sequence (radical inverse): reverse the binary digits of `n`
behind the binary point. -/
noncomputable def vdc : ℕ → ℝ
  | 0 => 0
  | n + 1 => vdc ((n + 1) / 2) / 2 + (((n + 1) % 2 : ℕ) : ℝ) / 2
decreasing_by omega

theorem vdc_zero : vdc 0 = 0 := by
  rw [vdc]

theorem vdc_two_mul (q : ℕ) : vdc (2 * q) = vdc q / 2 := by
  rcases q with _ | q
  · simp [vdc_zero]
  · rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, vdc,
      show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 1) % 2 = 0 by omega]
    simp

theorem vdc_two_mul_add_one (q : ℕ) : vdc (2 * q + 1) = vdc q / 2 + 1 / 2 := by
  rw [vdc, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]
  simp

theorem vdc_mem_Ico (n : ℕ) : vdc n ∈ Set.Ico (0 : ℝ) 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rcases q with _ | q
      · simp [vdc_zero]
      · have h := ih (q + 1) (by omega)
        rw [vdc_two_mul]
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := ih q (by omega)
      rw [vdc_two_mul_add_one]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem vdc_pos {n : ℕ} (hn : n ≠ 0) : 0 < vdc n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have hq : q ≠ 0 := by omega
      rw [vdc_two_mul]
      linarith [ih q (by omega) hq]
    · rw [vdc_two_mul_add_one]
      linarith [(vdc_mem_Ico q).1]

/- The additive character. -/

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [additiveChar]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_intCast (m : ℤ) : e m = 1 := by
  simp only [additiveChar]
  rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem e_half : e (1 / 2) = -1 := by
  simp only [additiveChar]
  rw [show ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/- Exponential sums over the van der Corput sequence. -/

/-- `F t n = ∑_{j < n} e (t · vdc j)`. -/
noncomputable def F (t : ℝ) (n : ℕ) : ℂ := ∑ j ∈ range n, e (t * vdc j)

theorem sum_range_two_mul (f : ℕ → ℂ) (q : ℕ) :
    ∑ j ∈ range (2 * q), f j = ∑ j ∈ range q, (f (2 * j) + f (2 * j + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem F_two_mul (t : ℝ) (q : ℕ) : F t (2 * q) = (1 + e (t / 2)) * F (t / 2) q := by
  rw [F, F, sum_range_two_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [vdc_two_mul, vdc_two_mul_add_one,
    show t * (vdc j / 2 + 1 / 2) = t / 2 * vdc j + t / 2 by ring, e_add,
    show t * (vdc j / 2) = t / 2 * vdc j by ring]
  ring

theorem F_two_mul_add_one (t : ℝ) (q : ℕ) :
    F t (2 * q + 1) = (1 + e (t / 2)) * F (t / 2) q + e (t * vdc (2 * q)) := by
  rw [← F_two_mul, F, F, sum_range_succ]

theorem vdc_eq (j : ℕ) : vdc j = vdc (j / 2) / 2 + ((j % 2 : ℕ) : ℝ) / 2 := by
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · rw [vdc_two_mul, show 2 * q / 2 = q by omega, show 2 * q % 2 = 0 by omega]
    simp
  · rw [vdc_two_mul_add_one, show (2 * q + 1) / 2 = q by omega,
      show (2 * q + 1) % 2 = 1 by omega]
    simp

/-- The low `v` binary digits of `j` contribute integers to `2^v · u · vdc j`. -/
theorem e_pow_mul_vdc (u : ℤ) (v j : ℕ) :
    e ((2 : ℝ) ^ v * u * vdc j) = e (u * vdc (j / 2 ^ v)) := by
  induction v generalizing j with
  | zero => simp
  | succ v ih =>
    obtain ⟨b, hb⟩ : ∃ b, j % 2 = b := ⟨_, rfl⟩
    rw [vdc_eq j, hb, show (2 : ℝ) ^ (v + 1) * u * (vdc (j / 2) / 2 + (b : ℝ) / 2)
        = 2 ^ v * u * vdc (j / 2) + ((2 ^ v * u * b : ℤ) : ℝ) by push_cast; ring,
      e_add, e_intCast, mul_one, ih,
      show j / 2 / 2 ^ v = j / 2 ^ (v + 1) by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]]

theorem sum_range_mul_div (f : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (A : ℕ) :
    ∑ j ∈ range (M * A), f (j / M) = M * ∑ a ∈ range A, f a := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show M * (A + 1) = M * A + M by ring, sum_range_add, ih, sum_range_succ]
    have h : ∀ i ∈ range M, f ((M * A + i) / M) = f A := by
      intro i hi
      rw [mem_range] at hi
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hi, add_zero]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    ring

theorem sum_range_mul_add_div (f : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (A r : ℕ) (hr : r < M) :
    ∑ j ∈ range (M * A + r), f (j / M) = M * ∑ a ∈ range A, f a + r * f A := by
  rw [sum_range_add, sum_range_mul_div f hM]
  have h : ∀ i ∈ range r, f ((M * A + i) / M) = f A := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]

/-- Block decomposition: `F (2^v u) n = 2^v · F u A + r · e (u · vdc A)` for `n = 2^v A + r`. -/
theorem F_pow_mul (u : ℤ) (v n : ℕ) :
    F ((2 : ℝ) ^ v * u) n =
      ((2 ^ v : ℕ) : ℂ) * F u (n / 2 ^ v) + ((n % 2 ^ v : ℕ) : ℂ) * e (u * vdc (n / 2 ^ v)) := by
  have hM : 0 < 2 ^ v := by positivity
  have hsplit := Nat.div_add_mod n (2 ^ v)
  rw [F]
  simp_rw [e_pow_mul_vdc]
  conv_lhs => rw [← hsplit]
  rw [sum_range_mul_add_div (fun a => e (u * vdc a)) hM _ _ (Nat.mod_lt _ hM), F]

theorem e_odd_half (u : ℤ) (hu : Odd u) : e ((u : ℝ) / 2) = -1 := by
  obtain ⟨m, rfl⟩ := hu
  rw [show (((2 * m + 1 : ℤ) : ℝ)) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring, e_add, e_intCast,
    e_half, one_mul]

theorem F_odd_two_mul (u : ℤ) (hu : Odd u) (q : ℕ) : F u (2 * q) = 0 := by
  rw [F_two_mul, e_odd_half u hu]
  simp

theorem F_odd_two_mul_add_one (u : ℤ) (hu : Odd u) (q : ℕ) :
    F u (2 * q + 1) = e (u * vdc (2 * q)) := by
  rw [F_two_mul_add_one, e_odd_half u hu]
  simp

theorem e_odd_vdc_two_mul_add_one (u : ℤ) (hu : Odd u) (q : ℕ) :
    e (u * vdc (2 * q + 1)) = -e (u * vdc (2 * q)) := by
  rw [vdc_two_mul_add_one, vdc_two_mul,
    show (u : ℝ) * (vdc q / 2 + 1 / 2) = u * (vdc q / 2) + u / 2 by ring, e_add, e_odd_half u hu]
  ring

/-- The sharp bound `‖F (2^v u) n‖ ≤ 2^v` for odd `u` and every `n`. -/
theorem norm_F_le (u : ℤ) (hu : Odd u) (v n : ℕ) : ‖F ((2 : ℝ) ^ v * u) n‖ ≤ 2 ^ v := by
  have hM : 0 < 2 ^ v := by positivity
  have hr : n % 2 ^ v < 2 ^ v := Nat.mod_lt _ hM
  rw [F_pow_mul]
  rcases Nat.even_or_odd' (n / 2 ^ v) with ⟨q, hq | hq⟩
  · rw [hq, F_odd_two_mul u hu, mul_zero, zero_add, norm_mul, norm_e, mul_one,
      Complex.norm_natCast]
    exact_mod_cast hr.le
  · rw [hq, F_odd_two_mul_add_one u hu, e_odd_vdc_two_mul_add_one u hu,
      show ((2 ^ v : ℕ) : ℂ) * e (u * vdc (2 * q)) + ((n % 2 ^ v : ℕ) : ℂ) * -e (u * vdc (2 * q))
        = (((2 ^ v - n % 2 ^ v : ℕ) : ℝ) : ℂ) * e (u * vdc (2 * q)) by
          rw [Nat.cast_sub hr.le]; push_cast; ring,
      norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have : 2 ^ v - n % 2 ^ v ≤ 2 ^ v := Nat.sub_le _ _
    exact_mod_cast this

/-- For `k ≥ 1`, `‖F k n‖ ≤ 2^v ≤ k` where `2^v` is the largest power of two dividing `k`. -/
theorem norm_F_le_self (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ‖F k n‖ ≤ k := by
  obtain ⟨v, u, hu, hkvu⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  have hkc : (k : ℝ) = (2 : ℝ) ^ v * ((u : ℤ) : ℝ) := by
    rw [hkvu]
    push_cast
    ring
  have hF := norm_F_le (u : ℤ) (by exact_mod_cast hu) v n
  rw [← hkc] at hF
  have hu1 : (1 : ℝ) ≤ u := by
    have : 1 ≤ u := hu.pos
    exact_mod_cast this
  have hv : (2 : ℝ) ^ v ≤ k := by
    rw [hkc]
    push_cast
    have : (0 : ℝ) ≤ 2 ^ v := by positivity
    nlinarith
  linarith

/-- The partial sums of the shifted sequence `vdc (j + 1)` are at most `k + 1`. -/
theorem norm_sum_succ_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ‖∑ j ∈ range n, e (k * vdc (j + 1))‖ ≤ k + 1 := by
  have hsum : ∑ j ∈ range n, e (k * vdc (j + 1)) = F k (n + 1) - 1 := by
    rw [F, sum_range_succ', vdc_zero, mul_zero,
      show e 0 = 1 from by simpa using e_intCast 0]
    ring
  rw [hsum]
  calc ‖F k (n + 1) - 1‖ ≤ ‖F k (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ k + 1 := by
        rw [norm_one]
        linarith [norm_F_le_self k hk (n + 1)]

/-- FC's `erdos_987.variants.linear_upper_bound` (Clunie): the van der Corput sequence, with
values in `[0, 1)`, has `A_k ≤ k` for every `k ≥ 1`. -/
theorem linear_upper_bound :
    type_of% @_root_.Erdos987.erdos_987.variants.linear_upper_bound := by
  refine ⟨vdc, vdc_mem_Ico, ?_⟩
  intro k hk
  unfold _root_.Erdos987.A
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  exact EReal.coe_le_coe_iff.2 (norm_F_le_self k hk n)

/-- FC's `erdos_987.variants.linear_upper_bound_clunie`: the shifted van der Corput sequence,
with values in `(0, 1)`, has `A_k ≤ k + 1` for every `k ≥ 1`. -/
theorem linear_upper_bound_clunie :
    type_of% @_root_.Erdos987.erdos_987.variants.linear_upper_bound_clunie := by
  refine ⟨fun j => vdc (j + 1), fun j => ⟨vdc_pos (by omega), (vdc_mem_Ico _).2⟩, ?_⟩
  intro k hk
  unfold _root_.Erdos987.A
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  exact EReal.coe_le_coe_iff.2 (norm_sum_succ_le k hk n)

/-- FC's `erdos_987.variants.linear_upper_bound_weak`: `A_k ≤ 2k`, from `A_k ≤ k + 1`. -/
theorem linear_upper_bound_weak :
    type_of% @_root_.Erdos987.erdos_987.variants.linear_upper_bound_weak := by
  refine ⟨fun j => vdc (j + 1), fun j => ⟨vdc_pos (by omega), (vdc_mem_Ico _).2⟩, ?_⟩
  intro k hk
  unfold _root_.Erdos987.A
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  refine EReal.coe_le_coe_iff.2 ((norm_sum_succ_le k hk n).trans ?_)
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end ErdosSwarm.Erdos987
