import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Vectors of natural numbers packed into one natural number

`ev B f n` is the number whose base `2 ^ B` digits are `f 0, …, f (n - 1)`.
When the digits are below `2 ^ B`, they can be read back (`digit_ev`), a product
of two packed vectors is the packed convolution (`ev_mul_ev`), and one bitwise
test compares two vectors at every index (`le_of_guard`) or bounds every digit
(`digit_lt_of_and_eq_zero`). The kernel evaluates all of these on binary
representations, so the row certificate for the 1/135 row of Erdős #530 checks
3,782 nodal inequalities with a few multiplications of long numbers.
-/

namespace ErdosSwarm.Erdos530Gap428.Packed

open Finset

/-- The number with digits `f 0, …, f (n - 1)` in base `2 ^ B`. -/
def ev (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ range n, f k * 2 ^ (B * k)

/-- The digit of `x` at index `j` in base `2 ^ B`. -/
def digit (B x j : ℕ) : ℕ := x / 2 ^ (B * j) % 2 ^ B

theorem digit_lt (B x j : ℕ) : digit B x j < 2 ^ B :=
  Nat.mod_lt _ (Nat.two_pow_pos B)

theorem ev_congr {B n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, f k = g k) :
    ev B f n = ev B g n :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

theorem ev_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    ev B (fun k => f k + g k) n = ev B f n + ev B g n := by
  simp only [ev, add_mul, sum_add_distrib]

theorem ev_const_mul (B c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ev B (fun k => c * f k) n = c * ev B f n := by
  simp only [ev, mul_sum, mul_assoc]

/-- Splitting off the lowest digit. -/
theorem ev_succ' (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ev B f (n + 1) = f 0 + 2 ^ B * ev B (fun k => f (k + 1)) n := by
  simp only [ev, sum_range_succ', mul_sum]
  rw [Nat.mul_zero, pow_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.mul_succ, pow_add]
  ring

theorem digit_zero (B x : ℕ) : digit B x 0 = x % 2 ^ B := by
  simp [digit]

theorem digit_succ (B x j : ℕ) : digit B x (j + 1) = digit B (x / 2 ^ B) j := by
  simp only [digit, Nat.mul_succ]
  rw [add_comm, pow_add, Nat.div_div_eq_div_mul]

/-- Digits below the base are read back from the packed number. -/
theorem digit_ev {B : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ k < n, f k < 2 ^ B) →
    ∀ {j : ℕ}, j < n → digit B (ev B f n) j = f j := by
  intro n f hf j
  induction j generalizing n f with
  | zero =>
    intro hj
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [digit_zero, ev_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 hj)]
  | succ j ih =>
    intro hj
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 : f 0 < 2 ^ B := hf 0 (by omega)
    rw [digit_succ, ev_succ', Nat.add_mul_div_left _ _ (Nat.two_pow_pos B),
      Nat.div_eq_of_lt h0, zero_add]
    exact ih (fun k hk => hf (k + 1) (by omega)) (by omega)

/-- A number below `2 ^ (B n)` is the packing of its first `n` digits. -/
theorem ev_digit {B : ℕ} : ∀ {n x : ℕ}, x < 2 ^ (B * n) → ev B (digit B x) n = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hx
    simp [ev, hx]
  | succ n ih =>
    intro x hx
    have hx' : x / 2 ^ B < 2 ^ (B * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B), ← pow_add]
      rwa [Nat.mul_succ] at hx
    rw [ev_succ']
    have : (fun k => digit B x (k + 1)) = digit B (x / 2 ^ B) :=
      funext fun k => digit_succ B x k
    rw [this, ih hx', digit_zero]
    exact Nat.mod_add_div x (2 ^ B)

/-- Digits past the length of a short number vanish. -/
theorem digit_eq_zero {B n x j : ℕ} (hx : x < 2 ^ (B * n)) (hj : n ≤ j) : digit B x j = 0 := by
  have : x / 2 ^ (B * j) = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left B hj)))
  simp [digit, this]

/-- Digits below the base give a number below `2 ^ (B n)`. -/
theorem ev_lt {B : ℕ} {f : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, f k < 2 ^ B) →
    ev B f n < 2 ^ (B * n) := by
  intro n
  induction n with
  | zero => intro _; simp [ev]
  | succ n ih =>
    intro hf
    have h₁ := ih fun k hk => hf k (by omega)
    have h₂ : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h₃ : (f n + 1) * 2 ^ (B * n) ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h₂
    have e : ev B f (n + 1) = ev B f n + f n * 2 ^ (B * n) := sum_range_succ _ _
    rw [e, Nat.mul_succ, pow_add, mul_comm (2 ^ (B * n))]
    rw [add_mul, one_mul] at h₃
    omega

/-- Splitting a packed vector at index `r`. -/
theorem ev_split (B : ℕ) (f : ℕ → ℕ) (r n : ℕ) :
    ev B f (r + n) = ev B f r + 2 ^ (B * r) * ev B (fun k => f (r + k)) n := by
  simp only [ev, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.mul_add, pow_add]
  ring

/-- The first `r` digits are the remainder modulo `2 ^ (B r)`. -/
theorem ev_mod {B n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ B) {r : ℕ} (hr : r ≤ n) :
    ev B f n % 2 ^ (B * r) = ev B f r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [ev_split, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (ev_lt fun k hk => hf k (by omega))

/-- Moving a packed vector up by `s` digits. -/
theorem ev_shift (B : ℕ) (f : ℕ → ℕ) (s n : ℕ) :
    ev B (fun k => if s ≤ k then f (k - s) else 0) (s + n) = 2 ^ (B * s) * ev B f n := by
  rw [ev_split]
  have h₀ : ev B (fun k => if s ≤ k then f (k - s) else 0) s = 0 :=
    sum_eq_zero fun k hk => by simp [Nat.not_le.mpr (mem_range.mp hk)]
  rw [h₀, zero_add]
  congr 1
  exact ev_congr fun k _ => by simp

/-- The packed vector of `n` ones is a repunit. -/
theorem ev_one_mul (B n : ℕ) : ev B (fun _ => 1) n * (2 ^ B - 1) = 2 ^ (B * n) - 1 := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    have e : ev B (fun _ => 1) (n + 1) = ev B (fun _ => 1) n + 1 * 2 ^ (B * n) :=
      sum_range_succ _ _
    have h₁ := Nat.two_pow_pos B
    have h₂ := Nat.two_pow_pos (B * n)
    rw [e, add_mul, ih, Nat.mul_succ, pow_add, one_mul, Nat.mul_sub, mul_one]
    have h₃ : 2 ^ (B * n) ≤ 2 ^ (B * n) * 2 ^ B := Nat.le_mul_of_pos_right _ h₁
    omega

theorem ev_one (B n : ℕ) (hB : 0 < B) :
    ev B (fun _ => 1) n = (2 ^ (B * n) - 1) / (2 ^ B - 1) := by
  have h : 0 < 2 ^ B - 1 := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  rw [← ev_one_mul, Nat.mul_div_cancel _ h]

/-- The packing of a pointwise difference. -/
theorem ev_sub {B n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, g k ≤ f k) :
    ev B (fun k => f k - g k) n = ev B f n - ev B g n := by
  refine (Nat.sub_eq_of_eq_add ?_).symm
  rw [← ev_add]
  exact ev_congr fun k hk => (Nat.sub_add_cancel (h k hk)).symm

/-- Keeping the digits below index `r`. -/
theorem ev_low (B : ℕ) (f : ℕ → ℕ) {r n : ℕ} (hr : r ≤ n) :
    ev B (fun k => if k < r then f k else 0) n = ev B f r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [ev_split]
  have h₀ : ev B (fun k => (fun k => if k < r then f k else 0) (r + k)) m = 0 :=
    sum_eq_zero fun k _ => by simp
  rw [h₀, mul_zero, add_zero]
  exact ev_congr fun k hk => by simp [hk]

/-- Keeping the digits from index `r` on. -/
theorem ev_high (B : ℕ) (f : ℕ → ℕ) {r n : ℕ} (hr : r ≤ n) :
    ev B (fun k => if r ≤ k then f k else 0) n = ev B f n - ev B f r := by
  have hsum : ev B (fun k => if k < r then f k else 0) n +
      ev B (fun k => if r ≤ k then f k else 0) n = ev B f n := by
    rw [← ev_add]
    refine ev_congr fun k _ => ?_
    by_cases h : k < r
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.not_lt.mp h]
  rw [ev_low B f hr] at hsum
  omega

/-- The packing of `(k - r) · f k`, a ramp starting at index `r`. -/
theorem ev_tsub_mul (B : ℕ) (f : ℕ → ℕ) {r n : ℕ} (hr : r ≤ n) :
    ev B (fun k => (k - r) * f k) n =
      (ev B (fun k => k * f k) n - ev B (fun k => k * f k) r) -
        r * (ev B f n - ev B f r) := by
  rw [← ev_high B _ hr, ← ev_high B f hr, ← ev_const_mul, ← ev_sub]
  · refine ev_congr fun k _ => ?_
    by_cases h : r ≤ k
    · simp only [h, if_true]
      exact Nat.sub_mul k r (f k)
    · simp [h, Nat.sub_eq_zero_of_le (Nat.not_le.mp h).le]
  · intro k _
    by_cases h : r ≤ k
    · simp only [h, if_true]
      exact Nat.mul_le_mul_right _ h
    · simp [h]

/-- The packing of `(r - k) · f k`, a ramp ending at index `r`. -/
theorem ev_rsub_mul (B : ℕ) (f : ℕ → ℕ) {r n : ℕ} (hr : r ≤ n) :
    ev B (fun k => (r - k) * f k) n = r * ev B f r - ev B (fun k => k * f k) r := by
  have h₁ : ev B (fun k => (r - k) * f k) n =
      ev B (fun k => if k < r then (r - k) * f k else 0) n :=
    ev_congr fun k _ => by
      by_cases h : k < r
      · simp [h]
      · simp [h, Nat.sub_eq_zero_of_le (Nat.not_lt.mp h)]
  rw [h₁, ev_low B _ hr, ← ev_const_mul, ← ev_sub fun k hk => Nat.mul_le_mul_right _ hk.le]
  exact ev_congr fun k _ => Nat.sub_mul r k (f k)

theorem testBit_digit {B t : ℕ} (x j : ℕ) (ht : t < B) :
    (digit B x j).testBit t = x.testBit (B * j + t) := by
  simp [digit, ← Nat.shiftRight_eq_div_pow, ht]

theorem testBit_ev {B n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ B) {j t : ℕ}
    (hj : j < n) (ht : t < B) : (ev B f n).testBit (B * j + t) = (f j).testBit t := by
  rw [← testBit_digit _ _ ht, digit_ev hf hj]

/-- One mask bounds every digit: if `x` has no bit in the upper `B - w` bits of
its first `n` digits, these digits are below `2 ^ w`. -/
theorem digit_lt_of_and_eq_zero {B w n x : ℕ} (hw : w ≤ B)
    (h : x &&& ev B (fun _ => 2 ^ B - 2 ^ w) n = 0) {j : ℕ} (hj : j < n) :
    digit B x j < 2 ^ w := by
  refine Nat.lt_pow_two_of_testBit _ fun t ht => ?_
  by_cases htB : t < B
  · have hm : ∀ k < n, (fun _ : ℕ => 2 ^ B - 2 ^ w) k < 2 ^ B := fun _ _ =>
      Nat.sub_lt (Nat.two_pow_pos B) (Nat.two_pow_pos w)
    have hbit : (ev B (fun _ => 2 ^ B - 2 ^ w) n).testBit (B * j + t) = true := by
      rw [testBit_ev hm hj htB]
      have hlt : 2 ^ w - 1 < 2 ^ B :=
        lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos)
          (Nat.pow_le_pow_right (by norm_num) hw)
      have e : 2 ^ B - 2 ^ w = 2 ^ B - (2 ^ w - 1 + 1) := by
        rw [Nat.sub_add_cancel (Nat.two_pow_pos w)]
      rw [e, Nat.testBit_two_pow_sub_succ hlt, Nat.testBit_two_pow_sub_one]
      simp [htB, Nat.not_lt.mpr ht]
    have hand := congrArg (fun y => y.testBit (B * j + t)) h
    simp only [Nat.testBit_and, hbit, Bool.and_true, Nat.zero_testBit] at hand
    rw [testBit_digit _ _ htB, hand]
  · simp [digit, htB]

/-- One guard bit per digit compares two packed vectors at every index. -/
theorem le_of_guard {B n : ℕ} (hB : 0 < B) {f g : ℕ → ℕ}
    (hf : ∀ k < n, f k < 2 ^ (B - 1)) (hg : ∀ k < n, g k < 2 ^ (B - 1))
    (h : (ev B g n + ev B (fun _ => 2 ^ (B - 1)) n - ev B f n) &&&
      ev B (fun _ => 2 ^ (B - 1)) n = ev B (fun _ => 2 ^ (B - 1)) n)
    {j : ℕ} (hj : j < n) : f j ≤ g j := by
  have hpow : 2 ^ B = 2 ^ (B - 1) + 2 ^ (B - 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hT : ev B g n + ev B (fun _ => 2 ^ (B - 1)) n - ev B f n =
      ev B (fun k => g k + 2 ^ (B - 1) - f k) n := by
    rw [← ev_add]
    refine Nat.sub_eq_of_eq_add ?_
    rw [← ev_add]
    refine ev_congr fun k hk => ?_
    have := hf k hk
    omega
  have hTlt : ∀ k < n, (fun k => g k + 2 ^ (B - 1) - f k) k < 2 ^ B := fun k hk => by
    have := hg k hk
    simp only
    omega
  have hG : ∀ k < n, (fun _ : ℕ => 2 ^ (B - 1)) k < 2 ^ B := fun _ _ => by
    simp only
    have := Nat.two_pow_pos (B - 1)
    omega
  have hbit := congrArg (fun y => y.testBit (B * j + (B - 1))) h
  simp only [Nat.testBit_and] at hbit
  rw [hT, testBit_ev hTlt hj (by omega), testBit_ev hG hj (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hge := Nat.ge_two_pow_of_testBit hbit
  have := hf j hj
  omega

/-- `p (n - 1) && … && p 0`, evaluated from the top index down. -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | n + 1 => p n && allBelow n p

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact ih h.2 k hk'
    · exact h.1

/-- Evaluate `x` before passing it on. The kernel reduces the match only after
it has the value of `x`. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

/-- Horner evaluation of a packed vector from the top digit down, for the kernel. -/
def evAcc (B : ℕ) (f : ℕ → ℕ) (n acc : ℕ) : ℕ :=
  match n with
  | 0 => acc
  | n + 1 => force (acc * 2 ^ B + f n) fun acc => evAcc B f n acc

theorem evAcc_eq (B : ℕ) (f : ℕ → ℕ) (n acc : ℕ) :
    evAcc B f n acc = acc * 2 ^ (B * n) + ev B f n := by
  induction n generalizing acc with
  | zero => simp [evAcc, ev]
  | succ n ih =>
    have e : ev B f (n + 1) = ev B f n + f n * 2 ^ (B * n) := sum_range_succ _ _
    rw [evAcc, force_eq, ih, e, Nat.mul_succ, pow_add]
    ring

theorem evAcc_zero (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : evAcc B f n 0 = ev B f n := by
  rw [evAcc_eq, zero_mul, zero_add]

section Product

open Polynomial

private noncomputable def toPoly (f : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∑ k ∈ range n, monomial k (f k)

private theorem eval_toPoly (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (toPoly f n).eval (2 ^ B) = ev B f n := by
  simp [toPoly, ev, eval_finsetSum, pow_mul]

private theorem coeff_toPoly {f : ℕ → ℕ} {n : ℕ} (hf : ∀ k, n ≤ k → f k = 0) (k : ℕ) :
    (toPoly f n).coeff k = f k := by
  simp only [toPoly, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (hf k (Nat.not_lt.mp h)).symm

/-- The convolution of two sequences. -/
def conv (f g : ℕ → ℕ) (t : ℕ) : ℕ := ∑ p ∈ antidiagonal t, f p.1 * g p.2

theorem conv_eq_zero {f g : ℕ → ℕ} {n m : ℕ} (hf : ∀ k, n ≤ k → f k = 0)
    (hg : ∀ k, m ≤ k → g k = 0) {t : ℕ} (ht : n + m ≤ t) : conv f g t = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have := mem_antidiagonal.mp hp
  rcases Nat.lt_or_ge p.1 n with h | h
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h, zero_mul]

theorem conv_eq_sum_range (f g : ℕ → ℕ) (t : ℕ) :
    conv f g t = ∑ k ∈ range (t + 1), f k * g (t - k) :=
  Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) t

theorem conv_le {f g : ℕ → ℕ} {F G : ℕ} (hf : ∀ k, f k ≤ F) (hg : ∀ k, g k ≤ G) (t : ℕ) :
    conv f g t ≤ (t + 1) * (F * G) := by
  rw [conv_eq_sum_range]
  have := sum_le_card_nsmul (range (t + 1)) (fun k => f k * g (t - k)) (F * G)
    fun k _ => Nat.mul_le_mul (hf k) (hg (t - k))
  simpa using this

/-- The product of two packed vectors is the packed convolution. -/
theorem ev_mul_ev (B : ℕ) {f g : ℕ → ℕ} {n m : ℕ} (hf : ∀ k, n ≤ k → f k = 0)
    (hg : ∀ k, m ≤ k → g k = 0) {N : ℕ} (hN : n + m ≤ N) :
    ev B f n * ev B g m = ev B (conv f g) N := by
  have hc : ∀ t, (toPoly f n * toPoly g m).coeff t = conv f g t := fun t => by
    rw [coeff_mul]
    exact sum_congr rfl fun p _ => by rw [coeff_toPoly hf, coeff_toPoly hg]
  have hdeg : (toPoly f n * toPoly g m).natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_)
    rw [hc]
    exact conv_eq_zero hf hg (by omega)
  rw [← eval_toPoly, ← eval_toPoly, ← eval_mul, eval_eq_sum_range' hdeg, sum_range_succ,
    hc N, conv_eq_zero hf hg hN, zero_mul, add_zero]
  exact sum_congr rfl fun t _ => by rw [hc, pow_mul]

end Product

end ErdosSwarm.Erdos530Gap428.Packed
