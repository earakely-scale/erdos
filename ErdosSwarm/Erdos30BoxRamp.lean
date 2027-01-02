import Mathlib.Tactic

/-!
# Short averages controlled by a longer ramp

For the residue counts in Erdős #30, subtract a short box from the
quadratic form of the ramp. A telescoping identity compares the two
forms even for signed data. All indexing here is cyclic.
-/

noncomputable section
namespace ErdosSwarm.Erdos30.TwoWidths
open Finset

variable {G : Type*} [AddCommGroup G]

/-- Decreasing probability ramp on the first n sites. -/
def p (n i : ℕ) : ℝ := 2*((n:ℝ)-i)/(n*(n+1))

/-- Uniform probability on the first b sites. -/
def box (b i : ℕ) : ℝ := if i < b then 1/(b:ℝ) else 0

/-- Average of translates, using a common step g. -/
def mix (g : G) (n : ℕ) (w : ℕ → ℝ) (f : G → ℝ) (x : G) :=
  ∑ i ∈ range n, w i * f (x+i • g)

/-- The ramp with its order reversed. -/
def rev (n i : ℕ) := p n (n-1-i)

private theorem diff (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, ((n:ℝ)-i)*(f i-f (i+1)) =
      n*f 0 - ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have h (i : ℕ) :
        ((n:ℝ)+1-i)*(f i-f (i+1)) = (n-i)*(f i-f (i+1)) + (f i-f (i+1)) := by ring
    simp_rw [h]
    rw [sum_add_distrib, ih, sum_range_sub']
    ring

private theorem one_step (g : G) (f : G → ℝ) {n : ℕ} (hn : 0 < n) (x : G) :
    let P := mix g n (p n) f
    let R := mix g n (rev n) f
    2*f x = ((n:ℝ)+1)*(P x-P (x+g)) + (P (x+g)+R (x+g)) := by
  intro P R
  have he (i : ℕ) : x+g+i • g = x+(i+1) • g := by rw [succ_nsmul]; abel
  have a : P x - P (x+g) = 2/((n:ℝ)*(n+1)) *
      (n*f x - ∑ i ∈ range n, f (x+g+i • g)) := by
    have d := diff n (fun i => f (x+i • g))
    simp only [zero_smul, add_zero, ← he] at d
    unfold P mix
    rw [← sum_sub_distrib, ← d, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold p
    ring
  have b : P (x+g)+R (x+g) = 2/(n:ℝ) * ∑ i ∈ range n, f (x+g+i • g) := by
    unfold P R mix
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    unfold rev p
    rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub hn, Nat.cast_one]
    field_simp
    ring
  rw [a,b]
  field_simp
  ring

/-- A box is the difference of two ramps plus a sum of translated
ramps in both orientations. -/
theorem box_identity (g : G) (f : G → ℝ) {n b : ℕ} (hb : 0 < b) (h : b ≤ n) (x : G) :
    let P := mix g n (p n) f
    let R := mix g n (rev n) f
    2*b*mix g n (box b) f x = ((n:ℝ)+1)*(P x-P (x+b • g)) +
      ∑ i ∈ range b, (P (x+(i+1) • g)+R (x+(i+1) • g)) := by
  intro P R
  have e : (b:ℝ)*mix g n (box b) f x = ∑ i ∈ range b, f (x+i • g) := by
    unfold mix box
    simp only [ite_mul, zero_mul, ← sum_filter]
    rw [show {i ∈ range n | i < b} = range b by ext; simp; omega, mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  have s := sum_congr (s₁ := range b) rfl
    (fun i _ => one_step g f (hb.trans_le h) (x+i • g))
  have he (i : ℕ) : x+i • g+g = x+(i+1) • g := by rw [succ_nsmul, add_assoc]
  change (∑ i ∈ range b, 2*f (x+i • g)) =
    ∑ i ∈ range b, (((n:ℝ)+1)*(P (x+i • g)-P (x+i • g+g)) +
      (P (x+i • g+g)+R (x+i • g+g))) at s
  simp only [he, ← mul_sum] at s
  rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun i => P (x+i • g)),
    zero_smul, add_zero] at s
  rw [mul_assoc, e, s]

variable [Fintype G]

private theorem shift (y : G) (f : G → ℝ) : ∑ x, f (x+y) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight y) f

private theorem same (g : G) (f : G → ℝ) (n : ℕ) :
    ∑ x, mix g n (rev n) f x ^ 2 = ∑ x, mix g n (p n) f x ^ 2 := by
  have expand (w : ℕ → ℝ) :
      ∑ x, mix g n w f x ^ 2 =
        ∑ i ∈ range n, ∑ j ∈ range n, ∑ x,
          w i * f (x+i • g) * (w j * f (x+j • g)) := by
    simp only [mix, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [expand, expand]
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have h (i : ℕ) (hi : i ∈ range n) : (n-1-i) • g + i • g = (n-1) • g := by
    rw [← add_smul, Nat.sub_add_cancel (by have := mem_range.mp hi; omega)]
  let y := i • g+j • g-(n-1) • g
  conv_rhs => rw [← shift y]
  apply sum_congr rfl
  intro x _
  rw [show x+y+(n-1-i) • g = x+j • g by unfold y; rw [← h i hi]; abel,
      show x+y+(n-1-j) • g = x+i • g by unfold y; rw [← h j hj]; abel]
  unfold rev
  ring

private theorem dot (t f : G → ℝ) (y : G) :
    2 * (∑ x, t x * f (x+y)) ≤ (∑ x, t x ^ 2) + ∑ x, f x ^ 2 := by
  rw [← shift y (fun x => f x ^ 2), ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (t x - f (x+y))]

/-- With n+1 = 10b, the short box energy is at most 121 times the
ramp energy. The input can be any signed function. -/
theorem box_energy_le (g : G) (f : G → ℝ) {n b : ℕ} (hb : 0 < b) (h : n+1 = 10*b) :
    ∑ x, mix g n (box b) f x ^ 2 ≤ 121 * ∑ x, mix g n (p n) f x ^ 2 := by
  let P := mix g n (p n) f
  let R := mix g n (rev n) f
  let B := mix g n (box b) f
  let t (x : G) := B x / 11
  let U := ∑ x, t x ^ 2
  let V := ∑ x, P x ^ 2
  have hu : ∑ x, B x ^ 2 = 121 * U := by
    unfold U t
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have two (y : G) :
      ∑ x, t x * (P (x+y)+R (x+y)) ≤ U+V := by
    simp only [mul_add, sum_add_distrib]
    have dr := dot t R y
    rw [show ∑ x, R x ^ 2 = V from same g f n] at dr
    linarith only [dr,dot t P y]
  have first : ∑ x, t x * (P x-P (x+b • g)) ≤ U+V := by
    simp only [mul_sub, sum_sub_distrib]
    have a := dot t P 0
    have d := dot t (fun x => -P x) (b • g)
    simp only [add_zero] at a
    simp only [neg_sq, mul_neg, sum_neg_distrib] at d
    linarith only [a,d]
  have h' : (n:ℝ)+1 = 10*b := by exact_mod_cast h
  have hs : 22*b*U ≤ ((n:ℝ)+1)*(U+V) + b*(U+V) := by
    calc
      _ = ∑ x, t x * (2*b*B x) := by
        unfold U
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by unfold t; ring
      _ = ((n:ℝ)+1)*(∑ x, t x * (P x-P (x+b • g))) +
          ∑ i ∈ range b, ∑ x, t x * (P (x+(i+1) • g)+R (x+(i+1) • g)) := by
        rw [sum_comm (s := range b), mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        unfold B
        rw [box_identity g f hb (show b ≤ n by omega), ← mul_sum]
        dsimp only [P,R]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left first (by positivity))
        ((sum_le_sum fun i _ => two ((i+1) • g)).trans (by simp [mul_add]))
  rw [h'] at hs
  change (∑ x, B x ^ 2) ≤ 121 * V
  rw [hu]
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ) by positivity)
  linarith only [hs]

end ErdosSwarm.Erdos30.TwoWidths
