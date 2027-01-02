import ErdosSwarm.Erdos30Renewal

/-!
# Correlations of the finite ramp table

Use the centered form of the redistribution from Erdos30Renewal.
The error in replacing the correlation by a linear function of the lag
is an inner product of terminal states. The identity is exact even for
short tables. The second formula treats a ramp starting before the table.
-/

namespace ErdosSwarm.Erdos30.Polar

open Finset

/-- The centered ramp initial state and the shift with redistribution.
Only the coordinates through n are specified. -/
structure Table (n : ℕ) (v : ℕ → ℕ → ℝ) (q : ℕ → ℝ) : Prop where
  pos : 0 < n
  start : ∀ i < n, v 0 i = 2*(i : ℝ)+1-n
  last : ∀ j, v j n = 0
  output : ∀ j, v j 0 = n*(q j-1)
  step : ∀ j i, i < n → v (j+1) i = v j (i+1) + (q j-1)

variable {n : ℕ} {v : ℕ → ℕ → ℝ} {q : ℕ → ℝ}

private theorem shift (f : ℕ → ℝ) (h : f n = 0) :
    ∑ i ∈ range n, f (i+1) = (∑ i ∈ range n, f i) - f 0 := by
  rw [eq_sub_iff_add_eq, ← sum_range_succ', sum_range_succ, h, add_zero]

private theorem mass (h : Table n v q) (j : ℕ) : ∑ i ∈ range n, v j i = 0 := by
  induction j with
  | zero =>
    rw [sum_congr rfl (fun i hi => h.start i (mem_range.mp hi))]
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      simp only [← sub_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ih ⊢
      linarith
  | succ j ih =>
    rw [sum_congr rfl (fun i hi => h.step j i (mem_range.mp hi)), sum_add_distrib,
      shift _ (h.last j), ih, h.output, sum_const, card_range, nsmul_eq_mul]
    ring

private theorem mixed (h : Table n v q) (a b : ℕ) :
    ∑ i ∈ range n, v (a+1) i * v (b+1) i =
      (∑ i ∈ range n, v a i * v b i) - n*(n+1:ℝ)*(q a-1)*(q b-1) := by
  have he (i) (hi : i ∈ range n) :
      v (a+1) i * v (b+1) i = v a (i+1)*v b (i+1) + v a (i+1)*(q b-1) +
        v b (i+1)*(q a-1) + (q a-1)*(q b-1) := by
    rw [h.step a i (mem_range.mp hi),h.step b i (mem_range.mp hi)]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    shift (n := n) (fun i => v a i*v b i) (by simp [h.last]), ← sum_mul, ← sum_mul,
    shift _ (h.last a), shift _ (h.last b), mass h, mass h, h.output, h.output,
    sum_const, card_range, nsmul_eq_mul]
  ring

private theorem linear (h : Table n v q) (j : ℕ) :
    ∑ i ∈ range n, v (j+1) i * v 0 i =
      (∑ i ∈ range n, v j i * v 0 i) + n*(n+1:ℝ)*(q j-1) := by
  have he (i) (hi : i ∈ range n) :
      v (j+1) i * v 0 i = v j (i+1)*(2*((i+1:ℕ):ℝ)+1-n) -
        2*v j (i+1) + (q j-1)*v 0 i := by
    rw [h.step j i (mem_range.mp hi),h.start i (mem_range.mp hi)]
    push_cast
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    shift _ (h.last j), mass h, mass h,
    shift (n := n) (fun i => v j i*(2*(i:ℝ)+1-n)) (by simp [h.last]), h.output,
    sum_congr rfl (fun i hi => congrArg (v j i * ·) (h.start i (mem_range.mp hi)))]
  push_cast
  ring

/-- Polarized energy identity at lag t, summed over r common sites. -/
theorem lag (h : Table n v q) (r t : ℕ) :
    n*(n+1:ℝ)*(∑ j ∈ range r, q j*q (j+t)) +
      (∑ i ∈ range n, (v r i-v 0 i)*(v (r+t) i-v 0 i)) = n*(n+1:ℝ)*r := by
  have expand (j k : ℕ) :
      ∑ i ∈ range n, (v j i-v 0 i)*(v k i-v 0 i) =
        (∑ i ∈ range n, v j i*v k i) - (∑ i ∈ range n, v j i*v 0 i) -
          (∑ i ∈ range n, v k i*v 0 i) + ∑ i ∈ range n, v 0 i*v 0 i := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,Nat.succ_add,expand,mixed h,linear h,linear h,Nat.cast_succ]
    rw [expand] at ih
    linarith only [ih]

private theorem initial_values (h : Table n v q) (j i : ℕ) (hi : j+i < n) :
    v j i = 2*((j:ℝ)+i)+1-n + ∑ k ∈ range j, (q k-1) := by
  induction j generalizing i with
  | zero => simpa using h.start i (by omega)
  | succ j ih =>
    rw [h.step j i (by omega), ih (i+1) (by omega),sum_range_succ]
    push_cast
    ring

/-- Coverage by a partially overlapping ramp. The d visible entries
are multiplied by the last d coefficients of the increasing ramp. -/
theorem before_start (h : Table n v q) (d : ℕ) (hd : d ≤ n) :
    ∑ i ∈ range d, ((n:ℝ)-d+i+1)*q i = d*(d+1:ℝ)/2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he (i : ℕ) : ((n:ℝ)-(d+1:ℕ)+i+1)*q i =
        ((n:ℝ)-d+i+1)*q i - q i := by push_cast; ring
    have hh := initial_values h d 0 (by omega)
    rw [h.output,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
    rw [sum_range_succ,sum_congr rfl (fun i _ => he i),sum_sub_distrib,ih (by omega)]
    push_cast at hh ⊢
    linarith only [hh]

end ErdosSwarm.Erdos30.Polar
