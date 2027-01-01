import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# A finite renewal inequality for the boundary of a smoothing kernel

For a probability vector p let C = n(n+1)/2. Shift the positive indices
down one and spread p(0) uniformly over 0,…,n-1. The potential
  mean(p) + C/2 ∑ p(i)² - (4n-1)/6
is nonnegative by comparison with the ramp (n-i)₊/C. Each step uses at
least (1-(n+1)p(0)/2)² of this potential. A common perturbation
of the boundary tables lets us compare two different widths even if
only the weighted average of the tables covers.

See the discussion of Akwei's smoothing bound in
`experiments/erdos30/b2_kernels/NOTES.md`. The proof here uses only
finite sums and allows asymmetric kernels.
-/

namespace ErdosSwarm.Erdos30

open Finset

noncomputable section

namespace Renewal

variable {m n : ℕ} {p : ℕ → ℝ}

private def C (n : ℕ) : ℝ := n * ((n : ℝ)+1) / 2

private def potential (n m : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range m, (i : ℝ) * p i) + C n / 2 * (∑ i ∈ range m, p i ^ 2) -
    (4*(n : ℝ)-1)/6

private theorem ramp_sum (n : ℕ) :
    ∑ i ∈ range n, ((n : ℝ) - i)^2 = C n * (2*n+1)/3 := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [sum_range_succ']
    push_cast
    simp only [add_sub_add_right_eq_sub, ih]
    unfold C
    push_cast
    ring

private theorem potential_nonneg (hn : 0 < n) (hnm : n ≤ m)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i ∈ range m, p i = 1) :
    0 ≤ potential n m p := by
  have hc : 0 < C n := by unfold C; positivity
  let f (i : ℕ) := 2*C n*((n : ℝ)-i)*p i - (C n)^2*p i^2
  have h : ∑ i ∈ range m, f i ≤ ∑ i ∈ range n, ((n : ℝ)-i)^2 := by
    calc
      _ ≤ ∑ i ∈ range n, f i := by
        rw [← sum_sdiff (range_mono hnm)]
        apply add_le_of_nonpos_left
        apply sum_nonpos
        intro i hi'
        have hi := (mem_sdiff.mp hi').2
        have he : (n : ℝ) ≤ i := by exact_mod_cast le_of_not_gt (mt mem_range.mpr hi)
        exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))
          (hp i)).trans (by positivity))
      _ ≤ _ := sum_le_sum fun i _ => by
        unfold f
        linarith only [sq_nonneg (C n * p i - (n - i))]
  unfold f at h
  simp only [mul_assoc, sub_mul, sum_sub_distrib, ← mul_sum, hm, ramp_sum] at h
  apply nonneg_of_mul_nonneg_right _ hc
  unfold potential
  unfold C at *
  linarith only [h]

private def step (n : ℕ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  p (i+1) + if i < n then p 0 / n else 0

private theorem filter_lt_of_le (h : n ≤ m) :
    {i ∈ range m | i < n} = range n := by
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem shift_sum (f : ℕ → ℝ) (h : f m = 0) :
    ∑ i ∈ range m, f (i+1) = (∑ i ∈ range m, f i) - f 0 := by
  rw [eq_sub_iff_add_eq, ← sum_range_succ', sum_range_succ, h, add_zero]

private theorem step_sum (hnm : n ≤ m) (hend : p m = 0) (f : ℕ → ℝ) :
    ∑ i ∈ range m, step n p i * f (i+1) =
    (∑ i ∈ range m, p i * f i) - p 0 * f 0 + p 0 / n * ∑ i ∈ range n, f (i+1) := by
  simp only [step, add_mul, ite_mul, zero_mul, sum_add_distrib]
  rw [shift_sum (fun i => p i * f i) (by simp [hend]), ← sum_filter, filter_lt_of_le hnm,
    ← mul_sum]

private theorem step_mass (hn : 0 < n) (hnm : n ≤ m) (hend : p m = 0)
    (hm : ∑ i ∈ range m, p i = 1) :
    ∑ i ∈ range m, step n p i = 1 := by
  have h := step_sum hnm hend (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul, hm,
    div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] at h
  linarith

private theorem step_bound (hn : 0 < n) (hnm : n ≤ m) (hend : p m = 0)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i ∈ range m, p i = 1) :
    potential n m (step n p) + (1 - ((n : ℝ)+1)/2 * p 0)^2 ≤ potential n m p := by
  have hnr : (0 : ℝ) < n := by positivity
  have hs : ∑ i ∈ range n, ((i : ℝ)+1) = C n := by
    clear * - n
    induction n with
    | zero => simp [C]
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold C
      push_cast
      ring
  have hmean := step_sum hnm hend (fun i => (i : ℝ))
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, hs] at hmean
  rw [show p 0 / n * C n = p 0 * ((n : ℝ)+1)/2 by unfold C; field_simp] at hmean
  simp only [mul_add, mul_one, sum_add_distrib, step_mass hn hnm hend hm] at hmean
  have hsq : (∑ i ∈ range m, step n p i ^ 2) =
      (∑ i ∈ range m, p i ^ 2) - p 0 ^ 2 +
      (2 * (p 0 / n) * (∑ i ∈ range n, p (i+1)) + n * (p 0 / n)^2) := by
    have he (i : ℕ) : step n p i ^ 2 = p (i+1)^2 +
        if i < n then 2*(p 0 / n)*p (i+1) + (p 0 / n)^2 else 0 := by
      unfold step
      split <;> ring
    simp only [he, sum_add_distrib]
    rw [shift_sum (fun i => p i ^ 2) (by simp [hend]), ← sum_filter, filter_lt_of_le hnm,
      sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun i => p (i+1))
    (range_mono hnm) (fun i _ _ => hp _)
  rw [shift_sum p hend, hm] at hle
  have hpos := mul_nonneg (mul_nonneg (add_nonneg hnr.le zero_le_one) (hp 0))
    (sub_nonneg.mpr hle)
  simp only [mul_comm (step n p _) (_ : ℝ), mul_comm (p _) (_ : ℝ)] at hmean
  unfold potential
  rw [hsq]
  unfold C at *
  field_simp
  linarith only [hmean,hpos]

/-- Resolve a boundary perturbation by averaging future values. -/
private def back (n : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | b+1, i => w i - 1 + (∑ j ∈ range n, back n w b (i+1+j)) / n

private theorem back_stable (n b : ℕ) (w : ℕ → ℝ) (i : ℕ)
    (hw : ∀ j ≥ i+b, w j = 1) :
    back n w (b+1) i = back n w b i := by
  induction b generalizing i with
  | zero => simp [back, hw i (by omega)]
  | succ b ih =>
    rw [back, back]
    congr 2
    exact sum_congr rfl fun j _ => ih _ (fun k hk => hw k (by omega))


private theorem back_zero (n b : ℕ) (w : ℕ → ℝ) (i : ℕ) (hw : ∀ j ≥ i, w j = 1) :
    back n w b i = 0 := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    simp only [back, hw i le_rfl, sub_self,
      show ∀ j, back n w b (i+1+j) = 0 from fun j => ih _ (fun k hk => hw k (by omega))]
    simp

private theorem account (hn : 0 < n) (hnm : n ≤ m) (w u : ℕ → ℝ)
    (hu : ∀ i, u i = ((n : ℝ)+1)*(w i-1) + (∑ j ∈ range n, u (i+1+j))/n)
    (b t : ℕ) (hendU : ∀ i ≥ t+b, u i = 0)
    (hp : ∀ i, 0 ≤ p i) (hend : ∀ i ≥ m, p i = 0)
    (hm : ∑ i ∈ range m, p i = 1) :
    (∑ i ∈ range m, p i * u (t+i)) ≤
      potential n m p + ∑ i ∈ range b, (w (t+i)^2 - 1) := by
  induction b generalizing t p with
  | zero =>
    simpa [show ∀ i, u (t+i) = 0 from fun i => hendU _ (by omega)]
      using potential_nonneg hn hnm hp hm
  | succ b ih =>
    have hp' (i : ℕ) : 0 ≤ step n p i := by
      unfold step
      split
      · exact add_nonneg (hp _) (div_nonneg (hp _) (by positivity))
      · simpa using hp (i+1)
    have hend' (i : ℕ) (hi : m ≤ i) : step n p i = 0 := by
      simp [step, hend (i+1) (by omega), show ¬ i < n by omega]
    have h := ih (t+1) (fun i hi => hendU i (by omega)) hp' hend'
      (step_mass hn hnm (hend m le_rfl) hm)
    have hstep := step_bound hn hnm (hend m le_rfl) hp hm
    have he := step_sum hnm (hend m le_rfl) (fun i => u (t+i))
    simp only [← Nat.add_assoc, Nat.add_right_comm t _ 1, Nat.add_zero] at he
    conv_rhs at he => lhs; rhs; rhs; rw [hu t]
    rw [he, mul_add (p 0), div_mul_eq_mul_div, ← mul_div_assoc (p 0)] at h
    rw [sum_range_succ']
    simp only [← Nat.add_assoc, Nat.add_right_comm t _ 1, Nat.add_zero]
    linarith only [h,hstep,sq_nonneg (w t - ((n : ℝ)+1)/2 * p 0)]

private theorem cost (hn : 0 < n) {b : ℕ} {w u : ℕ → ℝ}
    (hu : ∀ i, u i = ((n : ℝ)+1)*(w i-1) + (∑ j ∈ range n, u (i+1+j))/n)
    (hendU : ∀ i ≥ b, u i = 0)
    (hp : ∀ i < m, 0 ≤ p i) (hm : ∑ i ∈ range m, p i = 1) :
    (∑ i ∈ range m, p i * u i) + (4*(n : ℝ)-1)/6 ≤
      (∑ i ∈ range m, (i : ℝ) * p i) +
        (n : ℝ)*(n+1)/4 * (∑ i ∈ range m, p i ^ 2) +
        (∑ i ∈ range b, w i ^ 2) - b := by
  let P (i : ℕ) := if i < m then p i else 0
  have hs (f : ℕ → ℝ) (hf : ∀ i ≥ m, f i = 0) :
      ∑ i ∈ range (m+n), f i = ∑ i ∈ range m, f i := by
    rw [sum_range_add, sum_eq_zero (s := range n) (fun i _ => hf (m+i) (by omega)), add_zero]
  have he (i : ℕ) (hi : m ≤ i) : P i = 0 := if_neg (not_lt.mpr hi)
  have he' (i : ℕ) (hi : i ∈ range m) : P i = p i := if_pos (mem_range.mp hi)
  have hm' : ∑ i ∈ range (m+n), P i = 1 := by
    rw [hs P he, sum_congr rfl he', hm]

  have h := account (p := P) hn (show n ≤ m+n by omega) w u hu b 0 (by simpa using hendU)
    (fun i => by unfold P; split; exact hp i ‹_›; exact le_rfl)
    (fun i hi => he i (by omega)) hm'
  have h0 : ∑ i ∈ range (m+n), P i * u (0+i) = ∑ i ∈ range m, p i * u i := by
    rw [hs _ (fun i hi => by simp [he i hi])]
    exact sum_congr rfl fun i hi => by rw [he' i hi, zero_add]
  have h1 : ∑ i ∈ range (m+n), (i : ℝ) * P i = ∑ i ∈ range m, (i : ℝ) * p i := by
    rw [hs _ (fun i hi => by simp [he i hi])]
    exact sum_congr rfl fun i hi => by rw [he' i hi]
  have h2 : ∑ i ∈ range (m+n), P i ^ 2 = ∑ i ∈ range m, p i ^ 2 := by
    rw [hs _ (fun i hi => by simp [he i hi])]
    exact sum_congr rfl fun i hi => by rw [he' i hi]

  rw [h0, potential, h1, h2, C] at h
  simp only [zero_add, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, mul_one] at h
  linarith only [h]

variable {ι : Type*} {s : Finset ι} {a : ι → ℝ} {P W : ι → ℕ → ℝ}

private theorem back_pos (n b : ℕ) (hm : ∀ r ∈ s, ∑ i ∈ range m, P r i = 1)
    (ha : ∑ r ∈ s, a r = 1)
    (hw : ∀ q, 1 ≤ ∑ r ∈ s, a r * ∑ i ∈ range m, P r i * W r (q+i)) (q : ℕ) :
    0 ≤ ∑ r ∈ s, a r * ∑ i ∈ range m, P r i * back n (W r) b (q+i) := by
  induction b generalizing q with
  | zero => simp [back]
  | succ b ih =>
    have he (r : ι) (hr : r ∈ s) :
        (∑ i ∈ range m, P r i * back n (W r) (b+1) (q+i)) =
        (∑ i ∈ range m, P r i * W r (q+i)) - 1 +
        (∑ j ∈ range n, ∑ i ∈ range m, P r i * back n (W r) b (q+1+j+i))/n := by
      simp only [back, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hm r hr,
        ← mul_div_assoc, mul_sum, ← sum_div]
      rw [sum_comm (s := range m) (t := range n)]
      simp only [show ∀ i j, q+i+1+j = q+1+j+i by intros; omega]
    rw [sum_congr rfl (fun r hr => congrArg (a r * ·) (he r hr))]
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ha,
      ← mul_div_assoc, mul_sum, ← sum_div]
    refine add_nonneg (sub_nonneg.mpr ?_) (div_nonneg ?_ (by positivity))
    · simpa only [mul_sum] using hw q
    · rw [sum_comm]
      exact sum_nonneg fun j _ => by simpa only [mul_sum] using ih (q+1+j)

private theorem perturb (hn : 0 < n) {b H : ℕ} {w f g : ℕ → ℝ} {v : ℝ}
    (hp : ∀ i < m, 0 ≤ p i) (hm : ∑ i ∈ range m, p i = 1)
    (hw : ∀ i ≥ b, w i = 1) (hf : ∀ i ≥ H, f i = 0)
    (hf2 : ∑ i ∈ range H, f i ^ 2 ≤ H) (hg : ∀ i ≥ H, g i = 0)
    (hv : ∀ i < m, g i = v - i)
    (hr : ∀ i, 2*g i = ((n : ℝ)+1)*f i + (∑ j ∈ range n, 2*g (i+1+j))/n)
    (d : ℝ) :
    ((n : ℝ)+1) * (∑ i ∈ range m, p i * back n w b (0+i)) +
        2*d*(v - (∑ i ∈ range m, (i : ℝ) * p i) - ∑ i ∈ range H, w i * f i) +
        (4*(n : ℝ)-1)/6 ≤
      (∑ i ∈ range m, (i : ℝ) * p i) + (n : ℝ)*(n+1)/4 * (∑ i ∈ range m, p i ^ 2) +
        (∑ i ∈ range b, w i ^ 2) - b + d^2 * H := by
  let u (i : ℕ) := ((n : ℝ)+1)*back n w b i + d*(2*g i)
  have hu (i : ℕ) : u i = ((n : ℝ)+1)*(w i+d*f i-1) + (∑ j ∈ range n, u (i+1+j))/n := by
    unfold u
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    conv_lhs =>
      lhs; rhs
      rw [← back_stable n b w i (fun j hj => hw j (by omega)), back]
    conv_lhs => rhs; rhs; rw [hr i]
    ring
  have hu0 (i : ℕ) (hi : b+H ≤ i) : u i = 0 := by
    simp [u, back_zero n b w i (fun j hj => hw j (by omega)), hg i (by omega)]
  have h := cost (w := fun i => w i+d*f i) hn hu hu0 hp hm
  have h1 : ∑ i ∈ range m, p i * u i =
      ((n : ℝ)+1) * (∑ i ∈ range m, p i * back n w b (0+i)) +
        2*d*(v - ∑ i ∈ range m, (i : ℝ) * p i) := by
    have hterm (i : ℕ) (hi : i ∈ range m) : p i * u i =
        ((n : ℝ)+1) * (p i * back n w b (0+i)) +
          2*d*(v*p i - (i : ℝ)*p i) := by
      unfold u
      rw [hv i (mem_range.mp hi), zero_add]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
      ← mul_sum, hm, mul_one]
  have h2 : ∑ i ∈ range (b+H), (w i+d*f i)^2 = (∑ i ∈ range b, w i^2) + H +
      2*d*(∑ i ∈ range H, w i*f i) + d^2*(∑ i ∈ range H, f i^2) := by
    have he (i : ℕ) : (w i+d*f i)^2 = w i^2 + 2*d*(w i*f i) + d^2*f i^2 := by ring
    simp only [he, sum_add_distrib, ← mul_sum]
    rw [sum_range_add, Nat.add_comm b H, sum_range_add (fun i => w i*f i),
      sum_range_add (fun i => f i ^ 2)]
    simp [hw, hf]
  rw [h1,h2,Nat.cast_add] at h
  linarith only [h,mul_le_mul_of_nonneg_left hf2 (sq_nonneg d)]

end Renewal

open Renewal in
/-- Finite vector smoothing with a common boundary perturbation f and
a solution g of the renewal equation. Only the weighted average has to cover. -/
theorem renewal_test_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {P W : ι → ℕ → ℝ}
    {m b H n : ℕ} (hn : 0 < n) (ha : ∀ r ∈ s, 0 ≤ a r) (ha1 : ∑ r ∈ s, a r = 1)
    (hp : ∀ r ∈ s, ∀ i < m, 0 ≤ P r i) (hm : ∀ r ∈ s, ∑ i ∈ range m, P r i = 1)
    (hw : ∀ r ∈ s, ∀ i ≥ b, W r i = 1)
    (hc : ∀ q, 1 ≤ ∑ r ∈ s, a r * ∑ i ∈ range m, P r i * W r (q+i))
    {f g : ℕ → ℝ} {v : ℝ} (hf : ∀ i ≥ H, f i = 0)
    (hf2 : ∑ i ∈ range H, f i ^ 2 ≤ H) (hg : ∀ i ≥ H, g i = 0)
    (hv : ∀ i < m, g i = v - i)
    (hr : ∀ i, 2*g i = ((n : ℝ)+1)*f i + (∑ j ∈ range n, 2*g (i+1+j))/n)
    (d : ℝ) :
    let M := ∑ r ∈ s, a r * ∑ i ∈ range m, (i : ℝ) * P r i
    let c := ∑ r ∈ s, a r * ∑ i ∈ range m, P r i ^ 2
    let D := ∑ r ∈ s, a r * ∑ i ∈ range b, W r i ^ 2
    let Z := ∑ r ∈ s, a r * ∑ i ∈ range H, W r i * f i
    (4*(n : ℝ)+2)/3 + 4*d*(v-M-Z) - 2*d^2*H ≤
      1 + 2*M + 2*(D-b) + (n : ℝ)*(n+1)/2*c := by
  have h := sum_le_sum (s := s) fun r hr' =>
    mul_le_mul_of_nonneg_left (perturb hn (hp r hr') (hm r hr') (hw r hr') hf hf2 hg hv hr d)
      (ha r hr')
  simp only [mul_add, mul_sub, mul_left_comm (a _) (_ : ℝ) (∑ _ ∈ _, _),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ha1] at h
  have hpos := mul_nonneg (show (0 : ℝ) ≤ n+1 by positivity) (back_pos n b hm ha1 hc 0)
  dsimp only
  linarith only [h,hpos]

end

end ErdosSwarm.Erdos30
