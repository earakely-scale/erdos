import ErdosSwarm.Erdos30Renewal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite ramp table with a tail estimate

We center and rescale the redistribution in Erdos30Renewal. The initial
state is the increasing ramp minus its reflection. Each step costs exactly
n(n+1) times the squared output error, and a block of n steps at least
halves the remaining energy. This gives explicit endpoint control for
the discrete table in experiments/erdos30/b3_slack/NOTES.md.
For related continuous renewal estimates see Voskresenskii, arXiv:2612.41028.
-/

namespace ErdosSwarm.Erdos30
open Finset

noncomputable section
namespace RampTable

private def v (n : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i < n then 2*(i : ℝ)+1-n else 0
  | j+1, i => if i < n then v n j (i+1) + v n j 0 / n else 0

private def e (n j : ℕ) : ℝ := v n j 0 / n
private def S (n j : ℕ) := ∑ i ∈ range n, v n j i ^ 2
private def M (n j : ℕ) := ∑ i ∈ range n, (i : ℝ) * v n j i

variable {n : ℕ}

private theorem shift (f : ℕ → ℝ) (h : f n = 0) :
    ∑ i ∈ range n, f (i+1) = (∑ i ∈ range n, f i) - f 0 := by
  rw [eq_sub_iff_add_eq, ← sum_range_succ', sum_range_succ, h, add_zero]

private theorem end_v (n j : ℕ) : v n j n = 0 := by cases j <;> simp [v]

private theorem start (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = n*((n : ℝ)-1)/2 ∧
    ∑ i ∈ range n, (i : ℝ)^2 = n*((n : ℝ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
    push_cast
    constructor <;> ring

private theorem initial_state (n : ℕ) :
    (∑ i ∈ range n, v n 0 i) = 0 ∧
    S n 0 = n*((n : ℝ)+1)*(n-1)/3 ∧ M n 0 = n*((n : ℝ)+1)*(n-1)/6 := by
  have h (i) (hi : i ∈ range n) : v n 0 i = 2*(i : ℝ)+1-n := by
    rw [v, if_pos (mem_range.mp hi)]
  unfold S M
  rw [sum_congr rfl h, sum_congr rfl (fun i hi => congrArg (· ^ 2) (h i hi)),
    sum_congr rfl (fun (i : ℕ) hi => congrArg ((i : ℝ) * ·) (h i hi))]
  have hs (x : ℝ) : (2*x+1-n)^2 = 4*x^2 + (4-4*n)*x + (1-n)^2 := by ring
  have hm (x : ℝ) : x*(2*x+1-n) = 2*x^2 + (1-n)*x := by ring
  simp only [hs, hm, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, (start n).1, (start n).2]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem step (n j i : ℕ) (hi : i ∈ range n) :
    v n (j+1) i = v n j (i+1) + e n j := by
  rw [v, if_pos (mem_range.mp hi), e]

private theorem head (hn : 0 < n) (j : ℕ) : (n : ℝ)*e n j = v n j 0 := by
  unfold e
  field_simp

private theorem mass (hn : 0 < n) (j : ℕ) : ∑ i ∈ range n, v n j i = 0 := by
  induction j with
  | zero => exact (initial_state n).1
  | succ j ih =>
    rw [sum_congr rfl (step n j), sum_add_distrib, shift _ (end_v n j), ih,
      sum_const, card_range, nsmul_eq_mul, head hn]
    ring

private theorem cost (hn : 0 < n) (j : ℕ) :
    S n (j+1) + n*((n : ℝ)+1)*e n j^2 = S n j ∧
    M n (j+1) = M n j + n*((n : ℝ)+1)/2*e n j := by
  have h := shift (n := n) (fun i => (i : ℝ)*v n j i) (by simp [end_v])
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_mul, zero_mul, one_mul,
    sum_add_distrib, shift _ (end_v n j), mass hn, sub_zero] at h
  constructor
  · unfold S
    rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (step n j i hi))]
    simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, shift _ (end_v n j), mass hn]
    rw [shift (n := n) (fun i => v n j i ^ 2) (by simp [end_v]), ← head hn j]
    ring
  · unfold M
    rw [sum_congr rfl (fun (i : ℕ) hi => congrArg ((i : ℝ) * ·) (step n j i hi))]
    simp only [mul_add, sum_add_distrib, ← sum_mul, (start n).1]
    rw [← head hn j] at h
    linarith only [h]

private theorem telescope (hn : 0 < n) (j b : ℕ) :
    S n (j+b) + n*((n : ℝ)+1)*(∑ k ∈ range b, e n (j+k)^2) = S n j ∧
    M n (j+b) = M n j + n*((n : ℝ)+1)/2*(∑ k ∈ range b, e n (j+k)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, sum_range_succ, sum_range_succ]
    constructor
    · linarith only [ih.1,(cost hn (j+b)).1]
    · linarith only [ih.2,(cost hn (j+b)).2]

-- After a full block every coordinate is a suffix sum of the n errors.
private theorem block (n j i : ℕ) (hi : i < n) :
    v n (j+n) i = ∑ k ∈ range n, if i ≤ k then e n (j+k) else 0 := by
  suffices h : ∀ b i : ℕ, b+i = n →
      v n (j+n) i = ∑ k ∈ range b, e n (j+i+k) by
    rw [h (n-i) i (by omega), ← sum_filter,
      show {k ∈ range n | i ≤ k} = Ico i n by ext; simp; omega]
    simpa [Nat.add_assoc] using
      (sum_Ico_eq_sum_range (fun k => e n (j+k)) i n).symm
  intro b i h
  rw [show j+n = j+i+b by omega]
  generalize j+i = t
  clear hi j
  induction b generalizing i with
  | zero => simp [show i = n by omega,end_v]
  | succ b ih =>
    rw [← Nat.add_assoc, step n (t+b) i (mem_range.mpr (by omega)), sum_range_succ, ih (i+1) (by omega)]

private theorem cover (hn : 0 < n) (j : ℕ) :
    (∑ i ∈ range n, ((i : ℝ)+1) * (1 + e n (j+i))) = n*((n : ℝ)+1)/2 := by
  have h := mass hn (j+n)
  rw [sum_congr rfl (fun i hi => block n j i (mem_range.mp hi)), sum_comm] at h
  have ht (k) (hk : k ∈ range n) :
      (∑ i ∈ range n, if i ≤ k then e n (j+k) else 0) = ((k : ℝ)+1) * e n (j+k) := by
    have := mem_range.mp hk
    rw [← sum_filter, show {i ∈ range n | i ≤ k} = range (k+1) by ext; simp; omega,
      sum_const, card_range, nsmul_eq_mul]
    push_cast
    rfl
  rw [sum_congr rfl ht] at h
  simp only [mul_add, mul_one, sum_add_distrib, h, (start n).1, sum_const, card_range,
    nsmul_eq_mul]
  ring

private theorem halve (hn : 0 < n) (j : ℕ) : 2*S n (j+n) ≤ S n j := by
  let z := ∑ k ∈ range n, e n (j+k)^2
  have hz : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  have h (i) (hi : i ∈ range n) : v n (j+n) i ^ 2 ≤ n*z := by
    rw [block n j i (mem_range.mp hi)]
    refine (sq_sum_le_card_mul_sum_sq (s := range n)
      (f := fun k => if i ≤ k then e n (j+k) else 0)).trans ?_
    rw [card_range]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sum_le_sum fun k _ => by split <;> simp [sq_nonneg]
  have hsum := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  change S n (j+n) ≤ _ at hsum
  have hc := (telescope hn j n).1
  change S n (j+n) + n*((n : ℝ)+1)*z = S n j at hc
  linarith only [hc, hsum, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hz]

private theorem small (hn : 0 < n) {b j : ℕ} (hb : b*n ≤ j)
    (hp : (n : ℝ)^3 ≤ 2^b) : S n j ≤ 1 := by
  have h : (2 : ℝ)^b * S n (b*n) ≤ S n 0 := by
    clear hb hp
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, Nat.succ_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (halve hn _) (by positivity)).trans ih
  have hu : S n (b*n) ≤ 1 := by
    rw [(initial_state n).2.1] at h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^b by positivity)
    linarith only [h,hp,Nat.cast_nonneg (α := ℝ) n,show (0:ℝ) ≤ n^3 by positivity]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  exact le_trans (le_of_add_le_of_nonneg_left (telescope hn (b*n) d).1.le
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))) hu

-- Read the head after at most one block, starting at an arbitrary time.
private theorem read_head {t : ℕ} (j : ℕ) (ht : t ≤ n) :
    v n (j+t) 0 = v n j t + ∑ k ∈ range t, e n (j+k) := by
  suffices h : ∀ b i : ℕ, b+i ≤ n →
      v n (j+b) i = v n j (b+i) + ∑ k ∈ range b, e n (j+k) by
    simpa using h t 0 ht
  intro b i hi
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, step n (j+b) i (mem_range.mpr (by omega)), ih (i+1) (by omega),
      sum_range_succ, show b+(i+1) = b+1+i by omega, add_assoc]

private theorem sum_bound (hn : 0 < n) (j t : ℕ) (ht : t ≤ n) :
    |∑ k ∈ range t, e n (j+k)| ≤ (n : ℝ) := by
  have hs : S n j ≤ n*((n : ℝ)+1)*n := by
    have h := (telescope hn 0 j).1
    rw [zero_add,(initial_state n).2.1] at h
    have h0 : 0 ≤ ∑ k ∈ range j, e n (0+k)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h,mul_nonneg (show (0:ℝ) ≤ n*(n+1) by positivity) h0,
      Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),show 0 ≤ (n:ℝ)^3 by positivity]
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  have he : (∑ k ∈ range t, e n (j+k)^2) ≤ (n : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)*(n+1) by positivity)
    have h0 : 0 ≤ S n (j+t) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hs,h0,(telescope hn j t).1]
  have h := sq_sum_le_card_mul_sum_sq (s := range t) (f := fun k => e n (j+k))
  rw [card_range] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, pow_two (n : ℝ)]
  exact h.trans (mul_le_mul ht' he (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem error_bound (hn : 0 < n) (j : ℕ) : |e n j| ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, head hn,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  by_cases h : j < n
  · have hj : (j : ℝ)+1 ≤ n := by exact_mod_cast h
    have hv : |v n 0 j| ≤ (n : ℝ) := by
      rw [v,if_pos h,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have hread := read_head (n := n) 0 h.le
    rw [zero_add] at hread
    rw [hread]
    exact (abs_add_le ..).trans ((add_le_add hv (sum_bound hn 0 j h.le)).trans (by linarith))
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Nat.add_comm n, read_head t le_rfl, end_v, zero_add]
    exact (sum_bound hn t n le_rfl).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

-- The initial vector drops by n-1 at its right boundary. Redistributing
-- the errors changes the comparison by at most two units per step.
private theorem jump (hn : 0 < n) {h i : ℕ} (hh : h < n) :
    1 - (4*((h : ℝ)+1)+4*i)/n ≤ (1+e n (n-1-h)) - (1+e n (n+i)) := by
  let t := n-1-h
  have ht : t < n := by unfold t; omega
  have ht' : (t : ℝ)+h+1 = n := by exact_mod_cast (by unfold t; omega : t+h+1 = n)
  let F (a : ℕ) := ∑ k ∈ range a, e n k
  have hb (a b : ℕ) : |F (a+b) - F a| ≤ (b : ℝ)*2 := by
    unfold F
    rw [sum_range_add,add_sub_cancel_left]
    exact (abs_sum_le_sum_abs ..).trans (by
      simpa using sum_le_sum (s := range b) (fun k _ => error_bound hn (a+k)))
  have ha : v n t 0 = 2*(t : ℝ)+1-n + F t := by
    simpa [v,ht,F] using read_head 0 ht.le
  have hc : v n (n+i) 0 = F (n+i) - F i := by
    rw [Nat.add_comm n i,read_head i le_rfl,end_v,zero_add]
    simp only [F,sum_range_add,add_sub_cancel_left]
  have hu := (abs_le.mp (hb t (h+1))).2
  rw [show t+(h+1) = n by omega,Nat.cast_add,Nat.cast_one] at hu
  have hl := (abs_le.mp (hb 0 i)).1
  rw [zero_add,show F 0 = 0 by simp [F]] at hl
  have hw := (abs_le.mp (hb n i)).2
  change _ ≤ (1+e n t) - (1+e n (n+i))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
    mul_sub,mul_add (n : ℝ) 1,mul_add (n : ℝ) 1,head hn,head hn]
  linarith only [ha,hc,hu,hl,hw,ht']

end RampTable

open RampTable in
/-- The ramp table with a lower bound on the drop across index n. -/
theorem exists_ramp_table_jump {n b m : ℕ} (hn : 0 < n) (hb : b*n ≤ m)
    (hp : (n : ℝ)^3 ≤ 2^b) :
    ∃ q : ℕ → ℝ,
      (∀ j, ∑ i ∈ range n, ((i : ℝ)+1) * q (j+i) = n*((n : ℝ)+1)/2) ∧
      (∑ i ∈ range m, q i ^ 2) ≤ (m : ℝ) - (n-1)/3 + 4 ∧
      (∀ j ≥ b*n, 1 - 1/(n : ℝ) ≤ q j) ∧
      (∀ h < n, ∀ i : ℕ, 1 - (4*((h : ℝ)+1)+4*i)/n ≤ q (n-1-h) - q (n+i)) := by
  have hv (j : ℕ) (hj : b*n ≤ j) (i : ℕ) (hi : i ∈ range n) :
      -1 ≤ v n j i ∧ v n j i ≤ 1 := by
    have hs : v n j i ^ 2 ≤ 1 :=
      (single_le_sum (f := fun k => v n j k ^ 2) (fun _ _ => sq_nonneg _) hi).trans
        (small hn hj hp)
    constructor <;> nlinarith
  refine ⟨fun i => 1+e n i,cover hn,?_,?_,fun _ hh _ => jump hn hh⟩
  · have hM : M n m ≤ (n : ℝ)*(n+1) := by
      calc
        _ ≤ ∑ i ∈ range n, (i : ℝ)*1 := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hv m hb i hi).2 (Nat.cast_nonneg _)
        _ ≤ _ := by simp only [mul_one,(start n).1]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hs,hm⟩ := telescope hn 0 m
    simp only [zero_add,(initial_state n).2.1,(initial_state n).2.2] at hs hm
    have hS : 0 ≤ S n m := sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq, one_pow, mul_one, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, ← mul_sum]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n*(n+1) by positivity)
    linarith only [hS,hM,hs,hm]
  · intro j hj
    have hl := (hv j hj 0 (mem_range.mpr hn)).1
    have he := div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)
    rw [neg_div] at he
    unfold e
    linarith only [he]

/-- A discrete ramp table with exact covering and explicit bounds on its
total squared mass and individual late entries. -/
theorem exists_ramp_table {n b m : ℕ} (hn : 0 < n) (hb : b*n ≤ m)
    (hp : (n : ℝ)^3 ≤ 2^b) :
    ∃ q : ℕ → ℝ,
      (∀ j, ∑ i ∈ range n, ((i : ℝ)+1) * q (j+i) = n*((n : ℝ)+1)/2) ∧
      (∑ i ∈ range m, q i ^ 2) ≤ (m : ℝ) - (n-1)/3 + 4 ∧
      (∀ j ≥ b*n, 1 - 1/(n : ℝ) ≤ q j) := by
  obtain ⟨q,hc,hs,ht,_⟩ := exists_ramp_table_jump hn hb hp
  exact ⟨q,hc,hs,ht⟩

end
end ErdosSwarm.Erdos30
