import ErdosSwarm

/-! The linear inequality, including width zero and a one-sided ramp. -/

open ErdosSwarm.Erdos30 Finset

example {N T : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i) (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J := (N : ℝ) + T
    let μ := ∑ i ∈ range (T+1), (i : ℝ) * p i
    let a := ∑ i ∈ range (T+1), (p i)^2
    let D := J + T - 2*μ
    (A.card : ℝ)^2 * D^2 ≤ J^2 * (D + A.card * (J+T) * a) :=
  linear_weight_bound ha hs p hp hm

example {A : Finset ℕ} (ha : A ⊆ Icc 1 0) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ)^2 * 0 ≤ 0 := by
  have h := linear_weight_bound (T := 0) ha hs (fun _ => 1) (by simp) (by simp)
  simpa only [Nat.cast_zero,zero_add,add_zero,range_one,sum_singleton,zero_mul,mul_zero,
    sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

example {N : ℕ} (hn : 1 ≤ N) : (N : ℝ)^2 ≤ (N : ℝ)^2 * (N + (N : ℝ)) := by
  have h := linear_weight_bound (A := {1}) (N := N) (T := 0) (by simp [hn])
    (by simp [IsSidon]) (fun _ => 1) (by simp) (by simp)
  simpa using h

example {A : Finset ℕ} (ha : A ⊆ Icc 1 2) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ)^2 * (10/3)^2 ≤ 9 * (10/3 + A.card * 4 * (5/9)) := by
  have h := linear_weight_bound (T := 1) ha hs (fun i => if i = 0 then 2/3 else 1/3)
    (by intro i _; split <;> norm_num) (by norm_num [sum_range_succ])
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

#print axioms linear_weight_bound
