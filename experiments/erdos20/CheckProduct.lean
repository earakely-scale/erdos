import ErdosSwarm

/-! Root-import checks for products of sunflower-free families. -/

open ErdosSwarm.Erdos20
open Erdos20 (f)

example {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (f n k - 1) * (f m k - 1) ≤ f (n + m) k - 1 :=
  pred_f_mul_le_pred_f_add hn hm hk

example {n k r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (f n k - 1) ^ r ≤ f (n * r) k - 1 :=
  pred_f_pow_le_pred_f_mul hn hk hr

example {k : ℕ} (hk : 2 ≤ k) : (k - 1) ^ 2 ≤ f 2 k - 1 := by
  simpa only [f_one hk, pow_two] using
    pred_f_mul_le_pred_f_add (n := 1) (m := 1) (by decide) (by decide) hk

example : 8 ≤ f 3 3 - 1 := by
  have h :=
    pred_f_pow_le_pred_f_mul (n := 1) (k := 3) (r := 3) (by decide) (by decide) (by decide)
  norm_num [f_one (by decide : 2 ≤ 3)] at h
  exact h

example {r : ℕ} (hr : 1 ≤ r) (h : f 2 3 = 7) : 6 ^ r < f (2 * r) 3 := by
  have hpow := pred_f_pow_le_pred_f_mul (n := 2) (k := 3) (by decide) (by decide) hr
  rw [h] at hpow
  have hpos : 0 < 6 ^ r := by positivity
  change 6 ^ r ≤ f (2 * r) 3 - 1 at hpow
  omega

#print axioms ErdosSwarm.Erdos20.lt_f_iff_exists_sunflower_free
#print axioms ErdosSwarm.Erdos20.pred_f_mul_le_pred_f_add
#print axioms ErdosSwarm.Erdos20.pred_f_pow_le_pred_f_mul
