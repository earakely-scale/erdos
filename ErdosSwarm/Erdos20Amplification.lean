import ErdosSwarm.Erdos20Product

/-!
# Exponential bounds at arbitrarily large sunflower ranks

For `k ≥ 2`, write `a n = f n k - 1` for the largest size of a sunflower-free family at
positive rank. Suppose `a d > C ^ d` and put `b = C ^ d`. Taking a product of `q` copies of
a family of size `a d` gives at least `(b + 1) ^ q` members. When `q ≥ b²`, the first two
terms of the binomial expansion already exceed `b ^ (q + 1)`. This absorbs the cost of rounding
a rank down to a multiple of `d` and propagates the strict inequality to every rank at least
`d * b²`.
-/

namespace ErdosSwarm.Erdos20

open Filter
open _root_.Erdos20 (f)

/-- Increasing a positive rank preserves every sunflower-free family size that is attainable. -/
theorem pred_f_le_pred_f_of_le {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k) :
    f m k - 1 ≤ f n k - 1 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hstep := pred_f_mul_le_pred_f_add (hm.trans hmn) (by decide : 1 ≤ 1) hk
    rw [f_one hk] at hstep
    exact ih.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < k - 1)).trans hstep)

private theorem pow_succ_lt_succ_pow {b q : ℕ} (hb : 1 ≤ b) (hq : b ^ 2 ≤ q) :
    b ^ (q + 1) < (b + 1) ^ q := by
  have hpos : 0 < q := (Nat.one_le_pow 2 b hb).trans hq
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hbin := pow_add_mul_le_add_pow (Nat.zero_le b) (Nat.zero_le (2 * b + 1)) (t + 1)
  simp only [Nat.cast_id, Nat.add_sub_cancel, mul_one] at hbin
  calc
    b ^ (t + 1 + 1) = b ^ t * b ^ 2 := by rw [← pow_add]
    _ ≤ b ^ t * (t + 1) := Nat.mul_le_mul_left _ hq
    _ < b ^ (t + 1) + (t + 1) * b ^ t := by
      rw [Nat.mul_comm (b ^ t)]
      exact Nat.lt_add_of_pos_left (Nat.pow_pos hb)
    _ ≤ (b + 1) ^ (t + 1) := hbin

/-- A single violation at rank `d` persists for every `n ≥ d * (C ^ d) ^ 2`. -/
theorem pow_add_one_lt_f_of_rank {k C d n : ℕ} (hk : 2 ≤ k) (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hbad : C ^ d + 1 < f d k) (hn : d * (C ^ d) ^ 2 ≤ n) :
    C ^ n + 1 < f n k := by
  let q := n / d
  have hq : (C ^ d) ^ 2 ≤ q := (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hn)
  have hblock : 1 ≤ C ^ d := Nat.one_le_pow _ _ hC
  have hqpos : 1 ≤ q := (Nat.one_le_pow _ _ hblock).trans hq
  have hfit : d * q ≤ n := Nat.mul_div_le n d
  have hseed : C ^ d + 1 ≤ f d k - 1 := by omega
  have hpow : C ^ n ≤ (C ^ d) ^ (q + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hC (Nat.lt_mul_div_succ n hd).le
  have hlt : C ^ n < f n k - 1 := calc
    C ^ n ≤ (C ^ d) ^ (q + 1) := hpow
    _ < (C ^ d + 1) ^ q := pow_succ_lt_succ_pow hblock hq
    _ ≤ (f d k - 1) ^ q := Nat.pow_le_pow_left hseed q
    _ ≤ f (d * q) k - 1 := pred_f_pow_le_pred_f_mul hd hk hqpos
    _ ≤ f n k - 1 := pred_f_le_pred_f_of_le (Nat.mul_pos hd hqpos) hfit hk
  omega

/-- An exponential upper bound at arbitrarily large ranks holds at every positive rank
with the same base and the same additive one. -/
theorem frequently_f_le_pow_add_one_iff {k C : ℕ} (hk : 2 ≤ k) (hC : 1 ≤ C) :
    (∃ᶠ n : ℕ in atTop, f n k ≤ C ^ n + 1) ↔ ∀ n ≥ 1, f n k ≤ C ^ n + 1 := by
  constructor
  · intro h d hd
    by_contra! hbad
    exact h (Filter.eventually_atTop.2
      ⟨d * (C ^ d) ^ 2, fun n hn => (pow_add_one_lt_f_of_rank hk hC hd hbad hn).not_ge⟩)
  · intro h
    exact ((eventually_ge_atTop 1).mono h).frequently

private theorem f_le_one_of_petals_le_one {n k : ℕ} (hk : k ≤ 1) : f n k ≤ 1 := by
  apply Nat.sInf_le
  intro α F hF
  interval_cases k
  · exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩
  · obtain ⟨A, hA⟩ := F.nonempty_of_ncard_ne_zero (by omega : F.ncard ≠ 0)
    exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton _, isSunflower_singleton _⟩

/-- The sunflower conjecture is equivalent to an exponential bound along an unbounded
set of ranks for each petal count `k ≥ 2`. -/
theorem erdos_20_iff_frequently_f_le_pow_add_one :
    (type_of% @_root_.Erdos20.erdos_20) ↔
      ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, f n k ≤ C ^ n + 1 := by
  constructor
  · rintro ⟨c, h⟩ k _
    refine ⟨max (c k) 1, le_max_right _ _, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h n k hn).le.trans ((Nat.pow_le_pow_left (le_max_left _ _) n).trans (Nat.le_succ _))
  · intro h
    choose C hC hfreq using fun k : ℕ => h (max k 2) (le_max_right _ _)
    refine ⟨fun k => C k + 2, fun n k hn => ?_⟩
    have hbound : f n k ≤ C k ^ n + 1 := by
      by_cases hk : 2 ≤ k
      · apply (frequently_f_le_pow_add_one_iff hk (hC k)).mp _ n hn
        simpa [max_eq_left hk] using hfreq k
      · exact (f_le_one_of_petals_le_one (by omega)).trans (by omega)
    calc
      f n k ≤ C k ^ n + 1 := hbound
      _ ≤ (C k + 1) ^ n := by
        simpa only [one_pow] using pow_add_pow_le (Nat.zero_le (C k)) (Nat.zero_le 1) hn.ne'
      _ < (C k + 2) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hn.ne'

end ErdosSwarm.Erdos20
