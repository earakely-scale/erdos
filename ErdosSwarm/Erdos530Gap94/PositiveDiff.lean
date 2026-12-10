import ErdosSwarm.Erdos530Gap94.GridSound

/-!
# Guarded subtraction in 96-bit lanes

`GridCheck.positiveDiff` adds a guard bit to the minuend in each lane. The
guarded difference fits in that lane, and its high bit records the comparison.
The output mask keeps the low `b` bits wherever the comparison succeeds.
-/

namespace ErdosSwarm.Erdos530Gap94.GridSound

open ErdosSwarm.Erdos530Gap428.Packed (ev ev_sub ev_add digit_ev)
open ErdosSwarm.Erdos530Gap94.GridCheck (ones positiveDiff)

private theorem lane_guarded_sub {N x y : ℕ}
    (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ k < N, lane x k < 2 ^ 95) (hyl : ∀ k < N, lane y k < 2 ^ 95)
    {j : ℕ} (hj : j < N) :
    lane ((ones N <<< 95) + x - y) j = 2 ^ 95 + lane x j - lane y j := by
  have hsub (k : ℕ) (hk : k < N) : lane y k ≤ 2 ^ 95 + lane x k := by
    have := hyl k hk
    omega
  have packed : (ones N <<< 95) + x - y =
      ev 96 (fun k => 2 ^ 95 + lane x k - lane y k) N := by
    rw [ev_sub (f := fun k => 2 ^ 95 + lane x k) (g := lane y) hsub,
      ev_add, ev_lane hx, ev_lane hy, guard_eq]
  rw [packed]
  apply digit_ev (j := j) _ hj
  intro k hk
  have := hxl k hk
  omega

/-- Each active lane returns its truncated difference modulo the output width.
Every lane beyond the packed inputs is zero. -/
theorem lane_positiveDiff_mod {N x y b : ℕ}
    (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ k < N, lane x k < 2 ^ 95) (hyl : ∀ k < N, lane y k < 2 ^ 95)
    (hb : b ≤ 95) (j : ℕ) :
    lane (positiveDiff (ones N) x y (2 ^ b - 1)) j =
      if j < N then (lane x j - lane y j) % 2 ^ b else 0 := by
  let t := (ones N <<< 95) + x - y
  let flags := (t >>> 95) &&& ones N
  have ht (k : ℕ) (hk : k < N) : lane t k = 2 ^ 95 + lane x k - lane y k :=
    lane_guarded_sub hx hy hxl hyl hk
  have hflag (k : ℕ) (hk : k < N) :
      lane flags k = if lane y k ≤ lane x k then 1 else 0 := by
    change lane ((t >>> 95) &&& ones N) k = _
    rw [lane_and, lane_ones, if_pos hk,
      Nat.and_one_is_mod, lane_bit t 95 k (by decide), ht k hk]
    have := hxl k hk
    have := hyl k hk
    split_ifs <;> omega
  have hflags : flags < 2 ^ (96 * N) := lt_of_le_of_lt Nat.and_le_right (ones_lt N)
  have hmask : 2 ^ b - 1 < 2 ^ 96 := by
    have : (2 : ℕ) ^ b ≤ 2 ^ 95 := Nat.pow_le_pow_right (by decide) hb
    omega
  obtain ⟨hwidth, hlanes⟩ := lane_mul_const (2 ^ b - 1) hflags fun k hk => by
    rw [hflag k hk]
    split_ifs
    · simpa only [mul_one] using hmask
    · simp
  change lane (t &&& (flags * (2 ^ b - 1))) j = _
  rw [mul_comm flags, lane_and]
  by_cases hj : j < N
  · rw [if_pos hj, hlanes, hflag j hj]
    by_cases hxy : lane y j ≤ lane x j
    · rw [if_pos hxy, mul_one, Nat.and_two_pow_sub_one_eq_mod, ht j hj,
        Nat.add_sub_assoc hxy, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hb),
        zero_add, Nat.mod_mod]
    · simp [hxy, Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hxy))]
  · rw [if_neg hj, lane_eq_zero hwidth (by omega), Nat.and_zero]

/-- If every truncated difference fits the mask, the packed result is exact. -/
theorem lane_positiveDiff {N x y b : ℕ}
    (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ k < N, lane x k < 2 ^ 95) (hyl : ∀ k < N, lane y k < 2 ^ 95)
    (hb : b ≤ 95) (hfit : ∀ k < N, lane x k - lane y k < 2 ^ b) (j : ℕ) :
    lane (positiveDiff (ones N) x y (2 ^ b - 1)) j =
      if j < N then lane x j - lane y j else 0 := by
  rw [lane_positiveDiff_mod hx hy hxl hyl hb]
  split_ifs with hj
  · exact Nat.mod_eq_of_lt (hfit j hj)
  · rfl

end ErdosSwarm.Erdos530Gap94.GridSound
