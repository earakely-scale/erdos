import ErdosSwarm.Erdos770

/-!
# Erdős Problem 770: `h n` is unbounded on odd `n`

FC's `erdos_770.variants.odd_h_unbounded`, described as "easy to see" in [Er74b].

Fix `m`. By Dirichlet's theorem there is a prime `q ≡ -1 (mod 8 · m!)`. Then:
* `q ≡ 7 (mod 8)`, so `2` is a square mod `q` and `q ≡ 3 (mod 4)`;
* for an odd prime `p ≤ m`, `q ≡ -1 (mod p)`. If `p ≡ 1 (mod 4)`, then `-1` is a square mod `p`, so
  `p` is a square mod `q` by reciprocity. If `p ≡ 3 (mod 4)`, then `-1` is not a square mod `p`, so
  again `p` is a square mod `q` (both are `3 mod 4`).
So every `i ≤ m` is a square mod `q`. With `n = (q - 1) / 2`, which is odd, Euler's criterion gives
`i ^ n ≡ 1 (mod q)` for `1 ≤ i ≤ m`. So `q` divides `2 ^ n - 1, …, m ^ n - 1`, and `h n > m`.
`h n ≤ n + 1` is finite by the accepted `G_eq_one_of_lt`.
-/

open _root_.Erdos770

namespace ErdosSwarm.Erdos770

/-- A prime `p ≤ m` is a square modulo a prime `q ≡ -1 (mod 8 · m!)`. -/
lemma isSquare_prime_of_eq_neg_one {m q p : ℕ} (hq : q.Prime)
    (hqm : (q : ZMod (8 * m.factorial)) = -1) (hp : p.Prime) (hpm : p ≤ m) :
    IsSquare (p : ZMod q) := by
  have := Fact.mk hq
  have := Fact.mk hp
  have h8 : 8 ∣ 8 * m.factorial := dvd_mul_right 8 _
  have hdvd : p ∣ 8 * m.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpm) 8
  have hq8 : (q : ZMod 8) = -1 := by
    have := congrArg (ZMod.castHom h8 (ZMod 8)) hqm
    rwa [map_natCast, map_neg, map_one] at this
  have hqp : (q : ZMod p) = -1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod p)) hqm
    rwa [map_natCast, map_neg, map_one] at this
  have hq7 : q % 8 = 7 := by
    rw [← ZMod.val_natCast, hq8]
    rfl
  have hq2 : q ≠ 2 := by omega
  have hq3 : q % 4 = 3 := by omega
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have := (ZMod.exists_sq_eq_two_iff (p := q) hq2).2 (Or.inr hq7)
    simpa using this
  have hp2 : p ≠ 2 := by omega
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hq2, hqp]
    exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  · have hpq : p ≠ q := by
      rintro rfl
      rw [ZMod.natCast_self] at hqp
      exact one_ne_zero (neg_eq_zero.mp hqp.symm)
    have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 hpq
    rw [hqp] at hiff
    by_contra hns
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 (hiff.2 hns) hp3

/-- Every `i ≤ m` is a square modulo a prime `q ≡ -1 (mod 8 · m!)`. -/
lemma isSquare_of_le {m q : ℕ} (hq : q.Prime) (hqm : (q : ZMod (8 * m.factorial)) = -1)
    (i : ℕ) (him : i ≤ m) : IsSquare (i : ZMod q) := by
  revert him
  induction i using Nat.recOnMul with
  | zero => intro _; exact ⟨0, by simp⟩
  | one => intro _; exact ⟨1, by simp⟩
  | prime p hp => exact isSquare_prime_of_eq_neg_one hq hqm hp
  | mul a b ha hb =>
    intro hab
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact ⟨0, by simp⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact ⟨0, by simp⟩
    push_cast
    exact (ha ((Nat.le_mul_of_pos_right a hb0).trans hab)).mul
      (hb ((Nat.le_mul_of_pos_left b ha0).trans hab))

/-- For every `m` there is an odd `n` with `h n > m`. -/
theorem exists_odd_lt_toNat_h (m : ℕ) : ∃ n, Odd n ∧ m < (h n).toNat := by
  have : NeZero (8 * (m + 2).factorial) := ⟨by positivity⟩
  obtain ⟨q, hqgt, hq, hqm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 8 * (m + 2).factorial)
      (a := -1) isUnit_one.neg (m + 2)
  have := Fact.mk hq
  have h8 : 8 ∣ 8 * (m + 2).factorial := dvd_mul_right 8 _
  have hq8 : (q : ZMod 8) = -1 := by
    have := congrArg (ZMod.castHom h8 (ZMod 8)) hqm
    rwa [map_natCast, map_neg, map_one] at this
  have hq7 : q % 8 = 7 := by
    rw [← ZMod.val_natCast, hq8]
    rfl
  set n := q / 2 with hn
  have hn_odd : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hn0 : 0 < n := by omega
  -- `q` divides `2 ^ n - 1, …, k ^ n - 1` for every `k ≤ m + 2`.
  have hdvd : ∀ k, k ≤ m + 2 → q ∣ G n k := by
    intro k hk
    rw [dvd_G_iff]
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hsq := isSquare_of_le hq hqm i (by omega)
    have hne : (i : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqi
      have := Nat.le_of_dvd (by omega) hqi
      omega
    exact (ZMod.euler_criterion q hne).1 hsq
  have hG : ∀ k, k ≤ m + 2 → G n k ≠ 1 := by
    intro k hk hk1
    have := hdvd k hk
    rw [hk1, Nat.dvd_one] at this
    exact hq.one_lt.ne' this
  -- `h n ≥ m + 3`.
  have hle : ((m + 3 : ℕ) : ℕ∞) ≤ h n := by
    rw [h_eq_sInf]
    refine le_sInf fun x hx => ?_
    have hxt := ne_top_of_mem hx
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hxt
    have hxG : G n k = 1 := by simpa using hx.2
    by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    exact hG k (by omega) hxG
  -- `h n ≤ n + 1`.
  have hfin : h n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ((n + 1 : ℕ) : ℕ∞)) (ENat.natCast_ne_top _) ?_
    rw [h_eq_sInf]
    refine sInf_le ⟨?_, ?_⟩
    · have : 2 < n + 1 := by omega
      exact_mod_cast this
    · rw [ENat.toNat_natCast]
      exact G_eq_one_of_lt hn0 (Nat.lt_succ_self n)
  refine ⟨n, hn_odd, ?_⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hk] at hle ⊢
  rw [ENat.toNat_natCast]
  have := Nat.cast_le.mp hle
  omega

/-- **Erdős #770, `odd_h_unbounded`.** The values of `h n` for odd `n` are unbounded. -/
theorem odd_h_unbounded : Set.Unbounded (· ≤ ·) (ENat.toNat '' (h '' Odd)) := by
  intro a
  obtain ⟨n, hn, hlt⟩ := exists_odd_lt_toNat_h a
  exact ⟨(h n).toNat, ⟨h n, ⟨n, hn, rfl⟩, rfl⟩, not_le.mpr hlt⟩

end ErdosSwarm.Erdos770
