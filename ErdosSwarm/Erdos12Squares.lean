import FormalConjectures.ErdosProblems.«12»

/-!
# Erdős Problem 12: squares of primes `≡ 3 (mod 4)` form a good set

FC's textbook fact `Erdos12.isGood_example`: the set `{p ^ 2 | p prime, p ≡ 3 (mod 4)}` is good,
i.e. infinite with no `a, b, c` in it such that `a ∣ b + c` and `a < b`, `a < c`, unless `b = c`.

* Infinite: Dirichlet's theorem gives primes `p ≡ 3 (mod 4)` above every bound, and `p ^ 2 ≥ p`.
* The divisibility condition never occurs. Let `a = p ^ 2`, `b = q ^ 2`, `c = r ^ 2`. If
  `p ∣ q ^ 2 + r ^ 2` and `p ∤ r`, then `(q / r) ^ 2 = -1` in `ZMod p`, impossible for
  `p ≡ 3 (mod 4)`. So `p ∣ r`, and since `r` is prime, `p = r`, contradicting `p ^ 2 < r ^ 2`.

In fact the proof shows more (`not_sq_dvd_sq_add_sq`): if `p ≡ 3 (mod 4)` is prime and `p ∣ q² + r²`
with `r` prime, then `r = p`.
-/

open _root_.Erdos12

namespace ErdosSwarm.Erdos12

/-- A prime `p ≡ 3 (mod 4)` dividing `q ^ 2 + r ^ 2` divides `r`. -/
lemma dvd_of_dvd_sq_add_sq {p q r : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (h : p ∣ q ^ 2 + r ^ 2) : p ∣ r := by
  have := Fact.mk hp
  by_contra hr
  have hr0 : (r : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have h0 : (q : ZMod p) ^ 2 + (r : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (q ^ 2 + r ^ 2) p).2 h
    push_cast at this
    exact this
  have hsq : ((q : ZMod p) / r) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hr0)]
    linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hp3

/-- If a prime `p ≡ 3 (mod 4)` divides `q ^ 2 + r ^ 2` with `r` prime, then `r = p`. -/
lemma eq_of_dvd_sq_add_sq {p q r : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hr : r.Prime)
    (h : p ∣ q ^ 2 + r ^ 2) : r = p :=
  ((Nat.prime_dvd_prime_iff_eq hp hr).1 (dvd_of_dvd_sq_add_sq hp hp3 h)).symm

/-- No square of a prime `p ≡ 3 (mod 4)` divides `q ^ 2 + r ^ 2` for a prime `r` with `p < r`. -/
lemma not_sq_dvd_sq_add_sq {p q r : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hr : r.Prime)
    (hpr : p < r) : ¬ p ^ 2 ∣ q ^ 2 + r ^ 2 := fun h =>
  hpr.ne' (eq_of_dvd_sq_add_sq hp hp3 hr (dvd_trans (dvd_pow_self p two_ne_zero) h))

/-- Primes `≡ 3 (mod 4)` exist above every bound (Dirichlet). -/
lemma exists_prime_gt_mod_four_eq_three (n : ℕ) : ∃ p > n, p.Prime ∧ p % 4 = 3 := by
  obtain ⟨p, hpn, hp, h3⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := 3)
    (by decide) n
  refine ⟨p, hpn, hp, ?_⟩
  have : ((p % 4 : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_mod]; exact_mod_cast h3
  have hlt : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [ZMod.natCast_eq_natCast_iff'] at this
  simpa [Nat.mod_eq_of_lt hlt] using this

/-- The set of squares of primes `≡ 3 (mod 4)`, as in FC. -/
abbrev S : Set ℕ := {p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)}

lemma infinite_S : S.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨p, hpn, hp, hp3⟩ := exists_prime_gt_mod_four_eq_three n
  refine ⟨p ^ 2, ⟨p, hp3, hp, rfl⟩, ?_⟩
  calc n < p := hpn
    _ ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p

/-- **Erdős #12, textbook example.** The squares of primes `≡ 3 (mod 4)` form a good set; the
divisibility condition `a ∣ b + c`, `a < b`, `a < c` never holds in it. -/
theorem isGood_example : IsGood S := by
  refine ⟨infinite_S, ?_⟩
  rintro _ ⟨p, hp3, hp, rfl⟩ _ ⟨q, -, -, rfl⟩ _ ⟨r, -, hr, rfl⟩ hdvd - hlt
  exact absurd hdvd (not_sq_dvd_sq_add_sq hp hp3 hr
    (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le r) hlt))

end ErdosSwarm.Erdos12
