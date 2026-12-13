import Mathlib
import FormalConjectures.ErdosProblems.«977»
import ErdosSwarm.Erdos977Partial

/-!
# Erdős #977 `variants.schinzel`, Aurifeuillian route: the prime-factor part (T1)

Schinzel [Sc62] proved `P(2^n - 1) > 2n` for `n > 12` (FC's `Erdos977.erdos_977.variants.schinzel`).
The accepted `ErdosSwarm.Erdos977` reduces it to `n = 4m` with `m` odd, `n + 1` prime and
`ord_{n+1}(2) = n`. This file proves that case from a size bound, following Schinzel's argument
in `ℤ[i]`: with `β = 1 + i` and `F z m = N(Φ_m(z))` for `z = ±β`,

* `norm_mul_norm`: `N(β^m - 1) · N(β^m + 1) = 4^m + 1` for odd `m`, and `F_dvd_four_pow`:
  `F (±β) m ∣ 4^m + 1`;
* `not_dvd_both`: no prime divides both `F β m` and `F (-β) m`;
* `new_prime`: a prime `r ∤ m` dividing `F (±β) m` has `4m ∣ r - 1` (`2^m` is a square root of
  `-1` mod `r`, so `Φ_m` has a root `γ` with `γ^4 = -4`, which has order `m`);
* `old_prime`: a prime `r ∣ m` divides `F (±β) m` at most once (lifting the exponent on
  `4^m + 1` over `4^(m/r) + 1`);
* `exists_new_prime`: so `m < F z m` gives a prime `r ∤ m` of `F z m`;
* `two_mul_lt_of_lt_F`: if `m < F β m` and `m < F (-β) m`, the two new primes are distinct and
  `≡ 1 (mod 4m)`, so one is `> 8m`; it divides `4^m + 1 ∣ 2^(4m) - 1`, so `P(2^(4m) - 1) > 2 · 4m`;
* `schinzel_of_size`: FC's statement follows from the size bound
  `m < N(Φ_m(±(1 + i)))` for odd `m ≥ 7` (task T2, `m_lt_norm_cyclotomic`), taken as a
  hypothesis with exactly its type.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos977Aurif.Primes

open Polynomial

/-- `β = 1 + i` in the Gaussian integers. -/
def β : GaussianInt := ⟨1, 1⟩

/-- `F z m = N(Φ_m(z))`. -/
noncomputable def F (z : GaussianInt) (m : ℕ) : ℤ := ((cyclotomic m GaussianInt).eval z).norm

theorem β_sq : β ^ 2 = ⟨0, 2⟩ := by decide

theorem norm_eq_sq (x : GaussianInt) : x.norm = x.re ^ 2 + x.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

/-- For odd `m`, `N(β^m - 1) · N(β^m + 1) = 4^m + 1`. -/
theorem norm_mul_norm (m : ℕ) (hm : Odd m) :
    (β ^ m - 1).norm * (β ^ m + 1).norm = 4 ^ m + 1 := by
  rw [← Zsqrtd.norm_mul]
  have : (β ^ m - 1) * (β ^ m + 1) = (β ^ 2) ^ m - 1 := by ring
  rw [this, β_sq]
  obtain ⟨k, rfl⟩ := hm
  have h2 : (⟨0, 2⟩ : GaussianInt) ^ 2 = (((-4 : ℤ)) : GaussianInt) := by decide
  rw [pow_succ, pow_mul, h2, ← Int.cast_pow, norm_eq_sq]
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, Zsqrtd.re_one, Zsqrtd.im_one]
  have h16 : ((-4 : ℤ)) ^ k * ((-4 : ℤ)) ^ k = 4 ^ (2 * k) := by rw [← mul_pow, pow_mul]; norm_num
  rw [pow_succ 4]
  linear_combination 4 * h16

theorem norm_dvd_norm {x y : GaussianInt} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

/-- `Φ_m(z) ∣ z^m - 1`, so `F z m ∣ N(z^m - 1)`. -/
theorem F_dvd (z : GaussianInt) (m : ℕ) : F z m ∣ (z ^ m - 1).norm := by
  apply norm_dvd_norm
  simpa using Polynomial.eval_dvd (x := z) (cyclotomic.dvd_X_pow_sub_one m GaussianInt)

theorem norm_neg_β_pow (m : ℕ) (hm : Odd m) : ((-β) ^ m - 1).norm = (β ^ m + 1).norm := by
  rw [hm.neg_pow, show -β ^ m - 1 = -(β ^ m + 1) by ring, Zsqrtd.norm_neg]

theorem norm_dvd_four_pow {z : GaussianInt} (hz : z = β ∨ z = -β) {m : ℕ} (hm : Odd m) :
    (z ^ m - 1).norm ∣ 4 ^ m + 1 := by
  rcases hz with rfl | rfl
  · exact ⟨_, (norm_mul_norm m hm).symm⟩
  · rw [norm_neg_β_pow m hm]
    exact ⟨_, ((norm_mul_norm m hm).symm.trans (mul_comm _ _))⟩

theorem F_dvd_four_pow {z : GaussianInt} (hz : z = β ∨ z = -β) {m : ℕ} (hm : Odd m) :
    F z m ∣ 4 ^ m + 1 :=
  (F_dvd z m).trans (norm_dvd_four_pow hz hm)

theorem norm_β_pow (m : ℕ) : (β ^ m).norm = 2 ^ m := by
  induction m with
  | zero => simp [Zsqrtd.norm_one]
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]; rfl

theorem norm_sub_add_norm_add (x : GaussianInt) :
    (x - 1).norm + (x + 1).norm = 2 * (x.norm + 1) := by
  simp only [norm_eq_sq, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_one, Zsqrtd.im_one]
  ring

/-- A prime cannot divide both `F β m` and `F (-β) m`. -/
theorem not_dvd_both {m p : ℕ} (hm : Odd m) (hp : p.Prime) (h1 : (p : ℤ) ∣ F β m)
    (h2 : (p : ℤ) ∣ F (-β) m) : False := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have a1 : (p : ℤ) ∣ (β ^ m - 1).norm := h1.trans (F_dvd β m)
  have a2 : (p : ℤ) ∣ (β ^ m + 1).norm := by
    rw [← norm_neg_β_pow m hm]; exact h2.trans (F_dvd _ m)
  have hsum : (p : ℤ) ∣ 2 * (2 ^ m + 1) := by
    rw [← norm_β_pow m, ← norm_sub_add_norm_add]; exact dvd_add a1 a2
  have hprod : (p : ℤ) ∣ 4 ^ m + 1 := by
    rw [← norm_mul_norm m hm]; exact dvd_mul_of_dvd_left a1 _
  obtain ⟨k, hk⟩ := hm
  have hodd : ¬ (2 : ℤ) ∣ 4 ^ m + 1 := by
    rw [hk, pow_succ, pow_mul]; omega
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst this; exact hodd (by exact_mod_cast hprod)
  have h3 : (p : ℤ) ∣ 2 ^ m + 1 := (hp'.dvd_or_dvd hsum).resolve_left hp2
  apply hp2
  have : (2 : ℤ) = (4 ^ m + 1) - (2 ^ m + 1) * (2 ^ m - 1) := by
    rw [show (4 : ℤ) ^ m = (2 ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
  rw [this]; exact dvd_sub hprod (dvd_mul_of_dvd_left h3 _)

theorem two_not_dvd {m : ℕ} (hm : Odd m) : ¬ (2 : ℤ) ∣ 4 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, pow_mul]; omega

theorem coprime_four {m : ℕ} (hm : Odd m) : Nat.Coprime 4 m := by
  have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hm)
  simpa using this

/-- **New primes.** A prime `r ∤ m` dividing `F (±β) m` satisfies `4m ∣ r - 1`. -/
theorem new_prime {z : GaussianInt} (hz : z = β ∨ z = -β) {m r : ℕ} (hm : Odd m)
    (hr : r.Prime) (hrm : ¬ r ∣ m) (hF : (r : ℤ) ∣ F z m) : 4 * m ∣ r - 1 := by
  have := Fact.mk hr
  have h4 : (r : ℤ) ∣ 4 ^ m + 1 := hF.trans (F_dvd_four_pow hz hm)
  have hr2 : r ≠ 2 := by
    rintro rfl; exact two_not_dvd hm (by exact_mod_cast h4)
  have : Fact (2 < r) := ⟨lt_of_le_of_ne hr.two_le (Ne.symm hr2)⟩
  have h4' : (4 : ZMod r) ^ m + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h4
    push_cast at this; exact this
  set ι : ZMod r := 2 ^ m with hιdef
  have hι : ι * ι = -1 := by
    rw [hιdef, ← mul_pow]; norm_num; linear_combination h4'
  have hι' : ι * ι = ((-1 : ℤ) : ZMod r) := by rw [hι]; push_cast; ring
  have hι'' : (-ι) * (-ι) = ((-1 : ℤ) : ZMod r) := by rw [neg_mul_neg, hι']
  set ψ₁ : GaussianInt →+* ZMod r := Zsqrtd.lift ⟨ι, hι'⟩ with hψ₁
  set ψ₂ : GaussianInt →+* ZMod r := Zsqrtd.lift ⟨-ι, hι''⟩ with hψ₂
  set y := (cyclotomic m GaussianInt).eval z with hy
  have hFz : ψ₁ ((F z m : ℤ) : GaussianInt) = 0 := by
    rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hF
  have hstar : ψ₁ (star y) = ψ₂ y := by
    simp only [hψ₁, hψ₂, Zsqrtd.lift_apply_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]
    ring
  rw [F, ← hy, Zsqrtd.norm_eq_mul_conj, map_mul, hstar] at hFz
  have hev : ∀ ψ : GaussianInt →+* ZMod r, ψ y = (cyclotomic m (ZMod r)).eval (ψ z) := by
    intro ψ; rw [← map_cyclotomic m ψ, eval_map, eval₂_hom]
  have : NeZero (m : ZMod r) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hrm⟩
  obtain ⟨γ, hγ, hγ4⟩ : ∃ γ : ZMod r, (cyclotomic m (ZMod r)).IsRoot γ ∧ γ ^ 4 = -4 := by
    rcases mul_eq_zero.mp hFz with h | h
    · refine ⟨ψ₁ z, by rw [IsRoot, ← hev]; exact h, ?_⟩
      rcases hz with rfl | rfl <;>
        simp only [hψ₁, map_neg, Zsqrtd.lift_apply_apply, β, Int.cast_one] <;>
        linear_combination (ι ^ 2 + 4 * ι + 5) * hι
    · refine ⟨ψ₂ z, by rw [IsRoot, ← hev]; exact h, ?_⟩
      rcases hz with rfl | rfl <;>
        simp only [hψ₂, map_neg, Zsqrtd.lift_apply_apply, β, Int.cast_one] <;>
        linear_combination (ι ^ 2 - 4 * ι + 5) * hι
  have hprim : IsPrimitiveRoot γ m := (isRoot_cyclotomic_iff).mp hγ
  have hprim4 : IsPrimitiveRoot (γ ^ 4) m := hprim.pow_of_coprime 4 (coprime_four hm)
  rw [hγ4] at hprim4
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  have hm1 : m ∣ r - 1 := by
    rw [hprim4.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one (hprim4.ne_zero hm0)
  have hord : orderOf ι = 2 ^ (1 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [pow_one, sq, hι]; exact ZMod.neg_one_ne_one
    · rw [show 2 ^ (1 + 1) = 4 by norm_num, show ι ^ 4 = (ι * ι) * (ι * ι) by ring, hι]; norm_num
  have hι0 : ι ≠ 0 := by
    intro h; rw [h, mul_zero] at hι; exact one_ne_zero (neg_eq_zero.mp hι.symm)
  have h41 : 4 ∣ r - 1 := by
    have := ZMod.orderOf_dvd_card_sub_one hι0
    rwa [hord] at this
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_four hm) h41 hm1

theorem padicValNat_le_of_dvd' {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans h)

theorem norm_mul_norm' {z : GaussianInt} (hz : z = β ∨ z = -β) {j : ℕ} (hj : Odd j) :
    (z ^ j - 1).norm * ((-z) ^ j - 1).norm = 4 ^ j + 1 := by
  rcases hz with rfl | rfl
  · rw [norm_neg_β_pow j hj]; exact norm_mul_norm j hj
  · rw [neg_neg, norm_neg_β_pow j hj, mul_comm]; exact norm_mul_norm j hj

/-- `(4^k + 1) · F z (r k) ∣ 4^(r k) + 1`. -/
theorem four_pow_mul_F_dvd {z : GaussianInt} (hz : z = β ∨ z = -β) {r k : ℕ}
    (hm : Odd (r * k)) (hr : 2 ≤ r) :
    (4 ^ k + 1 : ℤ) * F z (r * k) ∣ 4 ^ (r * k) + 1 := by
  have hk : Odd k := (Nat.odd_mul.mp hm).2
  have hk0 : 0 < k := hk.pos
  have h1 : (z ^ k - 1) * (cyclotomic (r * k) GaussianInt).eval z ∣ z ^ (r * k) - 1 := by
    have hmem : k ∈ (r * k).properDivisors := by
      rw [Nat.mem_properDivisors]; exact ⟨dvd_mul_left _ _, by nlinarith⟩
    simpa using Polynomial.eval_dvd (x := z)
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd GaussianInt hmem)
  have h2 : (-z) ^ k - 1 ∣ (-z) ^ (r * k) - 1 := by
    rw [mul_comm, pow_mul]; simpa using sub_dvd_pow_sub_pow ((-z) ^ k) 1 r
  have h3 := mul_dvd_mul (norm_dvd_norm h1) (norm_dvd_norm h2)
  rw [Zsqrtd.norm_mul] at h3
  rw [← norm_mul_norm' hz hk, ← norm_mul_norm' hz hm, F]
  rw [mul_right_comm]; exact h3

/-- **Old primes.** A prime `r ∣ m` divides `F (±β) m` at most once. -/
theorem old_prime {z : GaussianInt} (hz : z = β ∨ z = -β) {m r : ℕ} (hm : Odd m)
    (hr : r.Prime) (hrm : r ∣ m) : padicValNat r (F z m).natAbs ≤ 1 := by
  have := Fact.mk hr
  obtain ⟨k, rfl⟩ := hrm
  have hk : Odd k := (Nat.odd_mul.mp hm).2
  have hr1 : Odd r := (Nat.odd_mul.mp hm).1
  set a := (F z (r * k)).natAbs with ha
  have haz : (a : ℤ) = F z (r * k) := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by norm_num) _)
  have hdivN : (4 ^ k + 1) * a ∣ 4 ^ (r * k) + 1 := by
    have := four_pow_mul_F_dvd hz hm hr.two_le
    rw [← haz] at this
    exact_mod_cast this
  have hpos : 4 ^ (r * k) + 1 ≠ 0 := by positivity
  have ha0 : a ≠ 0 := by
    rintro h; rw [h, mul_zero, zero_dvd_iff] at hdivN; exact hpos hdivN
  by_cases hra : r ∣ a
  swap
  · rw [padicValNat.eq_zero_of_not_dvd hra]; exact zero_le_one
  have hr4m : r ∣ 4 ^ (r * k) + 1 := hra.trans (dvd_of_mul_left_dvd hdivN)
  have hr4k : r ∣ 4 ^ k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hr4m ⊢
    push_cast at hr4m ⊢
    rwa [mul_comm, pow_mul, ZMod.pow_card] at hr4m
  have hx : ¬ r ∣ 4 ^ k := by
    intro h
    have h2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ (2 * k) by rw [pow_mul]; simpa using h)
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
    subst this; exact (Nat.not_even_iff_odd.mpr hr1) even_two
  have hlte : padicValNat r (4 ^ (r * k) + 1) = padicValNat r (4 ^ k + 1) + 1 := by
    have := padicValNat.pow_add_pow (p := r) hr1 (x := 4 ^ k) (y := 1) (by simpa using hr4k) hx hr1
    rw [one_pow, padicValNat_self (p := r), ← pow_mul, mul_comm] at this
    exact this
  have hle := padicValNat_le_of_dvd' (p := r) hpos hdivN
  rw [padicValNat.mul (by positivity) ha0, hlte] at hle
  omega


/-- **A new prime exists.** If `m < F z m`, then `F z m` has a prime factor `r ∤ m`
(otherwise `old_prime` makes `F z m` a squarefree product of primes of `m`, so `F z m ∣ m`). -/
theorem exists_new_prime {z : GaussianInt} (hz : z = β ∨ z = -β) {m : ℕ} (hm : Odd m)
    (hlt : (m : ℤ) < F z m) : ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ (r : ℤ) ∣ F z m := by
  by_contra hcon
  push Not at hcon
  set a := (F z m).natAbs with ha
  have haz : (a : ℤ) = F z m := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by norm_num) _)
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have hlt' : (m : ℤ) < (a : ℤ) := haz ▸ hlt
  have ha0 : a ≠ 0 := by omega
  have hdvd : a ∣ m := by
    rw [← Nat.factorization_prime_le_iff_dvd ha0 hm0]
    intro p hp
    have := Fact.mk hp
    by_cases hpa : p ∣ a
    · have hpm : p ∣ m := by
        by_contra h
        exact hcon p hp h (by rw [← haz]; exact_mod_cast hpa)
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have h1 : padicValNat p a ≤ 1 := old_prime hz hm hp hpm
      have h2 : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd hm0 hpm
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Nat.zero_le _
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  omega

/-- `4^m + 1 ∣ 2^(4m) - 1`. -/
theorem four_pow_add_one_dvd (m : ℕ) : 4 ^ m + 1 ∣ 2 ^ (4 * m) - 1 := by
  have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ (4 * m) = 4 ^ m * 4 ^ m := by rw [← mul_pow, pow_mul]; norm_num
  have h3 : 1 ≤ 4 ^ m * 4 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨4 ^ m - 1, ?_⟩
  rw [h2]
  zify [h1, h3]
  ring

/-- Two distinct numbers `r < s`, both `≡ 1 (mod k)` and `r ≥ 2`, have `s > 2k`. -/
theorem two_mul_lt_of_sub_one {k r s a b : ℕ} (hr : r - 1 = k * a) (hs : s - 1 = k * b)
    (hr2 : 2 ≤ r) (hrs : r < s) : 2 * k < s := by
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at hr; omega
    · exact h
  have hab : a < b := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left k h
    omega
  have : k * 2 ≤ k * b := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A prime `t > 8m` dividing `F (±β) m` gives `P(2^(4m) - 1) > 2 · 4m`. -/
theorem two_mul_lt_of_prime_dvd_F {z : GaussianInt} (hz : z = β ∨ z = -β) {m t : ℕ}
    (hm : Odd m) (ht : t.Prime) (htF : (t : ℤ) ∣ F z m) (hlt : 2 * (4 * m) < t) :
    2 * (4 * m) < (2 ^ (4 * m) - 1).maxPrimeFac := by
  have h4 : (t : ℤ) ∣ 4 ^ m + 1 := htF.trans (F_dvd_four_pow hz hm)
  have h4' : t ∣ 4 ^ m + 1 := by exact_mod_cast h4
  have hm1 := hm.pos
  exact Erdos977.two_mul_lt_of_prime (by omega) ht (h4'.trans (four_pow_add_one_dvd m)) dvd_rfl
    hlt

/-- **Schinzel for `n = 4m` from the size bound.** For odd `m`, if `m < F β m` and
`m < F (-β) m`, then `P(2^(4m) - 1) > 2 · 4m`. -/
theorem two_mul_lt_of_lt_F {m : ℕ} (hm : Odd m) (h1 : (m : ℤ) < F β m)
    (h2 : (m : ℤ) < F (-β) m) : 2 * (4 * m) < (2 ^ (4 * m) - 1).maxPrimeFac := by
  obtain ⟨r, hr, hrm, hrF⟩ := exists_new_prime (Or.inl rfl) hm h1
  obtain ⟨s, hs, hsm, hsF⟩ := exists_new_prime (Or.inr rfl) hm h2
  obtain ⟨a, ha⟩ := new_prime (Or.inl rfl) hm hr hrm hrF
  obtain ⟨b, hb⟩ := new_prime (Or.inr rfl) hm hs hsm hsF
  have hrs : r ≠ s := by rintro rfl; exact not_dvd_both hm hr hrF hsF
  rcases lt_or_gt_of_ne hrs with h | h
  · exact two_mul_lt_of_prime_dvd_F (Or.inr rfl) hm hs hsF
      (two_mul_lt_of_sub_one ha hb hr.two_le h)
  · exact two_mul_lt_of_prime_dvd_F (Or.inl rfl) hm hr hrF
      (two_mul_lt_of_sub_one hb ha hs.two_le h)

theorem neg_β : (-β : GaussianInt) = ⟨-1, -1⟩ := rfl

/-- **FC's `erdos_977.variants.schinzel` from the size bound** (T2, `m_lt_norm_cyclotomic`, stated
here as a hypothesis with exactly its type). -/
theorem schinzel_of_size
    (hsize : ∀ m : ℕ, Odd m → 7 ≤ m →
      (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
        (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm) :
    type_of% @_root_.Erdos977.erdos_977.variants.schinzel := by
  apply Erdos977.schinzel_of_aurifeuillian
  intro n hn h8 hp _
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  have hm : Odd m := by rw [Nat.odd_iff]; omega
  have h7 : 7 ≤ m := by
    by_contra h
    have h5 : m = 5 := by rw [Nat.odd_iff] at hm; omega
    subst h5; norm_num at hp
  obtain ⟨h1, h2⟩ := hsize m hm h7
  rw [← neg_β] at h2
  exact two_mul_lt_of_lt_F hm h1 h2

end ErdosSwarm.Erdos977Aurif.Primes
