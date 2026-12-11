import Mathlib
import FormalConjectures.ErdosProblems.«368»

/-!
# Erdős #368: Pólya's theorem via Størmer's Pell lemma

`F n` is the largest prime factor of `n(n+1)`. Pólya proved `F n → ∞`
(FC `erdos_368.variants.tendsto`). We follow Størmer's route.

* `stormer`: if `a` is a positive solution of `x² − d·y² = 1` and every prime factor of
  `a.y` divides `d`, then `a` is the fundamental solution. Write `a = b^q` with `q` prime.
  Then `(b^q).y = b.y · V`, and modulo a prime `p ∣ d` we have `V ≡ q·x^(q−1)`, so `q` is
  the only prime of `V`. For `q = 3`, `V = (2x−1)(2x+1)` has two coprime factors that are
  both divisible by 3, which is impossible. For `q ≠ 3`, `V > q`, so `q² ∣ V`. Working modulo
  `q²` with `q ∣ d` and `q ∣ C(q,3)` gives `q² ∣ q`, which is impossible too.
* `exists_split`: write `4n(n+1) = D·y²` with every prime of `y` dividing `D` and `D`
  cube-free. If `F n ≤ B`, then `D ∣ sqPrimorial B` (`dvd_sqPrimorial`), and `D` is not a
  square. So `(2n+1, y)` is the fundamental solution for `D`.
* `tendsto_F`: `n` is then determined by one of finitely many `D`.
-/

namespace ErdosSwarm.Erdos368Stormer

open Pell

/-- `XV x t k = (X, V)` with `(x + y√d)^k = X + y·V·√d` whenever `t = d·y² = x² − 1`. -/
def XV {R : Type*} [CommRing R] (x t : R) : ℕ → R × R
  | 0 => (1, 0)
  | k + 1 => (x * (XV x t k).1 + t * (XV x t k).2, (XV x t k).1 + x * (XV x t k).2)

theorem XV_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x t : R) (k : ℕ) :
    (f (XV x t k).1, f (XV x t k).2) = XV (f x) (f t) k := by
  induction k with
  | zero => simp [XV]
  | succ k ih =>
    simp only [XV, map_add, map_mul]
    rw [Prod.mk.injEq] at ih
    rw [ih.1, ih.2]

/-- Second-order expansion when `t² = 0` and `x² = 1 + t`. -/
theorem XV_spec {R : Type*} [CommRing R] (x t : R) (hx : x ^ 2 = 1 + t) (ht : t ^ 2 = 0)
    (k : ℕ) :
    (XV x t k).1 = x ^ k * (1 + (k.choose 2 : R) * t) ∧
      x * (XV x t k).2 = x ^ k * (k + (k.choose 3 : R) * t) := by
  induction k with
  | zero => simp [XV]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [XV]
    have c2 : (((k + 1).choose 2 : ℕ) : R) = k.choose 2 + k := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring
    have c3 : (((k + 1).choose 3 : ℕ) : R) = k.choose 3 + k.choose 2 := by
      rw [Nat.choose_succ_succ']; push_cast; ring
    rw [c2, c3]
    push_cast
    constructor
    · linear_combination x * h1 + t * x * h2 - t * (XV x t k).2 * hx +
        ((k.choose 3 : R) * x ^ (k + 1) - (XV x t k).2) * ht
    · linear_combination x * h1 + x * h2

/-- Growth: for `x ≥ 2` and `t ≥ 0`, `V k ≥ k`, and `V k > k` once `k ≥ 2`. -/
theorem XV_bounds (x t : ℤ) (hx : 2 ≤ x) (ht : 0 ≤ t) (k : ℕ) :
    1 ≤ (XV x t k).1 ∧ (k : ℤ) ≤ (XV x t k).2 ∧ (2 ≤ k → (k : ℤ) + 1 ≤ (XV x t k).2) := by
  induction k with
  | zero => simp [XV]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [XV]
    push_cast
    have hV : 0 ≤ (XV x t k).2 := le_trans (Nat.cast_nonneg k) h2
    refine ⟨by nlinarith, by nlinarith, fun hk => ?_⟩
    have : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith

/-- Powers of a Pell solution in terms of `XV`. -/
theorem pow_eq_XV {d : ℤ} (a : Solution₁ d) (k : ℕ) :
    (a ^ k).x = (XV a.x (d * a.y ^ 2) k).1 ∧ (a ^ k).y = a.y * (XV a.x (d * a.y ^ 2) k).2 := by
  induction k with
  | zero => simp [XV]
  | succ k ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, ih.1, ih.2]
    simp only [XV]
    constructor <;> ring


/-- In a ring where `x² = 1 + t` and `t² = 0`, `x` is a unit. -/
theorem isUnit_of_sq {R : Type*} [CommRing R] {x t : R} (hx : x ^ 2 = 1 + t) (ht : t ^ 2 = 0) :
    IsUnit x :=
  IsUnit.of_mul_eq_one (x * (1 - t)) (by linear_combination (1 - t) * hx - ht)

/-- **Størmer's lemma.** A positive solution of `x² − d·y² = 1` all of whose prime factors of
`y` divide `d` is the fundamental solution. -/
theorem stormer {d : ℤ} {a₁ : Solution₁ d} (h : IsFundamental a₁) {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y)
    (hrad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a.y → (p : ℤ) ∣ d) : a = a₁ := by
  obtain ⟨n, rfl⟩ := h.eq_pow_of_nonneg hax hay.le
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp at hay
    · simp
  exfalso
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [mul_comm q m, pow_mul] at hay hrad
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set b := a₁ ^ (m' + 1) with hb
  have hbx : 0 < b.x := Solution₁.x_pow_pos h.x_pos _
  have hby : 0 < b.y := Solution₁.y_pow_succ_pos h.x_pos h.2.1 _
  have hd := h.d_pos
  set x := b.x with hxdef
  set t := d * b.y ^ 2 with htdef
  have hxt : x ^ 2 = 1 + t := b.prop_x
  have ht0 : 0 ≤ t := by positivity
  have hx2 : 2 ≤ x := by nlinarith
  obtain ⟨-, hqy⟩ := pow_eq_XV b q
  set Y := (XV x t q).2 with hY
  rw [hqy] at hrad
  -- every prime factor of `Y` is `q`
  have hP : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ Y → p = q := by
    intro p hp hpY
    have hpd : (p : ℤ) ∣ d := hrad p hp (dvd_mul_of_dvd_right hpY _)
    have := Fact.mk hp
    have hmap := XV_map (Int.castRingHom (ZMod p)) x t q
    rw [Prod.mk.injEq] at hmap
    simp only [eq_intCast] at hmap
    have htp : ((t : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_of_dvd_left hpd _
    have hxp : ((x : ℤ) : ZMod p) ^ 2 = 1 + ((t : ℤ) : ZMod p) := by exact_mod_cast congrArg (Int.cast (R := ZMod p)) hxt
    have hsp := (XV_spec _ _ hxp (by rw [htp]; ring) q).2
    rw [← hmap.2, htp] at hsp
    have hYp : ((Y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hpY
    rw [hYp, mul_zero, mul_zero, add_zero] at hsp
    have hu : IsUnit ((x : ℤ) : ZMod p) := isUnit_of_sq hxp (by rw [htp]; ring)
    have hq0 : ((q : ℕ) : ZMod p) = 0 :=
      (hu.pow q).mul_left_cancel (by rw [mul_zero]; exact hsp.symm)
    rw [ZMod.natCast_eq_zero_iff] at hq0
    exact (Nat.prime_dvd_prime_iff_eq hp hq).1 hq0
  have hYq := (XV_bounds x t hx2 ht0 q).2
  by_cases hq3 : q = 3
  · subst hq3
    have hY3 : Y = (2 * x - 1) * (2 * x + 1) := by
      rw [hY]; simp only [XV]; linear_combination (-1 : ℤ) * hxt
    have hfac : ∀ z : ℤ, 2 ≤ z → z ∣ Y → (3 : ℤ) ∣ z := by
      intro z hz hzY
      obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (show z.natAbs ≠ 1 by omega)
      have hpz' : (p : ℤ) ∣ z := Int.natCast_dvd.2 hpz
      have := hP p hp (hpz'.trans hzY)
      subst this
      exact_mod_cast hpz'
    have h1 := hfac (2 * x - 1) (by omega) (hY3 ▸ dvd_mul_right _ _)
    have h2 := hfac (2 * x + 1) (by omega) (hY3 ▸ dvd_mul_left _ _)
    omega
  · -- `q ∣ C(q,3)`
    have hqc : q ∣ q.choose 3 := by
      rcases Nat.lt_or_ge q 4 with h4 | h4
      · have := hq.two_le
        interval_cases q
        · simp
        · exact absurd rfl hq3
      · exact hq.dvd_choose_self (by norm_num) (by omega)
    -- `q² ∣ Y`
    have hYpos : 0 < Y := by have := hq.two_le; omega
    have hq2Y : ((q ^ 2 : ℕ) : ℤ) ∣ Y := by
      have hN : Y.natAbs ≠ 0 := by omega
      have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hN
        (fun {p} hp hpN => hP p hp (Int.natCast_dvd.2 hpN))
      have he : 2 ≤ Y.natAbs.primeFactorsList.length := by
        by_contra hlt
        have hle : Y.natAbs ≤ q := by
          rw [hpow]
          calc q ^ Y.natAbs.primeFactorsList.length ≤ q ^ 1 :=
                Nat.pow_le_pow_right hq.pos (by omega)
            _ = q := pow_one q
        have := (XV_bounds x t hx2 ht0 q).2.2 hq.two_le
        omega
      apply Int.natCast_dvd.2
      rw [hpow]
      exact Nat.pow_dvd_pow q he
    have hqY : (q : ℤ) ∣ Y := (Int.natCast_dvd_natCast.2 (dvd_pow_self q two_ne_zero)).trans
      (by exact_mod_cast hq2Y)
    have hqd : (q : ℤ) ∣ d := hrad q hq (dvd_mul_of_dvd_right hqY _)
    obtain ⟨d₀, hd₀⟩ := hqd
    obtain ⟨c₀, hc₀⟩ := hqc
    -- work modulo `q²`
    have hq2 : ((q : ℕ) : ZMod (q ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hmap := XV_map (Int.castRingHom (ZMod (q ^ 2))) x t q
    rw [Prod.mk.injEq] at hmap
    simp only [eq_intCast] at hmap
    have ht' : t = q * (d₀ * b.y ^ 2) := by rw [htdef]; linear_combination b.y ^ 2 * hd₀
    have htq : ((t : ℤ) : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) * ((d₀ * b.y ^ 2 : ℤ) : ZMod (q ^ 2)) := by
      rw [ht']; push_cast; ring
    have ht2 : ((t : ℤ) : ZMod (q ^ 2)) ^ 2 = 0 := by
      rw [htq]; linear_combination (((d₀ * b.y ^ 2 : ℤ) : ZMod (q ^ 2))) ^ 2 * hq2
    have hxq : ((x : ℤ) : ZMod (q ^ 2)) ^ 2 = 1 + ((t : ℤ) : ZMod (q ^ 2)) := by
      exact_mod_cast congrArg (Int.cast (R := ZMod (q ^ 2))) hxt
    have hsq := (XV_spec _ _ hxq ht2 q).2
    rw [← hmap.2] at hsq
    have hYq2 : ((Y : ℤ) : ZMod (q ^ 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq2Y
    have hct : ((q.choose 3 : ℕ) : ZMod (q ^ 2)) * ((t : ℤ) : ZMod (q ^ 2)) = 0 := by
      rw [htq, hc₀, Nat.cast_mul]; linear_combination (c₀ : ZMod (q ^ 2)) * ((d₀ * b.y ^ 2 : ℤ) : ZMod (q ^ 2)) * hq2
    rw [hYq2, mul_zero, hct, add_zero] at hsq
    have hu : IsUnit ((x : ℤ) : ZMod (q ^ 2)) := isUnit_of_sq hxq ht2
    have hq0 : ((q : ℕ) : ZMod (q ^ 2)) = 0 :=
      (hu.pow q).mul_left_cancel (by rw [mul_zero]; exact hsq.symm)
    rw [ZMod.natCast_eq_zero_iff] at hq0
    have := Nat.le_of_dvd hq.pos hq0
    have := hq.two_le
    nlinarith

/-- Peel squares off `m`: `m = D·y²`, every prime of `y` divides `D`, and no prime cube
divides `D`. -/
theorem exists_split (m : ℕ) (hm : m ≠ 0) :
    ∃ D y : ℕ, m = D * y ^ 2 ∧ (∀ p : ℕ, p.Prime → p ∣ y → p ∣ D) ∧
      ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ D := by
  suffices h : ∀ D y : ℕ, m = D * y ^ 2 → (∀ p : ℕ, p.Prime → p ∣ y → p ∣ D) →
      ∃ D' y' : ℕ, m = D' * y' ^ 2 ∧ (∀ p : ℕ, p.Prime → p ∣ y' → p ∣ D') ∧
        ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ D' from
    h m 1 (by ring) fun _ hp h1 => absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro y hDy hy
    by_cases hc : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ D
    · obtain ⟨p, hp, k, hk⟩ := hc
      have hD0 : D ≠ 0 := by rintro rfl; rw [zero_mul] at hDy; exact hm hDy
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hD0 hk
      have hp2 := hp.two_le
      have hlt : p * k < D := by
        rw [hk]
        have : p < p ^ 3 := by nlinarith [pow_succ p 2, sq p]
        exact Nat.mul_lt_mul_of_pos_right this (Nat.pos_of_ne_zero hk0)
      refine ih (p * k) hlt (y * p) ?_ ?_
      · rw [hDy, hk]; ring
      · intro q hq hqy
        rcases (Nat.Prime.dvd_mul hq).1 hqy with h | h
        · have hqD := hy q hq h
          rw [hk] at hqD
          rcases (Nat.Prime.dvd_mul hq).1 hqD with h' | h'
          · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h')
            subst this; exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right h' _
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
          subst this; exact dvd_mul_right _ _
    · simp only [not_exists, not_and] at hc
      exact ⟨D, y, hDy, hy, hc⟩

/-- The product of `p²` over the primes `p ≤ B`. -/
def sqPrimorial (B : ℕ) : ℕ := ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ^ 2

theorem sqPrimorial_ne_zero (B : ℕ) : sqPrimorial B ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero

/-- A cube-free number whose primes are at most `B` divides `sqPrimorial B`. -/
theorem dvd_sqPrimorial {B D : ℕ} (hD : D ≠ 0) (hB : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ B)
    (hc : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ D) : D ∣ sqPrimorial B := by
  rw [← Nat.factorization_le_iff_dvd hD (sqPrimorial_ne_zero B), sqPrimorial,
    Nat.factorization_prod fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero,
    Finsupp.le_def]
  intro p
  rw [Finset.sum_apply']
  by_cases hp : p.Prime
  · by_cases hpD : p ∣ D
    · have hpS : p ∈ (Finset.range (B + 1)).filter Nat.Prime :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hB p hp hpD)), hp⟩
      rw [Finset.sum_eq_single p (fun q hq hqp => by
          rw [Nat.factorization_pow, (Finset.mem_filter.1 hq).2.factorization]
          simp [hqp]) (fun h => absurd hpS h),
        Nat.factorization_pow, hp.factorization]
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      by_contra h3
      exact hc p hp ((hp.pow_dvd_iff_le_factorization hD).2 (by omega))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpD]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime D hp]; exact Nat.zero_le _

/-- A fixed fundamental solution for each nonsquare `d > 0` (and `1` otherwise). -/
noncomputable def fund (d : ℤ) : Solution₁ d :=
  if h : 0 < d ∧ ¬ IsSquare d then
    Classical.choose (IsFundamental.exists_of_not_isSquare h.1 h.2)
  else 1

theorem fund_spec {d : ℤ} (h0 : 0 < d) (hd : ¬ IsSquare d) : IsFundamental (fund d) := by
  rw [fund, dif_pos ⟨h0, hd⟩]; exact Classical.choose_spec _

/-- If `F n ≤ B` with `n ≥ 1` and `B ≥ 2`, then `2n + 1` is the `x` of the fundamental solution
for some divisor `D` of `sqPrimorial B`. -/
theorem exists_fund {B n : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) (hF : Erdos368.F n ≤ B) :
    ∃ D ∈ (sqPrimorial B).divisors, ((2 * n + 1 : ℕ) : ℤ) = (fund (D : ℤ)).x := by
  have hm0 : 4 * (n * (n + 1)) ≠ 0 := by positivity
  obtain ⟨D, y, hDy, hy, hc⟩ := exists_split _ hm0
  have hD0 : D ≠ 0 := by rintro rfl; rw [zero_mul] at hDy; exact hm0 hDy
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at hDy; exact hm0 hDy
  have hBD : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ B := by
    intro p hp hpD
    have hpm : p ∣ 4 * (n * (n + 1)) := hDy ▸ dvd_mul_of_dvd_left hpD _
    rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
    · have h4 : p ∣ 2 ^ 2 := by norm_num; exact h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4)
      omega
    · exact (Nat.le_maxPrimeFac (by positivity) hp h).trans hF
  refine ⟨D, Nat.mem_divisors.2 ⟨dvd_sqPrimorial hD0 hBD hc, sqPrimorial_ne_zero B⟩, ?_⟩
  have hpell : ((2 * n + 1 : ℕ) : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have h := congrArg (fun k : ℕ => (k : ℤ)) hDy
    push_cast at h ⊢
    linear_combination h
  have hDpos : (0 : ℤ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy0
  have hsq : ¬ IsSquare (D : ℤ) := by
    rintro ⟨e, he⟩
    have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; omega
    set w := |e * (y : ℤ)| with hw
    have hw2 : w ^ 2 = e ^ 2 * (y : ℤ) ^ 2 := by rw [hw, sq_abs]; ring
    have hw1 : 1 ≤ w := Int.one_le_abs (mul_ne_zero he0 (by omega))
    set x : ℤ := ((2 * n + 1 : ℕ) : ℤ) with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : x ^ 2 = 1 + w ^ 2 := by rw [hw2, ← hpell, he]; ring
    have hwx : w < x := by nlinarith
    nlinarith
  set a : Solution₁ (D : ℤ) := Solution₁.mk _ _ hpell
  have ha := stormer (fund_spec hDpos hsq) (a := a)
    (by simp only [a, Solution₁.x_mk]; positivity) (by simp only [a, Solution₁.y_mk]; omega)
    (fun p hp hpy => by
      simp only [a, Solution₁.y_mk] at hpy
      exact Int.natCast_dvd_natCast.2 (hy p hp (Int.natCast_dvd_natCast.1 hpy)))
  have := congrArg Solution₁.x ha
  simpa only [a, Solution₁.x_mk] using this

/-- **Pólya (1918).** The largest prime factor of `n(n+1)` tends to infinity. -/
theorem tendsto_F : Filter.Tendsto Erdos368.F Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine (((sqPrimorial (max B 2)).divisors.image
    fun D : ℕ => ((fund (D : ℤ)).x.toNat - 1) / 2) ∪ {0} : Finset ℕ).finite_toSet.subset ?_
  intro n hn
  have hn' : Erdos368.F n < B := not_le.1 hn
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  obtain ⟨D, hD, hx⟩ := exists_fund (le_max_right B 2) hn1 (hn'.le.trans (le_max_left _ _))
  rw [Finset.coe_union, Finset.coe_image]
  refine Or.inl ⟨D, hD, ?_⟩
  show ((fund (D : ℤ)).x.toNat - 1) / 2 = n
  rw [← hx, Int.toNat_natCast]
  omega

end ErdosSwarm.Erdos368Stormer
