import Mathlib
import FormalConjectures.ErdosProblems.«888»

/-!
# Erdős #888: the primes give `|A| ≫ n / log n`

FC `Erdos888.erdos_888.variants.primes` states that the largest `A ⊆ {1, …, n}` such that
`a ≤ b ≤ c ≤ d` in `A` with `abcd` a square forces `ad = bc` has `|A| ≫ n / log n`.

**Argument.** Let `a ≤ b ≤ c ≤ d` be primes with `abcd` a square. If a prime `p` has
`p · m` a square, then `p ∣ m` (`dvd_of_isSquare_mul`). If `a < b`, then `a ∣ bcd`, so `a`
equals one of `b, c, d`, which are all larger. So `a = b`, and in the same way `c = d`
(with `d ∣ abc`). Hence `ad = bc`, and the primes in `(0, n]` satisfy the condition
(`requiredCondition_primes`). So `findGreatest (p n) n ≥ π n` (`primeCounting_le`).
Mathlib's Chebyshev bound `Chebyshev.pi_ge` gives `π n · log n ≥ n log 2 - log (n + 1)`,
which is at least `(log 2 / 2) n` for large `n`. So `n / log n ≤ (2 / log 2) · π n`
eventually (`primes`).
-/

namespace ErdosSwarm.Erdos888

open Filter Real Asymptotics _root_.Erdos888

/-- If `p` is prime and `p * m` is a square, then `p ∣ m`. -/
theorem dvd_of_isSquare_mul {p m : ℕ} (hp : p.Prime) (h : IsSquare (p * m)) : p ∣ m := by
  obtain ⟨r, hr⟩ := h
  have hpr : p ∣ r := by
    have : p ∣ r * r := hr ▸ dvd_mul_right p m
    exact (hp.dvd_mul.1 this).elim id id
  obtain ⟨s, rfl⟩ := hpr
  have hm : m = p * (s * s) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hr]
    ring
  exact ⟨s * s, hm⟩

/-- The primes in `(0, n]` satisfy the condition of Erdős #888. -/
theorem requiredCondition_primes (n : ℕ) : RequiredCondition (Nat.primesBelow (n + 1)) n := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' := Nat.mem_primesBelow.1 hx
    exact Finset.mem_Ioc.2 ⟨hx'.2.pos, Nat.lt_succ_iff.1 hx'.1⟩
  intro a ha b hb c hc d hd hab hbc hcd hsq
  have pa := (Nat.mem_primesBelow.1 ha).2
  have pb := (Nat.mem_primesBelow.1 hb).2
  have pc := (Nat.mem_primesBelow.1 hc).2
  have pd := (Nat.mem_primesBelow.1 hd).2
  have hab' : a = b := by
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    have h1 : a ∣ b * c * d := by
      apply dvd_of_isSquare_mul pa
      have : a * (b * c * d) = a * b * c * d := by ring
      rwa [this]
    rcases (Nat.Prime.dvd_mul pa).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul pa).1 h2 with h3 | h3
      · have := (Nat.prime_dvd_prime_iff_eq pa pb).1 h3
        omega
      · have := (Nat.prime_dvd_prime_iff_eq pa pc).1 h3
        omega
    · have := (Nat.prime_dvd_prime_iff_eq pa pd).1 h2
      omega
  have hcd' : c = d := by
    by_contra hne
    have hlt : c < d := lt_of_le_of_ne hcd hne
    have h1 : d ∣ a * b * c := by
      apply dvd_of_isSquare_mul pd
      have : d * (a * b * c) = a * b * c * d := by ring
      rwa [this]
    rcases (Nat.Prime.dvd_mul pd).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul pd).1 h2 with h3 | h3
      · have := (Nat.prime_dvd_prime_iff_eq pd pa).1 h3
        omega
      · have := (Nat.prime_dvd_prime_iff_eq pd pb).1 h3
        omega
    · have := (Nat.prime_dvd_prime_iff_eq pd pc).1 h2
      omega
  subst hab' hcd'
  ring

open scoped Classical in
/-- `π n` is at most the largest admissible size. -/
theorem primeCounting_le (n : ℕ) : Nat.primeCounting n ≤ Nat.findGreatest (p n) n := by
  have hcard : (Nat.primesBelow (n + 1)).card = Nat.primeCounting n := by
    rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting]
  have hcond := requiredCondition_primes n
  have hle : Nat.primeCounting n ≤ n := by
    rw [← hcard]
    calc (Nat.primesBelow (n + 1)).card ≤ (Finset.Ioc 0 n).card := Finset.card_le_card hcond.1
      _ = n := by simp
  exact Nat.le_findGreatest hle ⟨_, hcond, hcard⟩

open scoped Classical in
/-- **Erdős #888, primes** (FC `erdos_888.variants.primes`): `n / log n = O(findGreatest (p n) n)`,
with constant `2 / log 2`. -/
theorem primes : type_of% @_root_.Erdos888.erdos_888.variants.primes := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine IsBigO.of_bound (2 / log 2) ?_
  filter_upwards [hsmall.eventually_lt_const (show 0 < log 2 / 2 by positivity),
    eventually_gt_atTop (1 : ℕ)] with n hs hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hlogn : 0 < log (n : ℝ) := log_pos hn'
  have hπ := (div_le_iff₀ hlogn).mp (Chebyshev.pi_ge n)
  have hs' := (div_lt_iff₀ hnpos).mp hs
  have hF : (Nat.primeCounting n : ℝ) ≤ (Nat.findGreatest (p n) n : ℝ) := by
    exact_mod_cast primeCounting_le n
  have hkey : log 2 / 2 * n ≤ (Nat.findGreatest (p n) n : ℝ) * log n := by
    nlinarith
  rw [Real.norm_of_nonneg (div_nonneg hnpos.le hlogn.le),
    Real.norm_of_nonneg (by positivity), div_le_iff₀ hlogn]
  calc (n : ℝ) = 2 / log 2 * (log 2 / 2 * n) := by field_simp
    _ ≤ 2 / log 2 * ((Nat.findGreatest (p n) n : ℝ) * log n) := by gcongr
    _ = 2 / log 2 * (Nat.findGreatest (p n) n : ℝ) * log n := by ring

end ErdosSwarm.Erdos888
