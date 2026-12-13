import FormalConjectures.ErdosProblems.«408»

/-!
# Erdős Problem 408: Pillai's bounds for the iterated totient

Formal Conjectures states `erdos_408.variants.pillai`: for `n ≥ 2`,
`⌊(log n - log 2) / log 3⌋₊ + 1 ≤ f n ≤ ⌊log n / log 2⌋₊ + 1`, where `f n` is the least `k ≥ 1`
with `φ^[k] n = 1`.

* For `n ≥ 3`, `φ n ≥ 2`, so `f n = f (φ n) + 1` (`f_eq_succ`).
* **Upper bound.** `φ n` is even for `n ≥ 3`, and `2 φ m ≤ m` for even `m`
  (`two_mul_totient_le`). By induction `2 ^ f m ≤ m` for even `m ≥ 2`, so `2 ^ f n ≤ 2 n` for
  all `n ≥ 1`, and `f n ≤ Nat.log 2 n + 1`.
* **Lower bound.** Put `P n = 3 ^ v * o` for `n = 2 ^ v * o` with `o` odd (`potential`). Then `P` is
  completely multiplicative and `n ≤ P n`, with `n + 1 ≤ P n` for even `n ≠ 0`. For odd `m`,
  `m ≤ P (φ m)` (`le_potential_totient_of_odd`): at an odd prime power,
  `P (φ (p ^ (j + 1))) = p ^ j * P (p - 1) ≥ p ^ (j + 1)`, and coprime factors multiply. Hence
  `P n ≤ 3 * P (φ n)`, and by induction `n ≤ P n ≤ 3 ^ f n`, which gives `log₃ (n / 2) < f n`.
-/

namespace ErdosSwarm.Erdos408

open _root_.Erdos408

-- The recursion for `f`

lemma exists_iterate_eq_one : ∀ n : ℕ, 1 ≤ n → ∃ k, 1 ≤ k ∧ Nat.totient^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h2 : n ≤ 2
    · refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      exact Nat.totient_eq_one_iff.2 (by omega)
    · have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
      have hpos : 1 ≤ Nat.totient n := Nat.totient_pos.2 (by omega)
      obtain ⟨k, hk, hk1⟩ := ih _ hlt hpos
      exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hk1⟩

lemma f_mem {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n ∧ Nat.totient^[f n] n = 1 :=
  Nat.sInf_mem (exists_iterate_eq_one n hn)

lemma one_le_f {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := (f_mem hn).1

lemma f_eq_succ {n : ℕ} (hn : 3 ≤ n) : f n = f (Nat.totient n) + 1 := by
  have hm1 : Nat.totient n ≠ 1 := fun h => by
    rcases Nat.totient_eq_one_iff.1 h with h | h <;> omega
  have hm : 1 ≤ Nat.totient n := Nat.totient_pos.2 (by omega)
  apply le_antisymm
  · refine Nat.sInf_le ⟨by omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact (f_mem hm).2
  · obtain ⟨h1, h2⟩ := f_mem (show 1 ≤ n by omega)
    obtain ⟨j, hj⟩ : ∃ j, f n = j + 1 := ⟨f n - 1, by omega⟩
    rw [hj, Function.iterate_succ_apply] at h2
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        exact absurd h2 hm1
      · exact h0
    have : f (Nat.totient n) ≤ j := Nat.sInf_le ⟨hj1, h2⟩
    omega

-- Upper bound

lemma two_mul_totient_le : ∀ n : ℕ, Even n → 2 * Nat.totient n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, rfl⟩ := hn
    rw [← two_mul]
    rcases Nat.even_or_odd k with hk | hk
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · rw [Nat.totient_two_mul_of_even hk]
        have := ih k (by omega) hk
        omega
    · rw [Nat.totient_mul (Nat.coprime_two_left.2 hk), Nat.totient_two, one_mul]
      have := Nat.totient_le k
      omega

lemma two_le_totient {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.totient n ∧ Even (Nat.totient n) := by
  have he := Nat.totient_even (show 2 < n by omega)
  have hpos : 0 < Nat.totient n := Nat.totient_pos.2 (by omega)
  have hm1 : Nat.totient n ≠ 1 := fun h => by
    rcases Nat.totient_eq_one_iff.1 h with h | h <;> omega
  refine ⟨?_, he⟩
  obtain ⟨r, hr⟩ := he
  omega

lemma two_pow_f_le_of_even : ∀ n : ℕ, 2 ≤ n → Even n → 2 ^ f n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn he
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 2 := by omega
      rw [f_two]; norm_num
    · obtain ⟨h2, hev⟩ := two_le_totient h3
      have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
      have := ih _ hlt h2 hev
      have h2m := two_mul_totient_le n he
      rw [f_eq_succ h3, pow_succ]
      omega

lemma two_pow_f_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ f n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · rw [f_one]; norm_num
    · rw [f_two]; norm_num
  · obtain ⟨h2, hev⟩ := two_le_totient h3
    have := two_pow_f_le_of_even _ h2 hev
    have := Nat.totient_le n
    rw [f_eq_succ h3, pow_succ]
    omega

lemma f_le_log (n : ℕ) (hn : 1 ≤ n) : f n ≤ Nat.log 2 n + 1 := by
  have h1 := two_pow_f_le n hn
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  by_contra h
  have h3 : 2 ^ (Nat.log 2 n + 2) ≤ 2 ^ f n := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h3
  omega

-- Lower bound

/-- `potential n = 3 ^ v * o` for `n = 2 ^ v * o` with `o` odd. -/
def potential (n : ℕ) : ℕ := 3 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)

lemma potential_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    potential (a * b) = potential a * potential b := by
  unfold potential
  rw [Nat.ordCompl_mul, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  ring

lemma potential_one : potential 1 = 1 := by simp [potential]

lemma potential_two_pow (k : ℕ) : potential (2 ^ k) = 3 ^ k := by
  unfold potential
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.div_self (by positivity),
    mul_one]

lemma potential_prime_pow {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    potential (p ^ k) = p ^ k := by
  unfold potential
  rw [hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm h2)]
  simp

lemma le_potential (n : ℕ) : n ≤ potential n := by
  unfold potential
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)

lemma succ_le_potential {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n) : n + 1 ≤ potential n := by
  unfold potential
  have hv : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn he
  have ho : 0 < n / 2 ^ n.factorization 2 := Nat.ordCompl_pos 2 hn
  have hlt : 2 ^ n.factorization 2 < 3 ^ n.factorization 2 :=
    Nat.pow_lt_pow_left (by norm_num) hv.ne'
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
  nlinarith

lemma le_potential_totient_of_odd : ∀ m : ℕ, Odd m → m ≤ potential (Nat.totient m) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow' hk.ne').2 even_two)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hpe : 2 ∣ p - 1 := by
      have := (hp.eq_two_or_odd').resolve_left hp2
      obtain ⟨r, hr⟩ := this
      exact ⟨r, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, potential_mul (pow_ne_zero _ hp.ne_zero) hp1,
      potential_prime_pow hp hp2, pow_succ]
    have := succ_le_potential hp1 hpe
    have : p ≤ potential (p - 1) := by omega
    exact Nat.mul_le_mul_left _ this
  | zero => intro h; exact absurd h (by decide)
  | one => intro _; simp [potential_one]
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.1 hodd
    rw [Nat.totient_mul hab,
      potential_mul (Nat.totient_pos.2 (by omega)).ne' (Nat.totient_pos.2 (by omega)).ne']
    exact Nat.mul_le_mul (iha hao) (ihb hbo)

lemma potential_le_three_mul {n : ℕ} (hn : n ≠ 0) :
    potential n ≤ 3 * potential (Nat.totient n) := by
  have hcop : Nat.Coprime (2 ^ n.factorization 2) (n / 2 ^ n.factorization 2) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hn)
  have hodd : Odd (n / 2 ^ n.factorization 2) :=
    Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two hn))
  have ho : 0 < n / 2 ^ n.factorization 2 := Nat.ordCompl_pos 2 hn
  have htot : Nat.totient n =
      Nat.totient (2 ^ n.factorization 2) * Nat.totient (n / 2 ^ n.factorization 2) := by
    rw [← Nat.totient_mul hcop, Nat.ordProj_mul_ordCompl_eq_self]
  have h2 : 3 ^ n.factorization 2 ≤ 3 * potential (Nat.totient (2 ^ n.factorization 2)) := by
    rcases Nat.eq_zero_or_pos (n.factorization 2) with h0 | h0
    · rw [h0]; simp [potential_one]
    · obtain ⟨j, hj⟩ : ∃ j, n.factorization 2 = j + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hj, Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl, mul_one,
        potential_two_pow, pow_succ, mul_comm]
  rw [htot, potential_mul (Nat.totient_pos.2 (by positivity)).ne'
    (Nat.totient_pos.2 ho).ne', ← mul_assoc]
  exact Nat.mul_le_mul h2 (le_potential_totient_of_odd _ hodd)

lemma potential_le_three_pow_f : ∀ n : ℕ, 1 ≤ n → potential n ≤ 3 ^ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
      · rw [f_one, potential_one]; norm_num
      · rw [f_two, show (2 : ℕ) = 2 ^ 1 from rfl, potential_two_pow]
    · have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
      have hpos : 1 ≤ Nat.totient n := Nat.totient_pos.2 (by omega)
      have := ih _ hlt hpos
      have h3' := potential_le_three_mul (show n ≠ 0 by omega)
      rw [f_eq_succ h3, pow_succ]
      omega

lemma le_three_pow_f (n : ℕ) (hn : 1 ≤ n) : n ≤ 3 ^ f n :=
  (le_potential n).trans (potential_le_three_pow_f n hn)

-- Pillai's bounds

/-- Pillai's bounds: `⌊(log n - log 2) / log 3⌋₊ + 1 ≤ f n ≤ ⌊log n / log 2⌋₊ + 1` for `n ≥ 2`. -/
theorem pillai (n : ℕ) (hn : 2 ≤ n) :
    ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ + 1 ≤ f n ∧
      f n ≤ ⌊Real.log n / Real.log 2⌋₊ + 1 := by
  constructor
  · have hf := one_le_f (show 1 ≤ n by omega)
    have h3 := le_three_pow_f n (by omega)
    have hlt : ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ < f n := by
      rw [Nat.floor_lt' (by omega)]
      have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_lt_iff₀ hl3]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : Real.log n ≤ Real.log ((3 : ℝ) ^ f n) :=
        Real.log_le_log hn0 (by exact_mod_cast h3)
      rw [Real.log_pow] at this
      linarith
    omega
  · rw [Real.log_div_log]
    have := Real.natFloor_logb_natCast 2 n
    push_cast at this
    rw [this]
    exact f_le_log n (by omega)

end ErdosSwarm.Erdos408
