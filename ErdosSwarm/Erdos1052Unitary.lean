import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős Problem 1052: every unitary perfect number is even

A unitary divisor of `n` is a divisor `d` with `gcd(d, n / d) = 1`; `n` is unitary perfect when it
is the sum of its proper unitary divisors, i.e. `σ*(n) = 2n` for the sum `σ*` of all unitary
divisors (`usigma`).

Proof. If `p ^ k` (`k ≥ 1`) is the full power of a prime `p` in `n = p ^ k m`, the unitary
divisors of `n` are those of `m` and `p ^ k` times those of `m`, so `σ*(n) = (1 + p ^ k) σ*(m)`
(`usigma_prime_pow_mul`). Let `n` be odd and unitary perfect. Then `n ≠ 1` (the sum for `1` is
empty). Write `n = p ^ k m` with `p = minFac n`. If `m = 1`, `σ*(n) = 1 + n ≠ 2n`. Otherwise `m`
is odd and `> 1`, so `σ*(m)` is even by the same splitting, and `1 + p ^ k` is even: `4 ∣ σ*(n)`,
while `σ*(n) = 2n` with `n` odd. So `n` is even.
-/

namespace ErdosSwarm.Erdos1052

open _root_.Erdos1052

/-- The unitary divisors of `n`: divisors `d` with `d` coprime to `n / d` (including `n`). -/
def unitaryDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => d.Coprime (n / d)

/-- `σ*(n)`, the sum of the unitary divisors of `n`. -/
def usigma (n : ℕ) : ℕ := ∑ d ∈ unitaryDivisors n, d

theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

/-- `σ*(n)` is the sum of the proper unitary divisors plus `n`. -/
theorem usigma_eq_sum_add {n : ℕ} (hn : 0 < n) :
    usigma n = (∑ i ∈ properUnitaryDivisors n, i) + n := by
  have hset : unitaryDivisors n = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [mem_unitaryDivisors, Finset.mem_insert, properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hd, -, hc⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hdn⟩,
          hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨dvd_rfl, hn.ne', by simp [Nat.div_self hn]⟩
      · exact ⟨hd, hn.ne', hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  rw [usigma, hset, Finset.sum_insert hnot, add_comm]

theorem usigma_one : usigma 1 = 1 := by decide

/-- Splitting off the full power `p ^ k` (`k ≥ 1`) of a prime: `σ*(p ^ k m) = (1 + p ^ k) σ*(m)`.
The unitary divisors of `p ^ k m` are those of `m` and `p ^ k` times those of `m`. -/
theorem usigma_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hpm : ¬ p ∣ m)
    (hm : m ≠ 0) : usigma (p ^ k * m) = (1 + p ^ k) * usigma m := by
  set q := p ^ k with hqdef
  have hq0 : 0 < q := pow_pos hp.pos k
  have hpq : p ∣ q := dvd_pow_self p hk.ne'
  have hqm : q.Coprime m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hqm0 : q * m ≠ 0 := mul_ne_zero hq0.ne' hm
  have hunion : unitaryDivisors (q * m) =
      unitaryDivisors m ∪ (unitaryDivisors m).map ⟨(q * ·), mul_right_injective₀ hq0.ne'⟩ := by
    ext d
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, mem_unitaryDivisors]
    constructor
    · rintro ⟨hd, -, hc⟩
      by_cases hpd : p ∣ d
      · right
        have hr : ¬ p ∣ q * m / d := (Nat.Prime.coprime_iff_not_dvd hp).1 (hc.coprime_dvd_left hpd)
        have hqr : q.Coprime (q * m / d) :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
        have hdr : d * (q * m / d) = q * m := Nat.mul_div_cancel' hd
        have hqd : q ∣ d := hqr.dvd_of_dvd_mul_right (by rw [hdr]; exact dvd_mul_right q m)
        obtain ⟨e, rfl⟩ := hqd
        have hem : e ∣ m := Nat.dvd_of_mul_dvd_mul_left hq0 hd
        refine ⟨e, ⟨hem, hm, ?_⟩, rfl⟩
        rw [Nat.mul_div_mul_left m e hq0] at hc
        exact Nat.Coprime.coprime_mul_left hc
      · left
        have hdq : d.Coprime q :=
          Nat.Coprime.pow_right k (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))
        have hdm : d ∣ m := hdq.dvd_of_dvd_mul_left hd
        refine ⟨hdm, hm, ?_⟩
        rw [Nat.mul_div_assoc q hdm] at hc
        exact Nat.Coprime.coprime_mul_left_right hc
    · rintro (⟨hd, -, hc⟩ | ⟨e, ⟨he, -, hc⟩, rfl⟩)
      · refine ⟨dvd_mul_of_dvd_right hd q, hqm0, ?_⟩
        rw [Nat.mul_div_assoc q hd]
        exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left hd hqm.symm) hc
      · refine ⟨mul_dvd_mul_left q he, hqm0, ?_⟩
        rw [Nat.mul_div_mul_left m e hq0]
        exact Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd he) hqm) hc
  have hdisj : Disjoint (unitaryDivisors m)
      ((unitaryDivisors m).map ⟨(q * ·), mul_right_injective₀ hq0.ne'⟩) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hd'
    obtain ⟨e, -, rfl⟩ := hd'
    exact hpm ((dvd_mul_of_dvd_left hpq e).trans (mem_unitaryDivisors.1 hd).1)
  rw [usigma, hunion, Finset.sum_union hdisj, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [← Finset.mul_sum, usigma]
  ring

/-- An odd `n > 1` is `p ^ k * m` with `p` prime, `k ≥ 1`, `p ∤ m`, and `p ^ k`, `m` odd. -/
theorem exists_prime_pow_mul {n : ℕ} (hn : Odd n) (h1 : n ≠ 1) :
    ∃ p k m, p.Prime ∧ 0 < k ∧ ¬ p ∣ m ∧ p ^ k * m = n ∧ Odd (p ^ k) ∧ Odd m := by
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hn)
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  refine ⟨p, n.factorization p, n / p ^ n.factorization p, hp,
    hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n), Nat.not_dvd_ordCompl hp hn0,
    Nat.ordProj_mul_ordCompl_eq_self n p, hn.of_dvd_nat (Nat.ordProj_dvd n p),
    hn.of_dvd_nat (Nat.ordCompl_dvd n p)⟩

/-- For odd `n > 1`, `σ*(n)` is even. -/
theorem even_usigma {n : ℕ} (hn : Odd n) (h1 : n ≠ 1) : Even (usigma n) := by
  obtain ⟨p, k, m, hp, hk, hpm, rfl, hq, -⟩ := exists_prime_pow_mul hn h1
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [usigma_prime_pow_mul hp hk hpm hm]
  obtain ⟨a, ha⟩ := hq
  exact ⟨(a + 1) * usigma m, by rw [ha]; ring⟩

/-- **Erdős #1052, solved part**: every unitary perfect number is even. -/
theorem even_of_unitaryPerfect (n : ℕ) (hn : IsUnitaryPerfect n) : Even n := by
  obtain ⟨hsum, hpos⟩ := hn
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h2n : usigma n = 2 * n := by rw [usigma_eq_sum_add hpos, hsum]; ring
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [properUnitaryDivisors] at hsum
  obtain ⟨p, k, m, hp, hk, hpm, hnm, hq, hmo⟩ := exists_prime_pow_mul hodd hn1
  have hm : m ≠ 0 := by rintro rfl; simp at hmo
  rw [← hnm, usigma_prime_pow_mul hp hk hpm hm] at h2n
  obtain ⟨a, ha⟩ := hq
  by_cases hm1 : m = 1
  · subst hm1
    rw [usigma_one] at h2n
    have : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
    omega
  · obtain ⟨s, hs⟩ := even_usigma hmo hm1
    have : n = 2 * ((a + 1) * s) := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
      rw [← hnm, ← h2n, ha, hs]
      ring
    exact (Nat.not_even_iff_odd.2 hodd) ⟨(a + 1) * s, by omega⟩

/-- FC `even_of_isUnitaryPerfect`. -/
theorem even_of_isUnitaryPerfect_fc : type_of% @_root_.Erdos1052.even_of_isUnitaryPerfect :=
  even_of_unitaryPerfect

end ErdosSwarm.Erdos1052
