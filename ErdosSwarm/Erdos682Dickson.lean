import FormalConjectures.ErdosProblems.«682»

/-!
# Erdős Problem 682: Erdős's conditional counterexample `2183 + 30030d`, `2201 + 30030d`

FC's `Erdos682.erdos_682.variants.dickson_counterexample`: if `2183 + 30030d` and
`2201 + 30030d` are both prime, they are consecutive primes `p n`, `p (n + 1)`, and every `m`
strictly between them has least prime factor `< 18 = p (n + 1) - p n`.

Proof: `30030 = 2·3·5·7·11·13`, and each of `2184, …, 2200` has a prime factor `q ≤ 13`
(e.g. `2185 = 5·19·23`, `2189 = 11·199`, `2191 = 7·313`, `2197 = 13³`). Such a `q` divides
`2183 + i + 30030d` for `1 ≤ i ≤ 17`, so this number is composite with `minFac ≤ 13`. Hence the
count of primes below `2201 + 30030d` is one more than below `2183 + 30030d`, and `Nat.nth_count`
identifies both as consecutive values of `p = Nat.nth Nat.Prime`.
-/

namespace ErdosSwarm.Erdos682

open _root_.Erdos682

/-- Each of `2184, …, 2200` has a prime factor `q ≤ 13`; any such `q` divides `30030`. -/
lemma exists_small_prime_dvd (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 17) :
    ∃ q, q.Prime ∧ q ≤ 13 ∧ q ∣ 2183 + i ∧ q ∣ 30030 := by
  interval_cases i
  all_goals first
    | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done)
    | (refine ⟨5, ?_⟩; norm_num; done) | (refine ⟨7, ?_⟩; norm_num; done)
    | (refine ⟨11, ?_⟩; norm_num; done) | (refine ⟨13, ?_⟩; norm_num)

/-- For `1 ≤ i ≤ 17`, `2183 + 30030d + i` has a prime factor `q ≤ 13`, so it is composite and
its least prime factor is at most `13`. -/
lemma minFac_le_and_not_prime (d i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 17) :
    (2183 + 30030 * d + i).minFac ≤ 13 ∧ ¬ (2183 + 30030 * d + i).Prime := by
  obtain ⟨q, hq, hq13, hqi, hq30⟩ := exists_small_prime_dvd i hi1 hi2
  have hdvd : q ∣ 2183 + 30030 * d + i := by
    have : 2183 + 30030 * d + i = (2183 + i) + 30030 * d := by ring
    rw [this]
    exact dvd_add hqi (dvd_mul_of_dvd_left hq30 d)
  refine ⟨(Nat.minFac_le_of_dvd hq.two_le hdvd).trans hq13, fun hp => ?_⟩
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  omega

/-- Only `k = 0` among `k < 18` makes `2183 + 30030d + k` prime (given that it is prime). -/
lemma filter_prime_eq (d : ℕ) (ha : (2183 + 30030 * d).Prime) :
    (Finset.range 18).filter (fun k => (2183 + 30030 * d + k).Prime) = {0} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hp⟩
    by_contra hk0
    exact (minFac_le_and_not_prime d k (by omega) (by omega)).2 hp
  · rintro rfl
    exact ⟨by norm_num, by simpa using ha⟩

/-- **Erdős's conditional counterexample**: FC's
`Erdos682.erdos_682.variants.dickson_counterexample`. -/
theorem dickson_counterexample (d : ℕ) (h₁ : (2183 + 30030 * d).Prime)
    (h₂ : (2201 + 30030 * d).Prime) : ∃ n, p n = 2183 + 30030 * d ∧
      p (n + 1) = 2201 + 30030 * d ∧
      ∀ m ∈ Set.Ioo (p n) (p (n + 1)), m.minFac < p (n + 1) - p n := by
  set a := 2183 + 30030 * d with ha
  have hb : 2201 + 30030 * d = a + 18 := by omega
  have hcount : Nat.count Nat.Prime (a + 18) = Nat.count Nat.Prime a + 1 := by
    rw [Nat.count_add, Nat.count_eq_card_filter_range (fun k => (a + k).Prime) 18]
    simp only [ha]
    rw [filter_prime_eq d h₁, Finset.card_singleton]
  have hpa : p (Nat.count Nat.Prime a) = a := Nat.nth_count h₁
  have hpb : p (Nat.count Nat.Prime a + 1) = a + 18 := by
    rw [← hcount]
    exact Nat.nth_count (hb ▸ h₂)
  refine ⟨Nat.count Nat.Prime a, hpa, hpb.trans hb.symm, ?_⟩
  rintro m ⟨hm1, hm2⟩
  rw [hpa, hpb] at *
  obtain ⟨i, rfl⟩ : ∃ i, m = a + i := ⟨m - a, by omega⟩
  have : (a + i).minFac ≤ 13 := (minFac_le_and_not_prime d i (by omega) (by omega)).1
  omega

end ErdosSwarm.Erdos682
