import FormalConjectures.ErdosProblems.«316»

/-!
# Erdős Problem 316, `variants.generalized`: unit fractions over divisors summing to `n - 1/N`

For every `n ≥ 1` there are `N > 0` and a nonempty finite set `A` of divisors of `N`, all
at least `2`, with `∑_{k ∈ A} 1/k = n - 1/N`.

Together with a pigeonhole lemma (each part's sum is a multiple of `1/N`, so a part with sum
below `1` has sum at most `1 - 1/N`), such an `A` has no partition into at most `n` parts each
of sum below `1`, as long as `n ≥ 2`. This is Sándor's argument for
`erdos_316.variants.generalized`.

Construction. Take an odd `m` with `σ(m) - 1 > n·m` (`exists_odd_abundant`: `m` is the
product of the odd numbers below `2K`, and `∑_{j<K} 1/(2j+1)` diverges). Let
`T = σ(m) - 1`, the sum of the divisors `e > 1` of `m`, and `N = 2^T·m`. Divide
`n·N - 1 = q·T + r` with `r < T`. Then `q < 2^T` (as `q·T ≤ n·N < T·2^T`) and `r < 2^T`.
Write `q` and `r` in binary: `n·N - 1 = ∑_{e ∣ m, e > 1} ∑_{i ∈ bits q} e·2^i + ∑_{i ∈ bits r} 2^i`.
The summands `e·2^i` are pairwise distinct (`e` is odd), divide `N` and are below `N`.
Their cofactors `N/(e·2^i)` form `A`.

* `odd_mul_two_pow_inj`: `e·2^i = e'·2^j` with `e, e'` odd forces `e = e'`, `i = j`.
* `exists_odd_abundant`: for each `n` an odd `m` with `n·m < ∑_{d ∣ m, d ≠ 1} d`.
* `exists_sum_divisors`: `N ≥ 2` and distinct divisors `d < N` of `N` with `∑ d + 1 = n·N`.
* `exists_divisor_set`: the set `A` above.
-/

namespace ErdosSwarm.Erdos316

open Finset

/-- An odd number times a power of two determines both factors. -/
theorem odd_mul_two_pow_inj_of_le {e e' i j : ℕ} (he : Odd e) (hij : i ≤ j)
    (h : e * 2 ^ i = e' * 2 ^ j) : e = e' ∧ i = j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h2 : e = e' * 2 ^ k := by
    have : e * 2 ^ i = (e' * 2 ^ k) * 2 ^ i := by rw [h, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  cases k with
  | zero => simpa using h2
  | succ k =>
    exfalso
    rw [h2, pow_succ] at he
    exact (Nat.not_even_iff_odd.mpr he) ⟨e' * 2 ^ k, by ring⟩

/-- An odd number times a power of two determines both factors. -/
theorem odd_mul_two_pow_inj {e e' i j : ℕ} (he : Odd e) (he' : Odd e')
    (h : e * 2 ^ i = e' * 2 ^ j) : e = e' ∧ i = j := by
  rcases le_total i j with hij | hij
  · exact odd_mul_two_pow_inj_of_le he hij h
  · obtain ⟨h1, h2⟩ := odd_mul_two_pow_inj_of_le he' hij h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- The odd harmonic sums are unbounded. -/
theorem exists_odd_harmonic_ge (C : ℚ) :
    ∃ K : ℕ, C ≤ ∑ j ∈ range K, (1 / (2 * j + 1) : ℚ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Real.exp (2 * C) ≤ K := exists_nat_ge _
  refine ⟨K, ?_⟩
  have hlog : (2 * C : ℝ) ≤ harmonic K := by
    calc (2 * C : ℝ) = Real.log (Real.exp (2 * C)) := (Real.log_exp _).symm
      _ ≤ Real.log ↑(K + 1) := by
          apply Real.log_le_log (Real.exp_pos _)
          push_cast; linarith
      _ ≤ harmonic K := log_add_one_le_harmonic K
  have hq : 2 * C ≤ harmonic K := by exact_mod_cast hlog
  have hle : harmonic K ≤ 2 * ∑ j ∈ range K, (1 / (2 * j + 1) : ℚ) := by
    rw [harmonic, mul_sum]
    apply sum_le_sum
    intro j _
    push_cast
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- For each `n` there is an odd `m` whose divisors other than `1` sum to more than `n·m`. -/
theorem exists_odd_abundant (n : ℕ) :
    ∃ m : ℕ, Odd m ∧ n * m < ∑ d ∈ m.divisors.erase 1, d := by
  obtain ⟨K, hK⟩ := exists_odd_harmonic_ge (n + 2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ∏ j ∈ range K, (2 * j + 1) := ⟨_, rfl⟩
  have hodd : Odd m := by
    rw [hm]
    exact prod_induction _ Odd (fun a b ha hb => Nat.odd_mul.2 ⟨ha, hb⟩) odd_one
      (fun j _ => odd_two_mul_add_one j)
  have hm0 : m ≠ 0 := hodd.pos.ne'
  have hsub : (range K).image (fun j : ℕ => 2 * j + 1) ⊆ m.divisors := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hd
    exact Nat.mem_divisors.2 ⟨hm ▸ dvd_prod_of_mem _ hj, hm0⟩
  have hcast : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) = ∑ d ∈ m.divisors, (m : ℚ) / d := by
    have hdiv : ∑ d ∈ m.divisors, m / d = ∑ d ∈ m.divisors, d :=
      Nat.sum_div_divisors m (fun d => d)
    rw [← hdiv]
    push_cast
    apply sum_congr rfl
    intro d hd
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)]
    exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have himg : ∑ d ∈ (range K).image (fun j : ℕ => 2 * j + 1), (m : ℚ) / (d : ℚ) =
      (∑ j ∈ range K, (1 / (2 * j + 1) : ℚ)) * m := by
    rw [sum_image (fun a _ b _ h => by simpa using h), sum_mul]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  have hσ : ((n : ℚ) + 2) * m ≤ ((∑ d ∈ m.divisors, d : ℕ) : ℚ) := by
    rw [hcast]
    calc ((n : ℚ) + 2) * m ≤ (∑ j ∈ range K, (1 / (2 * j + 1) : ℚ)) * m :=
          mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg m)
      _ = ∑ d ∈ (range K).image (fun j : ℕ => 2 * j + 1), (m : ℚ) / (d : ℚ) := himg.symm
      _ ≤ ∑ d ∈ m.divisors, (m : ℚ) / d :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hσ' : (n + 2) * m ≤ ∑ d ∈ m.divisors, d := by exact_mod_cast hσ
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.2 ⟨one_dvd _, hm0⟩
  have hsplit := add_sum_erase m.divisors (fun d => d) h1
  have hmpos : 1 ≤ m := hodd.pos
  refine ⟨m, hodd, ?_⟩
  nlinarith

/-- For `n ≥ 1` there are `N ≥ 2` and distinct divisors `d < N` of `N` summing to `n·N - 1`. -/
theorem exists_sum_divisors (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ N ∧ d < N) ∧ ∑ d ∈ D, d + 1 = n * N := by
  obtain ⟨m, hm, hT⟩ := exists_odd_abundant n
  set E := m.divisors.erase 1 with hE
  set T := ∑ d ∈ E, d with hTdef
  have hm0 : 0 < m := hm.pos
  have hT0 : 0 < T := by nlinarith
  set N := 2 ^ T * m with hN
  have hTpow : T < 2 ^ T := Nat.lt_two_pow_self
  have hN2 : 2 ≤ N := by
    have : 2 ≤ 2 ^ T := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT0
    calc 2 ≤ 2 ^ T := this
      _ ≤ 2 ^ T * m := Nat.le_mul_of_pos_right _ hm0
  have hnN : 1 ≤ n * N := by nlinarith
  set K := n * N - 1 with hK
  set q := K / T with hq
  set r := K % T with hr
  have hqr : T * q + r = K := Nat.div_add_mod K T
  have hqlt : q < 2 ^ T := by
    by_contra hcon
    have h1 : T * 2 ^ T ≤ T * q := Nat.mul_le_mul_left _ (not_lt.1 hcon)
    have h2 : n * m * 2 ^ T < T * 2 ^ T := Nat.mul_lt_mul_of_pos_right hT (by positivity)
    have h3 : n * N = n * m * 2 ^ T := by rw [hN]; ring
    omega
  have hrlt : r < 2 ^ T := lt_trans (Nat.mod_lt _ hT0) hTpow
  set Bq := q.bitIndices.toFinset
  set Br := r.bitIndices.toFinset
  have hbits : ∀ x i, x < 2 ^ T → i ∈ x.bitIndices.toFinset → i < T := by
    intro x i hx hi
    have := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt this hx)
  set P := E ×ˢ Bq ∪ ({1} : Finset ℕ) ×ˢ Br with hP
  have hdisj : Disjoint (E ×ˢ Bq) (({1} : Finset ℕ) ×ˢ Br) := by
    rw [disjoint_left]
    intro p hp hp'
    have h1 : p.1 ∈ E := (mem_product.1 hp).1
    have h2 : p.1 = 1 := mem_singleton.1 (mem_product.1 hp').1
    rw [h2, hE] at h1
    simp at h1
  have hmemP : ∀ p ∈ P, p.1 ∣ m ∧ p.2 < T := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact ⟨Nat.dvd_of_mem_divisors (mem_of_mem_erase h1), hbits q _ hqlt h2⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      rw [mem_singleton.1 h1]
      exact ⟨one_dvd _, hbits r _ hrlt h2⟩
  let f : ℕ × ℕ → ℕ := fun p => p.1 * 2 ^ p.2
  have hinj : Set.InjOn f P := by
    intro p hp p' hp' h
    have ho := hm.of_dvd_nat (hmemP p hp).1
    have ho' := hm.of_dvd_nat (hmemP p' hp').1
    obtain ⟨h1, h2⟩ := odd_mul_two_pow_inj ho ho' h
    exact Prod.ext h1 h2
  refine ⟨N, hN2, P.image f, ?_, ?_⟩
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    obtain ⟨hdvd, hlt⟩ := hmemP p hp
    have hle : p.1 ≤ m := Nat.le_of_dvd hm0 hdvd
    have hpow : 2 ^ p.2 < 2 ^ T := Nat.pow_lt_pow_right (by norm_num) hlt
    refine ⟨?_, ?_⟩
    · rw [hN, mul_comm (2 ^ T)]
      exact Nat.mul_dvd_mul hdvd (Nat.pow_dvd_pow 2 hlt.le)
    · calc p.1 * 2 ^ p.2 ≤ m * 2 ^ p.2 := Nat.mul_le_mul_right _ hle
        _ < m * 2 ^ T := Nat.mul_lt_mul_of_pos_left hpow hm0
        _ = N := by rw [hN]; ring
  · rw [sum_image hinj, hP, sum_union hdisj, sum_product, sum_product]
    have hBq : ∑ i ∈ Bq, 2 ^ i = q := by simp [Bq]
    have hBr : ∑ i ∈ Br, 2 ^ i = r := by simp [Br]
    have hA : ∑ e ∈ E, ∑ i ∈ Bq, f (e, i) = T * q := by
      simp only [f, ← mul_sum, hBq]
      rw [hTdef, sum_mul]
    have hB : ∑ e ∈ ({1} : Finset ℕ), ∑ i ∈ Br, f (e, i) = r := by
      simp [f, hBr]
    rw [hA, hB, hqr, hK]
    omega

/-- **Sándor's sets.** For `n ≥ 1` there are `N > 0` and a nonempty set `A` of divisors of `N`,
none equal to `0` or `1`, with `∑_{k ∈ A} 1/k = n - 1/N`. -/
theorem exists_divisor_set (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, 0 < N ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, a ∣ N) ∧
      ∑ k ∈ A, (1 / k : ℚ) = n - 1 / N := by
  obtain ⟨N, hN2, D, hD, hsum⟩ := exists_sum_divisors n hn
  have hN0 : 0 < N := by omega
  have hd0 : ∀ d ∈ D, 0 < d := fun d hd =>
    Nat.pos_of_ne_zero (fun h => by
      have := (hD d hd).1; rw [h, zero_dvd_iff] at this; omega)
  have hinj : Set.InjOn (fun d => N / d) D := by
    intro d hd d' hd' h
    have e1 := Nat.div_div_self (hD d hd).1 hN0.ne'
    have e2 := Nat.div_div_self (hD d' hd').1 hN0.ne'
    simp only at h
    rw [← e1, ← e2, h]
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
    nlinarith
  refine ⟨N, hN0, D.image (fun d => N / d), hDne.image _, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d, hd, h⟩ := mem_image.1 h0
    have := Nat.div_pos (hD d hd).2.le (hd0 d hd)
    omega
  · intro h1
    obtain ⟨d, hd, h⟩ := mem_image.1 h1
    have := Nat.eq_mul_of_div_eq_right (hD d hd).1 h
    have := (hD d hd).2
    omega
  · intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    exact Nat.div_dvd_of_dvd (hD d hd).1
  · rw [sum_image hinj]
    have hterm : ∀ d ∈ D, (1 / ((N / d : ℕ) : ℚ)) = (d : ℚ) / N := by
      intro d hd
      rw [Nat.cast_div (hD d hd).1 (by exact_mod_cast (hd0 d hd).ne')]
      field_simp
    rw [sum_congr rfl hterm, ← sum_div]
    have hsumq : ((∑ d ∈ D, d : ℕ) : ℚ) + 1 = n * N := by exact_mod_cast hsum
    push_cast at hsumq
    field_simp
    linarith

end ErdosSwarm.Erdos316
