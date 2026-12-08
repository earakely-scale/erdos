import FormalConjectures.ErdosProblems.«1063»

/-!
# Erdős #1063: an exception always exists, and the bounds of Cambie and Monier

`n k` is the least `m ≥ 2k` such that exactly one of `m - i` (`0 ≤ i < k`) fails to divide
`m.choose k`.

* `exists_exception` (Erdős–Selfridge): for `k ≥ 2` and `k ≤ n` some `n - i` with `i < k` does
  not divide `n.choose k`. Let `p` be a prime factor of `k`. By Kummer, the exponent of `p` in
  `n.choose k` is the number `t` of carries `i ∈ [1, b)` with `p ^ i ≤ k % p ^ i + (n - k) % p ^ i`.
  There is no carry at `i = 1` because `p ∣ k`. A carry at `i` gives a multiple of `p ^ i` in
  `(n - k, n]`. So that interval contains a multiple of `p ^ (t + 1)`, and that multiple `n - i`
  does not divide `n.choose k`. (For `t = 0` use a multiple of `p ≤ k`.)
* `dvd_choose_of_dvd`: if `k * i ∣ m` and every `1 ≤ j < k` divides `m`, then
  `m - i ∣ m.choose k` for `1 ≤ i < k`. Indeed `k ! * m.choose k = ∏_{j < k} (m - j)`, and after
  removing the factor `m - i`, the factor `m` absorbs `k * i` while each `m - j` absorbs `j`.
* `cambie_upper_bound`: `m = k * lcm(1, …, k - 1)` lies in the defining set (`k ≥ 3`). Every
  `m - i` with `1 ≤ i < k` divides, so the exception given by `exists_exception` is `i = 0`.
* `monier_upper_bound`: `lcm(1, …, k - 1) ≤ (k - 1)!`, so `n k ≤ k !`.
-/

namespace ErdosSwarm.Erdos1063

open _root_.Erdos1063 Finset
open scoped Nat

/-- For `k ≥ 2` and `k ≤ n`, some `n - i` with `i < k` does not divide `n.choose k`. -/
theorem exists_exception_of_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ i < k, ¬ (n - i) ∣ n.choose k := by
  set p := k.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp1 : 1 < p := hp.one_lt
  have hple : p ≤ k := Nat.minFac_le (by omega)
  set b := Nat.log p n + 1
  set T := (Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i) with hT
  have hC : (n.choose k).factorization p = #T :=
    Nat.factorization_choose hp hkn (Nat.lt_succ_self _)
  have hTsub : ∀ i ∈ T, i ∈ Ico 1 b := fun i hi => by rw [hT, mem_filter] at hi; exact hi.1
  -- a carry at `i` gives a multiple of `p ^ i` in `(n - k, n]`
  have hmult : ∀ i ∈ T, ∃ x, n - k < x ∧ x ≤ n ∧ p ^ i ∣ x := by
    intro i hi
    rw [hT, mem_filter] at hi
    have hpos : 0 < p ^ i := pow_pos (by omega) i
    have hmod := Nat.mod_lt (n - k) hpos
    have hk' : k % p ^ i ≤ k := Nat.mod_le _ _
    have hdiv := Nat.div_add_mod (n - k) (p ^ i)
    refine ⟨p ^ i * ((n - k) / p ^ i + 1), ?_, ?_, dvd_mul_right _ _⟩
    · rw [mul_add, mul_one]; omega
    · rw [mul_add, mul_one]; omega
  -- no carry at `i = 1`
  have h1 : 1 ∉ T := by
    intro h
    rw [hT, mem_filter] at h
    have h0 : k % p ^ 1 = 0 := by rw [pow_one]; exact Nat.mod_eq_zero_of_dvd hpk
    have := Nat.mod_lt (n - k) (pow_pos hp.pos 1)
    omega
  -- a multiple of `p ^ (#T + 1)` in `(n - k, n]`
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, n - k < x ∧ x ≤ n ∧ p ^ (#T + 1) ∣ x := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · refine ⟨p * (n / p), ?_, Nat.mul_div_le n p, ?_⟩
      · have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp.pos
        omega
      · rw [hTe, card_empty, zero_add, pow_one]; exact dvd_mul_right _ _
    · set t := T.max' hTne
      obtain ⟨x, hx1, hx2, hx3⟩ := hmult t (T.max'_mem hTne)
      refine ⟨x, hx1, hx2, (pow_dvd_pow p ?_).trans hx3⟩
      have hsub : T ⊆ Ico 2 (t + 1) := by
        intro i hi
        have hle := T.le_max' i hi
        have hi1 : i ∈ Ico 1 b := hTsub i hi
        have hne : i ≠ 1 := fun h => h1 (h ▸ hi)
        rw [mem_Ico] at hi1 ⊢
        omega
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      have ht2 : 2 ≤ t := by
        have hi1 : t ∈ Ico 1 b := hTsub t (T.max'_mem hTne)
        have hne : t ≠ 1 := fun h => h1 (h ▸ T.max'_mem hTne)
        rw [mem_Ico] at hi1
        omega
      omega
  refine ⟨n - x, by omega, fun hdvd => ?_⟩
  have hxn : n - (n - x) = x := by omega
  rw [hxn] at hdvd
  have hC0 : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have := (hp.pow_dvd_iff_le_factorization hC0).mp (hx3.trans hdvd)
  omega

/-- Erdős–Selfridge: for `n ≥ 2k` and `k ≥ 2`, some `n - i` (`i < k`) does not divide
`n.choose k`. -/
theorem exists_exception {n k : ℕ} (hk : 2 ≤ k) (h : 2 * k ≤ n) :
    ∃ i < k, ¬ (n - i) ∣ n.choose k :=
  exists_exception_of_le hk (by omega)

/-- If `k * i ∣ m` and every `1 ≤ j < k` divides `m`, then `m - i ∣ m.choose k`. -/
theorem dvd_choose_of_dvd {m k i : ℕ} (hi1 : 1 ≤ i) (hik : i < k)
    (hj : ∀ j, 1 ≤ j → j < k → j ∣ m) (hki : k * i ∣ m) : (m - i) ∣ m.choose k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set S := (Ico 1 (k' + 1)).erase i
  have hfact : (k' + 1)! = (k' + 1) * i * ∏ j ∈ S, j := by
    rw [Nat.factorial_succ, ← Finset.prod_Ico_id_eq_factorial, mul_assoc,
      Finset.mul_prod_erase _ (fun j => j) (by rw [mem_Ico]; omega)]
  have hprod : ∏ j ∈ range (k' + 1), (m - j) = (m - i) * (m * ∏ j ∈ S, (m - j)) := by
    rw [← Finset.mul_prod_erase _ (fun j => m - j) (mem_range.mpr hik)]
    congr 1
    have h0 : 0 ∈ (range (k' + 1)).erase i := by simp; omega
    rw [← Finset.mul_prod_erase _ (fun j => m - j) h0, Nat.sub_zero]
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j
    simp only [S, mem_erase, mem_range, mem_Ico]
    omega
  have hdvd : (k' + 1)! ∣ m * ∏ j ∈ S, (m - j) := by
    rw [hfact]
    refine mul_dvd_mul hki (Finset.prod_dvd_prod_of_dvd _ _ fun j hj' => ?_)
    simp only [S, mem_erase, mem_Ico] at hj'
    exact Nat.dvd_sub (hj j hj'.2.1 hj'.2.2) dvd_rfl
  have key : (k' + 1)! * (m - i) ∣ (k' + 1)! * m.choose (k' + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, hprod,
      mul_comm]
    exact mul_dvd_mul_left _ hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _) key

/-- `lcm(1, …, k - 1)` is positive. -/
theorem lcm_Icc_pos (k : ℕ) : 0 < (Icc 1 (k - 1)).lcm id := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  simp

/-- Cambie: `n k ≤ k * lcm(1, …, k - 1)` for `k ≥ 3`. -/
theorem cambie_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    n k ≤ k * (Icc 1 (k - 1)).lcm id := by
  set L := (Icc 1 (k - 1)).lcm id
  have hjL : ∀ j, 1 ≤ j → j < k → j ∣ L := fun j h1 h2 =>
    Finset.dvd_lcm (s := Icc 1 (k - 1)) (f := id) (by rw [mem_Icc]; omega)
  have hL2 : 2 ≤ L := Nat.le_of_dvd (lcm_Icc_pos k) (hjL 2 (by omega) (by omega))
  have hdiv : ∀ i, 1 ≤ i → i < k → (k * L - i) ∣ (k * L).choose k := fun i h1 h2 =>
    dvd_choose_of_dvd h1 h2 (fun j h1 h2 => (hjL j h1 h2).mul_left k)
      (mul_dvd_mul_left k (hjL i h1 h2))
  apply Nat.sInf_le
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨i0, hi0, hnd⟩ := exists_exception (n := k * L) (k := k) (by omega) (by nlinarith)
  have hi00 : i0 = 0 := by
    by_contra h
    exact hnd (hdiv i0 (by omega) hi0)
  refine ⟨i0, hi0, hnd, fun i hi hne => hdiv i (by omega) hi⟩

/-- Monier: `n k ≤ k !` for `k ≥ 3`. -/
theorem monier_upper_bound {k : ℕ} (hk : 3 ≤ k) : n k ≤ k ! := by
  refine (cambie_upper_bound hk).trans ?_
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.factorial_succ]
  refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) (Finset.lcm_dvd ?_))
  intro j hj
  rw [mem_Icc, Nat.add_sub_cancel] at hj
  exact Nat.dvd_factorial (n := k') (m := j) (by omega) hj.2

end ErdosSwarm.Erdos1063
