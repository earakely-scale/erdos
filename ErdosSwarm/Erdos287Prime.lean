import ErdosSwarm.Erdos287

/-!
# Erdős Problem 287: the prime conjecture implies gap `≥ 3` for long sequences

Formal Conjectures states `erdos_287.variants.prime_conjecture_implies`: if for every large `N`
there is a prime `p ∈ [N, 2N]` with `(p + 1) / 2` prime, then there is `k₀` such that for
`k ≥ k₀` every `1 < n₁ < ⋯ < n_k` with `∑ 1/nᵢ = 1` has a gap `n_{i+1} - nᵢ ≥ 3`.

Proof. Suppose every gap is `≤ 2`, let `S = {n₁, …, n_k}`, `M = n_k ≥ k + 1` and
`N = ⌊(M - 1)/2⌋`, and take the prime `p ∈ [N, 2N]` (so `p ≤ M - 1`) with `q = (p + 1)/2` prime.
* `sum_inv_ne_one_of_prime`: if `r > 48` is prime, some element of `S` is a multiple of `r`,
  and every multiple of `r` in `S` is at most `4r`, then `∑_{n ∈ S} 1/n ≠ 1`. Multiply by
  `K = 12 r D`, where `D` is the product of the elements of `S` not divisible by `r`. The
  non-multiples contribute multiples of `r`; the multiples `n = r j` (`1 ≤ j ≤ 4`) contribute
  `D · (12 r / n)`. So `r ∣ D c` with `1 ≤ c ≤ 48 < r`, while `r ∤ D`.
* `p ∈ S` is impossible by the lemma with `r = p`, since every element is `≤ M ≤ 2p + 2`.
* `n₁ > p` is impossible: then `S ⊆ [a, 2a]` with `a = n₁`, and `sum_inv_lt_one_of_subset`
  gives `∑ 1/n ≤ 3(a + 1)/(4a) < 1` (pair `n` with `3a - n`).
* So `n₁ < p < M` and `p ∉ S`; since the gaps are `≤ 2`, `p + 1 = 2q ∈ S`
  (`succ_mem_of_max_gap_le_two`). Every element is `≤ M ≤ 4q`, and the lemma with `r = q`
  gives the contradiction.
-/

namespace ErdosSwarm.Erdos287

open Finset

/-- If a prime `r > 48` divides some element of `S` and every multiple of `r` in `S` is at most
`4 r`, then the reciprocals of the elements of `S` do not sum to `1`. -/
theorem sum_inv_ne_one_of_prime {S : Finset ℕ} (h0 : ∀ n ∈ S, 0 < n) {r : ℕ} (hr : r.Prime)
    (hr48 : 48 < r) (hex : ∃ n ∈ S, r ∣ n) (hle : ∀ n ∈ S, r ∣ n → n ≤ 4 * r) :
    ∑ n ∈ S, (1 : ℚ) / n ≠ 1 := by
  intro hsum
  classical
  set D := ∏ n ∈ S.filter (fun n => ¬ r ∣ n), n with hD
  have hcop : Nat.Coprime r D := by
    apply Nat.Coprime.prod_right
    intro n hn
    rw [mem_filter] at hn
    exact (Nat.Prime.coprime_iff_not_dvd hr).2 hn.2
  have hT : ∀ n ∈ S.filter (fun n => r ∣ n), ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ n = r * j := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨j, hj⟩ := hn.2
    have hpos := h0 n hn.1
    have hle4 := hle n hn.1 hn.2
    refine ⟨j, ?_, ?_, hj⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hj; omega
      · exact h
    · by_contra hc
      push Not at hc
      have : r * 5 ≤ r * j := Nat.mul_le_mul_left r hc
      omega
  have hT12 : ∀ n ∈ S.filter (fun n => r ∣ n), n ∣ 12 * r := by
    intro n hn
    obtain ⟨j, hj1, hj4, rfl⟩ := hT n hn
    have : j ∣ 12 := by interval_cases j <;> norm_num
    rw [mul_comm 12 r]
    exact Nat.mul_dvd_mul_left r this
  set K := 12 * r * D with hK
  have hdvd : ∀ n ∈ S, n ∣ K := by
    intro n hn
    by_cases h : r ∣ n
    · exact Dvd.dvd.mul_right (hT12 n (mem_filter.2 ⟨hn, h⟩)) D
    · exact Dvd.dvd.mul_left (dvd_prod_of_mem _ (mem_filter.2 ⟨hn, h⟩)) _
  have hKsum : K = ∑ n ∈ S, K / n := by
    have : (K : ℚ) = ∑ n ∈ S, ((K / n : ℕ) : ℚ) := by
      rw [← mul_one (K : ℚ), ← hsum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_div (hdvd n hn) (by exact_mod_cast (h0 n hn).ne')]
      ring
    exact_mod_cast this
  rw [← sum_filter_add_sum_filter_not S (fun n => r ∣ n)] at hKsum
  set c := ∑ n ∈ S.filter (fun n => r ∣ n), 12 * r / n with hc
  have hTpart : ∑ n ∈ S.filter (fun n => r ∣ n), K / n = D * c := by
    rw [hc, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hK, mul_comm (12 * r) D, Nat.mul_div_assoc D (hT12 n hn)]
  have hUpart : r ∣ ∑ n ∈ S.filter (fun n => ¬ r ∣ n), K / n := by
    apply dvd_sum
    intro n hn
    have hnD : n ∣ D := dvd_prod_of_mem _ hn
    rw [hK, Nat.mul_div_assoc _ hnD]
    exact Dvd.dvd.mul_right (dvd_mul_left r 12) _
  have hrK : r ∣ K := Dvd.dvd.mul_right (dvd_mul_left r 12) D
  have hrDc : r ∣ D * c := by
    rw [hKsum, hTpart] at hrK
    exact (Nat.dvd_add_left hUpart).mp hrK
  have hc0 : 0 < c := by
    obtain ⟨n, hnS, hrn⟩ := hex
    apply Finset.sum_pos
    · intro m hm
      obtain ⟨j, hj1, hj4, rfl⟩ := hT m hm
      apply Nat.div_pos _ (Nat.mul_pos hr.pos hj1)
      have : r * j ≤ r * 12 := Nat.mul_le_mul_left r (by omega)
      linarith
    · exact ⟨n, mem_filter.2 ⟨hnS, hrn⟩⟩
  have hc48 : c ≤ 48 := by
    have hsub : S.filter (fun n => r ∣ n) ⊆ (Icc 1 4).image (r * ·) := by
      intro n hn
      obtain ⟨j, hj1, hj4, rfl⟩ := hT n hn
      exact mem_image.2 ⟨j, mem_Icc.2 ⟨hj1, hj4⟩, rfl⟩
    have hcard : (S.filter (fun n => r ∣ n)).card ≤ 4 :=
      (card_le_card hsub).trans (card_image_le.trans (by simp))
    calc c ≤ ∑ n ∈ S.filter (fun n => r ∣ n), 12 := by
          apply sum_le_sum
          intro n hn
          obtain ⟨j, hj1, hj4, rfl⟩ := hT n hn
          rw [mul_comm 12 r, Nat.mul_div_mul_left _ _ hr.pos]
          exact Nat.div_le_self 12 j
      _ = (S.filter (fun n => r ∣ n)).card * 12 := by rw [sum_const, smul_eq_mul]
      _ ≤ 48 := by omega
  rcases (Nat.Prime.dvd_mul hr).1 hrDc with h | h
  · exact hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop h)
  · have := Nat.le_of_dvd hc0 h
    omega

/-- A set of integers in `[a, 2a]` with `a ≥ 4` has reciprocal sum `< 1`: pairing `n` with
`3a - n` gives `∑_{n=a}^{2a} 1/n ≤ 3(a + 1)/(4a)`. -/
theorem sum_inv_lt_one_of_subset {S : Finset ℕ} {a : ℕ} (ha : 4 ≤ a)
    (hS : ∀ n ∈ S, a ≤ n ∧ n ≤ 2 * a) : ∑ n ∈ S, (1 : ℚ) / n < 1 := by
  have hsub : S ⊆ Icc a (2 * a) := fun n hn => mem_Icc.2 (hS n hn)
  have h1 : ∑ n ∈ S, (1 : ℚ) / n ≤ ∑ n ∈ Icc a (2 * a), (1 : ℚ) / n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hrefl : ∑ n ∈ Icc a (2 * a), (1 : ℚ) / n =
      ∑ n ∈ Icc a (2 * a), (1 : ℚ) / ((3 * a - n : ℕ) : ℚ) := by
    refine sum_nbij' (fun n => 3 * a - n) (fun n => 3 * a - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n hn
      simp only [mem_Icc] at hn
      rw [show 3 * a - (3 * a - n) = n by omega]
  have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
  have hpt : ∀ n ∈ Icc a (2 * a),
      (1 : ℚ) / n + 1 / ((3 * a - n : ℕ) : ℚ) ≤ 3 / (2 * a) := by
    intro n hn
    rw [mem_Icc] at hn
    have hn1 : (a : ℚ) ≤ n := by exact_mod_cast hn.1
    have hn2 : (n : ℚ) ≤ 2 * a := by exact_mod_cast hn.2
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [div_add_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith)),
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 hn2)]
  have h2F : 2 * ∑ n ∈ Icc a (2 * a), (1 : ℚ) / n ≤ (a + 1) * (3 / (2 * a)) := by
    calc 2 * ∑ n ∈ Icc a (2 * a), (1 : ℚ) / n
        = ∑ n ∈ Icc a (2 * a), ((1 : ℚ) / n + 1 / ((3 * a - n : ℕ) : ℚ)) := by
          rw [sum_add_distrib, ← hrefl]; ring
      _ ≤ ∑ n ∈ Icc a (2 * a), (3 : ℚ) / (2 * a) := sum_le_sum hpt
      _ = (a + 1) * (3 / (2 * a)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * a + 1 - a = a + 1 by omega]
          push_cast; ring
  have h3 : (a + 1 : ℚ) * (3 / (2 * a)) < 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- If all gaps of a strictly monotone `s` are `≤ 2` and `x` lies strictly between `s 0` and the
last term but is not a term, then `x + 1` is a term. -/
theorem succ_mem_of_max_gap_le_two {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ)
    (hg : Erdos287.max_gap k s ≤ 2) {x : ℕ} (h0 : s ⟨0, by omega⟩ < x)
    (hM : x ≤ s ⟨k - 1, by omega⟩) (hx : ∀ i, s i ≠ x) : ∃ i, s i = x + 1 := by
  classical
  have hex : ∃ j, ∃ h : j < k, x ≤ s ⟨j, h⟩ := ⟨k - 1, by omega, hM⟩
  obtain ⟨j, ⟨hj, hjx⟩, hmin⟩ : ∃ j, (∃ h : j < k, x ≤ s ⟨j, h⟩) ∧
      ∀ m < j, ¬ ∃ h : m < k, x ≤ s ⟨m, h⟩ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    have : s ⟨0, hj⟩ = s ⟨0, by omega⟩ := rfl
    omega
  have hprev : s ⟨j - 1, by omega⟩ < x := by
    by_contra hc
    push Not at hc
    exact hmin (j - 1) (by omega) ⟨by omega, hc⟩
  have hgap : s ⟨(j - 1) + 1, by omega⟩ - s ⟨j - 1, by omega⟩ ≤ Erdos287.max_gap k s := by
    unfold Erdos287.max_gap
    exact le_sup (f := fun i : Fin (k - 1) => s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)
      (mem_univ (⟨j - 1, by omega⟩ : Fin (k - 1)))
  have hidx : (⟨(j - 1) + 1, by omega⟩ : Fin k) = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
  rw [hidx] at hgap
  have hne := hx ⟨j, hj⟩
  exact ⟨⟨j, hj⟩, by omega⟩

/-- A strictly monotone `s : Fin k → ℕ` satisfies `s 0 + i ≤ s i`. -/
theorem add_le_of_strictMono {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (i : ℕ) (hi : i < k) : s ⟨0, by omega⟩ + i ≤ s ⟨i, hi⟩ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h1 := ih (by omega)
    have hlt : s ⟨i, by omega⟩ < s ⟨i + 1, hi⟩ := hs (by simp [Fin.lt_def])
    omega

/-- **Erdős #287, conditional** (FC `erdos_287.variants.prime_conjecture_implies`): if for all
large `N` there is a prime `p ∈ [N, 2N]` with `(p + 1)/2` prime, then every long enough
Egyptian-fraction representation `1 = ∑ 1/nᵢ` with `1 < n₁ < ⋯ < n_k` has a gap `≥ 3`. -/
theorem prime_conjecture_implies :
    type_of% @_root_.Erdos287.erdos_287.variants.prime_conjecture_implies := by
  intro hPC
  obtain ⟨N₀, hN₀⟩ := hPC
  refine ⟨2 * N₀ + 300, ?_⟩
  intro k hk₀ hk s hs h0 hsum
  by_contra hg
  push Not at hg
  classical
  set S := univ.image s with hSdef
  set a := s ⟨0, by omega⟩ with ha
  set M := s ⟨k - 1, by omega⟩ with hMdef
  have hmem : ∀ i, s i ∈ S := fun i => mem_image_of_mem s (mem_univ i)
  have hSM : ∀ n ∈ S, a ≤ n ∧ n ≤ M := by
    intro n hn
    obtain ⟨i, -, rfl⟩ := mem_image.1 hn
    have hi := i.isLt
    exact ⟨hs.monotone (Fin.le_def.2 (Nat.zero_le _)),
      hs.monotone (Fin.le_def.2 (by simp only; omega))⟩
  have hS0 : ∀ n ∈ S, 0 < n := fun n hn => by have := (hSM n hn).1; omega
  have hSsum : ∑ n ∈ S, (1 : ℚ) / n = 1 := by
    rw [hSdef, sum_image (fun i _ j _ h => hs.injective h)]
    have : ((∑ i : Fin k, (1 : ℚ) / (s i : ℚ) : ℚ) : ℝ) = 1 := by
      rw [← hsum]; push_cast; rfl
    exact_mod_cast this
  have hMk : k + 1 ≤ M := by
    have := add_le_of_strictMono (by omega) s hs (k - 1) (by omega)
    omega
  set N := (M - 1) / 2 with hN
  obtain ⟨p, hp, hNp, hp2N, hq⟩ := hN₀ N (by omega)
  by_cases hpS : p ∈ S
  · exact sum_inv_ne_one_of_prime hS0 hp (by omega) ⟨p, hpS, dvd_rfl⟩
      (fun n hn _ => by have := (hSM n hn).2; omega) hSsum
  rcases lt_trichotomy a p with hlt | heq | hgt
  · have hx : ∀ i, s i ≠ p := fun i h => hpS (h ▸ hmem i)
    obtain ⟨i, hi⟩ := succ_mem_of_max_gap_le_two (by omega) s (by omega) hlt
      (show p ≤ M by omega) hx
    have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
    exact sum_inv_ne_one_of_prime hS0 hq (by omega) ⟨p + 1, hi ▸ hmem i, ⟨2, by omega⟩⟩
      (fun n hn _ => by have := (hSM n hn).2; omega) hSsum
  · exact hpS (heq ▸ hmem _)
  · have hlt1 := sum_inv_lt_one_of_subset (a := a) (by omega)
      (fun n hn => ⟨(hSM n hn).1, by have := (hSM n hn).2; omega⟩)
    rw [hSsum] at hlt1
    exact lt_irrefl _ hlt1

end ErdosSwarm.Erdos287
