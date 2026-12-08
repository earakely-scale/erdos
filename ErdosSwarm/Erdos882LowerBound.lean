import ErdosSwarm.Erdos882Sandor

/-!
# Erdős #882: the ELRSS construction `A_m = {2^m - 2^i : i < m}`

`A_m` is a subset-sum antichain (FC `Erdos882.erdos_882.variants.lower_bound`), and so
`maxAntichainCard n > log₂ n - 1` for `n ≥ 1` (FC `erdos_882.variants.lower_bound_explicit`).

Put `P = 2^m`. A subset indexed by `T ⊆ {0, …, m-1}` has sum `s(T)` with `s(T) + r(T) = |T|·P`,
where `r(T) = ∑_{i ∈ T} 2^i` lies in `[1, P)` for `T ≠ ∅`. Suppose `s₂ = t·s₁` and write
`t·r₁ = q·P + u` with `u < P`. Comparing both sides mod `P` gives `r₂ = u` and `k₂ + q = t·k₁`.
Binary digit sums give `binSum q + k₂ = binSum (t·r₁) ≤ binSum t · k₁`, so
`(t - binSum t)·k₁ ≤ q - binSum q`. The map `v x = x - binSum x` is monotone, and `q < t`.
For `t ≥ 2` and `k₁ ≥ 2` this is impossible. For `k₁ = 1` we have `2q ≤ t`, and then
`v q < v t`. For `t = 1` we get `r₁ = r₂`, so the index sets agree.
-/

namespace ErdosSwarm.Erdos882

open Finset

/-- Appending `q` above `m` low bits adds the digit sums. -/
theorem binSum_add_two_pow_mul {m u : ℕ} (hu : u < 2 ^ m) (q : ℕ) :
    binSum (u + 2 ^ m * q) = binSum u + binSum q := by
  induction m generalizing u with
  | zero =>
    obtain rfl : u = 0 := by simpa using hu
    simp [binSum_zero]
  | succ m ih =>
    have hu' : u / 2 < 2 ^ m := by
      rw [pow_succ] at hu
      omega
    have h : u + 2 ^ (m + 1) * q = u % 2 + 2 * (u / 2 + 2 ^ m * q) := by
      rw [pow_succ]
      have := Nat.mod_add_div u 2
      nlinarith
    rw [h, binSum_bit _ _ (Nat.mod_lt _ (by norm_num)), ih hu', binSum_eq u]
    ring

/-- `x - binSum x` is monotone. -/
theorem sub_binSum_mono {x y : ℕ} (h : x ≤ y) : x - binSum x ≤ y - binSum y := by
  have hmono : Monotone (fun x => x - binSum x) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h1 := binSum_add_le n 1
    have h2 := binSum_le_self (n + 1)
    rw [binSum_one] at h1
    omega
  exact hmono h

/-- A positive number has positive digit sum. -/
theorem one_le_binSum {q : ℕ} (hq : 0 < q) : 1 ≤ binSum q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [binSum_eq q]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := ih (q / 2) (Nat.div_lt_self hq (by norm_num)) (by omega)
      omega
    · omega

/-- If `2q ≤ t` and `t ≥ 2` then `q - binSum q < t - binSum t`. -/
theorem sub_binSum_lt_of_two_mul_le {q t : ℕ} (ht : 2 ≤ t) (hq : 2 * q ≤ t) :
    q - binSum q < t - binSum t := by
  have hbt := binSum_lt_self ht
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp [binSum_zero]
    omega
  · have h1 : 1 ≤ binSum q := one_le_binSum hqpos
    have h2 : 2 * q - binSum (2 * q) ≤ t - binSum t := sub_binSum_mono hq
    rw [binSum_two_mul] at h2
    have h3 := binSum_le_self q
    omega

/-- The arithmetic of the case `|T₁| ≥ 2`. -/
theorem no_two_le_card {t q k₁ k₂ bt bq : ℕ} (hb : bq + k₂ ≤ bt * k₁) (hk : k₂ + q = t * k₁)
    (hmono : q - bq ≤ t - bt) (hbt : bt < t) (hbq : bq ≤ q) (hk1 : 2 ≤ k₁) : False := by
  have hb' : (bq : ℤ) + k₂ ≤ bt * k₁ := by exact_mod_cast hb
  have hk' : (k₂ : ℤ) + q = t * k₁ := by exact_mod_cast hk
  have hm' : (q : ℤ) - bq ≤ (t : ℤ) - bt := by omega
  have hd : (1 : ℤ) ≤ (t : ℤ) - bt := by omega
  have hk1z : (2 : ℤ) ≤ k₁ := by exact_mod_cast hk1
  have hz : ((t : ℤ) - bt) * k₁ ≤ (q : ℤ) - bq := by
    have : ((t : ℤ) - bt) * k₁ = t * k₁ - bt * k₁ := by ring
    linarith
  nlinarith

/-- **Erdős #882, the ELRSS construction**: `{2^m - 2^i : i < m}` is a subset-sum antichain. -/
theorem lower_bound (m : ℕ) : Erdos882.IsSubsetSumAntichain (Erdos882.A m) := by
  intro S₁ h₁ S₂ h₂ hne₁ hne₂ hS hdvd
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.subset_image_iff.mp h₁
  obtain ⟨T₂, hT₂, rfl⟩ := Finset.subset_image_iff.mp h₂
  set P := 2 ^ m with hP
  have hPpos : 0 < P := Nat.two_pow_pos m
  have hlt : ∀ T : Finset ℕ, T ⊆ range m → ∀ i ∈ T, 2 ^ i < P := fun T hT i hi =>
    Nat.pow_lt_pow_right (by norm_num) (mem_range.mp (hT hi))
  have hinj : ∀ T : Finset ℕ, T ⊆ range m →
      Set.InjOn (fun i => 2 ^ m - 2 ^ i) (T : Set ℕ) := by
    intro T hT x hx y hy hxy
    have h1 := hlt T hT x hx
    have h2 := hlt T hT y hy
    have : 2 ^ x = 2 ^ y := by simp only at hxy; omega
    exact Nat.pow_right_injective le_rfl this
  -- `s(T) + r(T) = |T|·P`.
  have hsum : ∀ T : Finset ℕ, T ⊆ range m →
      (∑ a ∈ T.image (fun i => 2 ^ m - 2 ^ i), a) + ∑ i ∈ T, 2 ^ i = T.card * P := by
    intro T hT
    rw [sum_image (hinj T hT), ← sum_add_distrib]
    rw [sum_congr rfl fun i hi => Nat.sub_add_cancel (hlt T hT i hi).le, sum_const, smul_eq_mul]
  have e₁ := hsum T₁ hT₁
  have e₂ := hsum T₂ hT₂
  set s₁ := ∑ a ∈ T₁.image (fun i => 2 ^ m - 2 ^ i), a
  set s₂ := ∑ a ∈ T₂.image (fun i => 2 ^ m - 2 ^ i), a
  set r₁ := ∑ i ∈ T₁, 2 ^ i with hr₁
  set r₂ := ∑ i ∈ T₂, 2 ^ i with hr₂
  have hTne : T₁ ≠ T₂ := fun h => hS (by rw [h])
  have hT₁ne : T₁.Nonempty := image_nonempty.mp hne₁
  have hT₂ne : T₂.Nonempty := image_nonempty.mp hne₂
  have hr₁lt : r₁ < P := Nat.geomSum_lt le_rfl fun k hk => mem_range.mp (hT₁ hk)
  have hr₂lt : r₂ < P := Nat.geomSum_lt le_rfl fun k hk => mem_range.mp (hT₂ hk)
  have hr₂pos : 0 < r₂ := by
    obtain ⟨i, hi⟩ := hT₂ne
    exact lt_of_lt_of_le (Nat.two_pow_pos i) (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have hk₁pos : 1 ≤ T₁.card := card_pos.mpr hT₁ne
  have hk₂pos : 1 ≤ T₂.card := card_pos.mpr hT₂ne
  obtain ⟨t, ht⟩ := hdvd
  set k₁ := T₁.card
  set k₂ := T₂.card
  set q := t * r₁ / P with hq
  set u := t * r₁ % P with hu
  have hdiv : u + P * q = t * r₁ := Nat.mod_add_div _ _
  have hult : u < P := Nat.mod_lt _ hPpos
  -- Comparing both sides mod `P`.
  have hkey : r₂ = u ∧ k₂ + q = t * k₁ := by
    have E : ((t : ℤ) * k₁ - k₂ - q) * P = (u : ℤ) - r₂ := by
      have e₁' : (s₁ : ℤ) + r₁ = k₁ * P := by exact_mod_cast e₁
      have e₂' : (s₂ : ℤ) + r₂ = k₂ * P := by exact_mod_cast e₂
      have ht' : (s₂ : ℤ) = s₁ * t := by exact_mod_cast ht
      have hdiv' : (u : ℤ) + P * q = t * r₁ := by exact_mod_cast hdiv
      linear_combination (-(t : ℤ)) * e₁' + e₂' - ht' - hdiv'
    have hX : (t : ℤ) * k₁ - k₂ - q = 0 := by
      rcases lt_trichotomy ((t : ℤ) * k₁ - k₂ - q) 0 with h | h | h
      · have : ((t : ℤ) * k₁ - k₂ - q) * P ≤ -P := by nlinarith
        have : (r₂ : ℤ) < P := by exact_mod_cast hr₂lt
        omega
      · exact h
      · have : (P : ℤ) ≤ ((t : ℤ) * k₁ - k₂ - q) * P := by nlinarith
        have : (u : ℤ) < P := by exact_mod_cast hult
        have : (0 : ℤ) < r₂ := by exact_mod_cast hr₂pos
        omega
    rw [hX, zero_mul] at E
    constructor
    · omega
    · have : ((k₂ + q : ℕ) : ℤ) = ((t * k₁ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  obtain ⟨hr, hk⟩ := hkey
  have hbin₁ : binSum r₁ = k₁ := binSum_sum_two_pow T₁
  have hbin₂ : binSum r₂ = k₂ := binSum_sum_two_pow T₂
  have hqt : q < t ∨ t = 0 := by
    rcases Nat.eq_zero_or_pos t with h0 | htpos
    · exact Or.inr h0
    · left
      rw [hq, Nat.div_lt_iff_lt_mul hPpos]
      exact Nat.mul_lt_mul_of_pos_left hr₁lt htpos
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · -- `t ≤ 1`.
    rcases Nat.lt_or_ge t 1 with h0 | h1
    · have : t = 0 := by omega
      subst this
      omega
    · have ht1 : t = 1 := by omega
      subst ht1
      have hu1 : u = r₁ := by rw [hu, one_mul, Nat.mod_eq_of_lt hr₁lt]
      exact hTne (Finset.geomSum_injective le_rfl (by show r₁ = r₂; rw [hr, hu1]))
  · -- `t ≥ 2`.
    have hqt' : q < t := hqt.resolve_right (by omega)
    have hb : binSum q + k₂ ≤ binSum t * k₁ := by
      have h1 : binSum (t * r₁) ≤ binSum t * k₁ := hbin₁ ▸ binSum_mul_le t r₁
      rw [← hdiv, binSum_add_two_pow_mul hult, ← hr, hbin₂] at h1
      omega
    have hbt := binSum_lt_self ht2
    have hbq := binSum_le_self q
    have hmono := sub_binSum_mono hqt'.le
    rcases Nat.lt_or_ge k₁ 2 with hk1 | hk1
    · -- `k₁ = 1`: `T₁ = {i}` with `i < m`, so `2q ≤ t`.
      have hk1' : k₁ = 1 := by omega
      obtain ⟨i, hi⟩ := card_eq_one.mp hk1'
      have him : i < m := mem_range.mp (hT₁ (by rw [hi]; exact mem_singleton_self i))
      have hr1 : r₁ = 2 ^ i := by rw [hr₁, hi, sum_singleton]
      have h2r : 2 * r₁ ≤ P := by
        rw [hr1, hP, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) him
      have h2q : 2 * q ≤ t := by
        have hqP : P * q ≤ t * r₁ := by omega
        have : P * (2 * q) ≤ P * t := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hPpos
      have hlt' := sub_binSum_lt_of_two_mul_le ht2 h2q
      rw [hk1'] at hb hk
      omega
    · -- `k₁ ≥ 2`: `(t - binSum t)·k₁ ≤ q - binSum q ≤ t - binSum t`.
      exact no_two_le_card hb hk hmono hbt hbq hk1

/-- **Erdős #882, explicit lower bound**: `log₂ n - 1 < maxAntichainCard n` for `n ≥ 1`. -/
theorem lower_bound_explicit (n : ℕ) (hn : 0 < n) :
    Real.logb 2 n - 1 < (Erdos882.maxAntichainCard n : ℝ) := by
  set m := Nat.log 2 n with hm
  have hpow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsub : Erdos882.A m ⊆ Finset.Icc 1 n :=
    (Erdos882.A_subset_Icc m).trans (Finset.Icc_subset_Icc le_rfl (by omega))
  have hmem : m ∈ {k | ∃ A ⊆ Finset.Icc 1 n, Erdos882.IsSubsetSumAntichain A ∧ A.card = k} :=
    ⟨Erdos882.A m, hsub, lower_bound m, Erdos882.card_A m⟩
  have hbdd : BddAbove {k | ∃ A ⊆ Finset.Icc 1 n, Erdos882.IsSubsetSumAntichain A ∧ A.card = k} := by
    refine ⟨n, fun k ⟨A, hA, _, hk⟩ => ?_⟩
    rw [← hk]
    simpa using Finset.card_le_card hA
  have hle : m ≤ Erdos882.maxAntichainCard n := le_csSup hbdd hmem
  have hlog : Real.logb 2 n < m + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast hn)]
    have : ((n : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_pow] at this
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simpa using this
  have : (m : ℝ) ≤ Erdos882.maxAntichainCard n := by exact_mod_cast hle
  linarith

end ErdosSwarm.Erdos882
