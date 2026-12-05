import ErdosSwarm.Erdos955DivisorTuples
import ErdosSwarm.Erdos955PrimeIntervals
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Counting the two marked primes in the divisor window for Erdős problem 955

For a fixed cofactor `m` and large-prime product `v`, count the second marked
prime up to `X / (m*p)`, then sum the reciprocals of the first marked prime
in its window. This proves the finite estimate preceding equation (10) of
`experiments/erdos955/divisor-window/NOTES.md`, with real cutoffs.
-/

namespace ErdosSwarm.Erdos955

open Finset
open scoped Nat.Prime

private theorem card_second_primes_le {Z V : ℝ} (hZ : 1 < Z) (hV : 0 ≤ V)
    (hπ : ∀ x : ℝ, Z ≤ x → (π ⌊x⌋₊ : ℝ) ≤ (7 / 5) * x / Real.log x) :
    (((Ioc ⌊Z⌋₊ ⌊V⌋₊).filter Nat.Prime).card : ℝ) ≤ (7 / 5) * V / Real.log Z := by
  have hlogZ := Real.log_pos hZ
  by_cases hVZ : V ≤ Z
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono hVZ), filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hZV := le_of_lt (lt_of_not_ge hVZ)
  have hsub : (Ioc ⌊Z⌋₊ ⌊V⌋₊).filter Nat.Prime ⊆ Nat.primesLE ⌊V⌋₊ := by
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hp).2, hprime⟩
  calc
    _ ≤ ((Nat.primesLE ⌊V⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (π ⌊V⌋₊ : ℝ) := by rw [Nat.primesLE_card_eq_primeCounting]
    _ ≤ _ := hπ V hZV
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlogZ
      (Real.log_le_log (zero_lt_one.trans hZ) hZV)

private theorem sum_first_primes_inv_le {A B S Z : ℝ} {v : ℕ}
    (hA : 0 < A) (hAB : A ≤ B) (hS : 1 ≤ S) (hZ : 1 < Z) (hv : 0 < v)
    (hrec : ∀ U V : ℝ, Z ≤ U → U ≤ V →
      ∑ p ∈ (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
        (7 / 5) * (1 + Real.log (V / U)) / Real.log U) :
    ∑ p ∈ (Ioc ⌊Z⌋₊ (⌊B⌋₊ / v)).filter (fun p => p.Prime ∧ ⌊A⌋₊ < p * v * ⌊S⌋₊),
      (p : ℝ)⁻¹ ≤ (7 / 5) * (1 + Real.log (B * S / A)) / Real.log Z := by
  let U := max Z (A / (v * S))
  let V := B / v
  have hZU : Z ≤ U := le_max_left ..
  have hU := (zero_lt_one.trans hZ).trans_le hZU
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hS' := zero_lt_one.trans_le hS
  have hB := hA.trans_le hAB
  have hV : 0 < V := div_pos hB hv'
  have hwidth : 1 ≤ B * S / A :=
    (one_le_div hA).mpr (hAB.trans (le_mul_of_one_le_right hB.le hS))
  have hsub : (Ioc ⌊Z⌋₊ (⌊B⌋₊ / v)).filter (fun p => p.Prime ∧ ⌊A⌋₊ < p * v * ⌊S⌋₊) ⊆
      (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp, hprime, hlower⟩ := mem_filter.mp hp
    obtain ⟨hZp, hpB⟩ := mem_Ioc.mp hp
    have hAp : A < (p : ℝ) * v * S := calc
      A < ((p * v * ⌊S⌋₊ : ℕ) : ℝ) := Nat.lt_of_floor_lt hlower
      _ = (p : ℝ) * v * ⌊S⌋₊ := by push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hS'.le) (by positivity)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hU.le).mpr ?_, ?_⟩, hprime⟩
    · exact max_lt (Nat.lt_of_floor_lt hZp)
        ((div_lt_iff₀ (mul_pos hv' hS')).mpr (by simpa [mul_assoc] using hAp))
    · simpa only [V, Nat.floor_div_natCast] using hpB
  calc
    _ ≤ ∑ p ∈ (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := by
      by_cases hempty : V ≤ U
      · rw [Ioc_eq_empty_of_le (Nat.floor_mono hempty), filter_empty, sum_empty]
        have := Real.log_nonneg hwidth
        have := Real.log_pos hZ
        positivity
      have hUV := le_of_lt (lt_of_not_ge hempty)
      have hratio : V / U ≤ B * S / A := calc
        V / U ≤ V / (A / (v * S)) := div_le_div_of_nonneg_left hV.le
          (div_pos hA (mul_pos hv' hS')) (le_max_right ..)
        _ = _ := by dsimp [V]; field_simp
      calc
        _ ≤ _ := hrec U V hZU hUV
        _ ≤ (7 / 5) * (1 + Real.log (B * S / A)) / Real.log U :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_right
              (Real.log_le_log (div_pos hV hU) hratio) _) (by norm_num))
            (Real.log_pos (hZ.trans_le hZU)).le
        _ ≤ _ := div_le_div_of_nonneg_left
          (by have := Real.log_nonneg hwidth; positivity) (Real.log_pos hZ)
          (Real.log_le_log (zero_lt_one.trans hZ) hZU)

/-- One absolute cutoff suffices for every choice of the divisor window, large-prime
product cap and cofactor. The upper bound counts ordered tuples, before taking their image. -/
theorem exists_divisorWindowTuples_bound :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ (X Y k : ℕ) (A B S Z : ℝ),
      0 < X → 0 < A → A ≤ B → 1 ≤ S → Z₀ ≤ Z →
      ((divisorWindowTuples X ⌊A⌋₊ ⌊B⌋₊ Y ⌊Z⌋₊ ⌊S⌋₊ k).card : ℝ) ≤
        (7 / 5) ^ 2 * X * (2 : ℝ) ^ k * (1 + Real.log (B * S / A)) *
          (1 + Real.log X) / (Real.log Z) ^ 2 := by
  obtain ⟨Z₀, hZ₀, hπ, hrec⟩ := exists_primeReciprocal_interval_bounds
  refine ⟨Z₀, hZ₀, ?_⟩
  intro X Y k A B S Z hX hA hAB hS hZ₀Z
  have hZ := hZ₀.trans_le hZ₀Z
  have hlogZ := Real.log_pos hZ
  let Cq := (7 / 5) * (X : ℝ) / Real.log Z
  let Cp := (7 / 5) * (1 + Real.log (B * S / A)) / Real.log Z
  have hCq : 0 < Cq := by dsimp [Cq]; positivity
  have hwidth : 1 ≤ B * S / A :=
    (one_le_div hA).mpr (hAB.trans (le_mul_of_one_le_right (hA.trans_le hAB).le hS))
  have hCp : 0 ≤ Cp := by dsimp [Cp]; have := Real.log_nonneg hwidth; positivity
  let Ms := (Ioc 0 X).filter (fun m => largePrimeCount Y m ≤ k)
  let Ps := fun v : ℕ =>
    (Ioc ⌊Z⌋₊ (⌊B⌋₊ / v)).filter (fun p => p.Prime ∧ ⌊A⌋₊ < p * v * ⌊S⌋₊)
  have hq (m p : ℕ) : (((Ioc ⌊Z⌋₊ (X / (m * p))).filter Nat.Prime).card : ℝ) ≤
      (Cq * (m : ℝ)⁻¹) * (p : ℝ)⁻¹ := by
    rw [← Nat.floor_div_eq_div (K := ℝ) X (m * p)]
    refine (card_second_primes_le hZ (by positivity)
      (fun x hx => hπ x (hZ₀Z.trans hx))).trans_eq ?_
    dsimp [Cq]
    push_cast
    ring
  have hp (v : ℕ) (hv : 0 < v) : ∑ p ∈ Ps v, (p : ℝ)⁻¹ ≤ Cp :=
    sum_first_primes_inv_le hA hAB hS hZ hv (fun U V hU hUV => (hrec U V (hZ₀Z.trans hU) hUV).2)
  have hmSum : ∑ m ∈ Ms, (m : ℝ)⁻¹ ≤ 1 + Real.log X := calc
    _ ≤ ∑ m ∈ Ioc 0 X, (m : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = (harmonic X : ℝ) := by
      rw [show Ioc 0 X = Icc 1 X by ext m; simp; omega]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log _
  rw [card_divisorWindowTuples]
  push_cast
  change (∑ m ∈ Ms, ∑ v ∈ largePrimeProducts Y m, ∑ p ∈ Ps v,
    (((Ioc ⌊Z⌋₊ (X / (m * p))).filter Nat.Prime).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ m ∈ Ms, (Cq * Cp * 2 ^ k) * (m : ℝ)⁻¹ := by
      refine sum_le_sum fun m hm => ?_
      have hm' : 0 ≤ Cq * (m : ℝ)⁻¹ := by positivity
      calc
        _ ≤ ∑ _v ∈ largePrimeProducts Y m, (Cq * (m : ℝ)⁻¹) * Cp := by
          refine sum_le_sum fun v hv => ?_
          calc
            _ ≤ ∑ p ∈ Ps v, (Cq * (m : ℝ)⁻¹) * (p : ℝ)⁻¹ := sum_le_sum fun p _ => hq m p
            _ = _ := (mul_sum ..).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hp v (pos_of_mem_largePrimeProducts hv)) hm'
        _ = ((largePrimeProducts Y m).card : ℝ) * ((Cq * (m : ℝ)⁻¹) * Cp) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ k * ((Cq * (m : ℝ)⁻¹) * Cp) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm' hCp)
          exact_mod_cast card_largePrimeProducts_le (mem_filter.mp hm).2
        _ = _ := by ring
    _ = (Cq * Cp * 2 ^ k) * ∑ m ∈ Ms, (m : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ (Cq * Cp * 2 ^ k) * (1 + Real.log X) := mul_le_mul_of_nonneg_left hmSum (by positivity)
    _ = _ := by dsimp [Cq, Cp]; ring

/-- The same estimate bounds the number of distinct eligible inputs. -/
theorem exists_goodDivisorWindowInputs_bound :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ (X Y M k : ℕ) (A B S Z : ℝ),
      0 < X → 0 < A → A ≤ B → 1 ≤ S → Z₀ ≤ Z → Y ≤ ⌊Z⌋₊ → M ≤ ⌊A⌋₊ →
      ((goodDivisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ Y ⌊Z⌋₊ ⌊S⌋₊ M k).card : ℝ) ≤
        (7 / 5) ^ 2 * X * (2 : ℝ) ^ k * (1 + Real.log (B * S / A)) *
          (1 + Real.log X) / (Real.log Z) ^ 2 := by
  obtain ⟨Z₀, hZ₀, htuple⟩ := exists_divisorWindowTuples_bound
  refine ⟨Z₀, hZ₀, ?_⟩
  intro X Y M k A B S Z hX hA hAB hS hZ hYZ hMA
  exact (Nat.cast_le.mpr (card_goodDivisorWindowInputs_le hYZ hMA)).trans
    (htuple X Y k A B S Z hX hA hAB hS hZ)

end ErdosSwarm.Erdos955
