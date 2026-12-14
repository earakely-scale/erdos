import Mathlib
import FormalConjectures.ErdosProblems.«382»
import ErdosSwarm.Erdos961SylvesterSchur

/-!
# Erdős #382: the Ramachandra variant, `v − u < √v`

FC `Erdos382.erdos_382.variants.ramachandra` asks for `v − u ≤ v ^ (1/2 + ε)` for every pair
`u ≤ v` with `LargestPrimeRepeated u v` and `v` large. We prove the sharper bound
`(v − u + 1)² ≤ v` for *every* such pair, by an elementary argument:

* `v < 2u` (FC's `lt_two_mul_of_largestPrimeRepeated`), so `2(v − u) ≤ v`, and Sylvester–Schur
  (`ErdosSwarm.Erdos961.sylvester_schur`) applied to `C(v, v − u)` gives a prime `q > v − u`
  dividing one of `u + 1, …, v`. Hence the largest prime `p` of `∏_{u ≤ m ≤ v} m` is `> v − u`.
* Two distinct multiples of `p` in `[u, v]` would differ by at most `v − u < p`, so `p` divides
  exactly one factor `m₀`. Then `p² ∣ ∏ m` forces `p² ∣ m₀`, so `p² ≤ v`.

Together `(v − u + 1)² ≤ p² ≤ v`.
-/

namespace ErdosSwarm.Erdos382Ramachandra

open Finset Filter Erdos382

/-- For every pair with `LargestPrimeRepeated u v`, the largest prime `p` of the product
satisfies `v − u < p` and `p² ≤ v`. -/
theorem lt_and_sq_le {u v : ℕ} (h : LargestPrimeRepeated u v) :
    v - u < Nat.maxPrimeFac (∏ m ∈ Icc u v, m) ∧ Nat.maxPrimeFac (∏ m ∈ Icc u v, m) ^ 2 ≤ v := by
  have h2 := lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, huv, hv, hdvd⟩ := h
  have hP0 : ∏ m ∈ Icc u v, m ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm ↦ by have := (mem_Icc.1 hm).1; omega
  have hvP : v ∣ ∏ m ∈ Icc u v, m := dvd_prod_of_mem _ (mem_Icc.2 ⟨huv, le_rfl⟩)
  have hP1 : 1 < ∏ m ∈ Icc u v, m :=
    lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hvP)
  set p := Nat.maxPrimeFac (∏ m ∈ Icc u v, m) with hpdef
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ hP1
  -- Step 1 (Sylvester–Schur): `v - u < p`.
  have hLp : v - u < p := by
    rcases Nat.eq_zero_or_pos (v - u) with h0 | hL
    · rw [h0]; exact hp.pos
    obtain ⟨q, hq, hLq, hqd⟩ :=
      ErdosSwarm.Erdos961.sylvester_schur (n := v) (k := v - u) hL (by omega)
    have h1 : q ∣ v.descFactorial (v - u) :=
      (Nat.descFactorial_eq_factorial_mul_choose v (v - u)) ▸ Dvd.dvd.mul_left hqd _
    rw [Nat.descFactorial_eq_prod_range] at h1
    obtain ⟨j, hj, hqj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h1
    have hj' := mem_range.mp hj
    have hqP : q ∣ ∏ m ∈ Icc u v, m :=
      hqj.trans (dvd_prod_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩))
    have := Nat.le_maxPrimeFac hP0 hq hqP
    omega
  -- Step 2: `p` divides at most one factor.
  have key : ∀ m ∈ Icc u v, ∀ m' ∈ Icc u v, p ∣ m → p ∣ m' → m = m' := by
    intro m hm m' hm' hpm hpm'
    by_contra hne
    have hm1 := mem_Icc.1 hm
    have hm2 := mem_Icc.1 hm'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpm' hpm)
      omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpm hpm')
      omega
  obtain ⟨m₀, hm₀, hpm₀⟩ :=
    (Prime.dvd_finsetProd_iff hp.prime _).1 (Nat.maxPrimeFac_dvd (n := ∏ m ∈ Icc u v, m))
  rw [← Finset.mul_prod_erase _ _ hm₀] at hdvd
  have hcop : ¬ p ∣ ∏ m ∈ (Icc u v).erase m₀, m := by
    intro hd
    obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
    exact (mem_erase.1 hm).1 (key m (mem_of_mem_erase hm) m₀ hm₀ hpm hpm₀)
  have hsq : p ^ 2 ∣ m₀ :=
    Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop)) hdvd
  have hm₀v := (mem_Icc.1 hm₀)
  exact ⟨hLp, (Nat.le_of_dvd (by omega) hsq).trans hm₀v.2⟩

/-- **Main bound.** `LargestPrimeRepeated u v → (v − u + 1)² ≤ v`. -/
theorem sq_le {u v : ℕ} (h : LargestPrimeRepeated u v) : (v - u + 1) ^ 2 ≤ v := by
  obtain ⟨h1, h2⟩ := lt_and_sq_le h
  exact (Nat.pow_le_pow_left h1 2).trans h2

/-- `LargestPrimeRepeated u v → v − u < √v`. -/
theorem lt_sqrt {u v : ℕ} (h : LargestPrimeRepeated u v) : ((v - u : ℕ) : ℝ) < Real.sqrt v := by
  have hs := sq_le h
  have hcast : (((v - u : ℕ) : ℝ) + 1) ^ 2 ≤ (v : ℝ) := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ ((v - u : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((v - u : ℕ) : ℝ) + 1 ≤ Real.sqrt v := Real.le_sqrt_of_sq_le hcast
  linarith

/-- FC `erdos_382.variants.ramachandra`, with every `v ≥ 1` (not just `v` large). -/
theorem erdos_382_variants_ramachandra :
    type_of% @_root_.Erdos382.erdos_382.variants.ramachandra := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with v hv u h
  have h1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  calc ((v - u : ℕ) : ℝ) ≤ Real.sqrt v := (lt_sqrt h).le
    _ = (v : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    _ ≤ (v : ℝ) ^ ((1 : ℝ) / 2 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

end ErdosSwarm.Erdos382Ramachandra
