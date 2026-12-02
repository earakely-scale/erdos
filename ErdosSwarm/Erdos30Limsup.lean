import ErdosSwarm.Erdos30Lower
import ErdosSwarm.Erdos30Turan

/-!
# Erdős Problem 30: `h N / √N` has limit superior one

For every prime `p`, `h ((p - 1) ^ 2) ≥ p - 1 = √((p - 1) ^ 2)`, so `h N ≥ √N` for infinitely
many `N`. The Erdős–Turán bound `h N ≤ √N + 2 N ^ (1/4)` shows that the quotient
`h N / √N` is at most `1 + 2 N ^ (-1/4)` for `N ≥ 1`. Together they give
`limsup h N / √N = 1`.
-/

namespace ErdosSwarm.Erdos30

open Filter

local notation "h" => _root_.Erdos30.h

/-- `h N ≥ √N` for infinitely many `N`: take `N = (p - 1) ^ 2` for primes `p`. -/
theorem frequently_sqrt_le_h : ∃ᶠ N : ℕ in atTop, Real.sqrt N ≤ (h N : ℝ) := by
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (hfin.toFinset.sup id + 2)
  have hmem : (p - 1) ^ 2 ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hsqrt : Real.sqrt (((p - 1) ^ 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrt]
    exact_mod_cast pred_prime_le_h_sq p hp
  have hle := Finset.le_sup (f := id) hmem
  simp only [id] at hle
  have hsq := Nat.le_self_pow (n := 2) (by norm_num) (p - 1)
  omega

/-- For `N ≥ 1`, `h N / √N ≤ 1 + 2 N ^ (-1/4)`. -/
theorem h_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    (h N : ℝ) / Real.sqrt N ≤ 1 + 2 * (N : ℝ) ^ (-(4⁻¹ : ℝ)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [div_le_iff₀ hsqrt_pos]
  have hsqrt : Real.sqrt N = (N : ℝ) ^ (2⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hprod : (N : ℝ) ^ (-(4⁻¹ : ℝ)) * Real.sqrt N = (N : ℝ) ^ (4⁻¹ : ℝ) := by
    rw [hsqrt, ← Real.rpow_add hNpos]
    norm_num
  calc (h N : ℝ) ≤ Real.sqrt N + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := h_le_sqrt_add_two_mul N hN
    _ = (1 + 2 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) * Real.sqrt N := by rw [← hprod]; ring

/-- For `N ≥ 1`, `h N / √N ≤ 3`. -/
theorem h_div_sqrt_le_three (N : ℕ) (hN : 1 ≤ N) : (h N : ℝ) / Real.sqrt N ≤ 3 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : (N : ℝ) ^ (-(4⁻¹ : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num)
  linarith [h_div_sqrt_le N hN]

/-- The limit superior of `h N / √N` is one. -/
theorem limsup_h_div_sqrt :
    Filter.limsup (fun N : ℕ => (h N : ℝ) / Real.sqrt N) atTop = 1 := by
  set f : ℕ → ℝ := fun N => (h N : ℝ) / Real.sqrt N with hf
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (a := 3)
      (eventually_atTop.mpr ⟨1, fun N hN => h_div_sqrt_le_three N hN⟩)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    (isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun N => by positivity)).isCoboundedUnder_le
  apply le_antisymm
  · -- Upper bound: `f N ≤ 1 + 2 N ^ (-1/4)`, and the right side tends to one.
    have hlim : Tendsto (fun N : ℕ => 1 + 2 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (nhds 1) := by
      have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      simpa using (h0.const_mul 2).const_add 1
    calc limsup f atTop
        ≤ limsup (fun N : ℕ => 1 + 2 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop :=
          limsup_le_limsup (eventually_atTop.mpr ⟨1, fun N hN => h_div_sqrt_le N hN⟩)
            hcobdd hlim.isBoundedUnder_le
      _ = 1 := hlim.limsup_eq
  · -- Lower bound: `f N ≥ 1` for infinitely many `N`.
    apply le_limsup_of_frequently_le _ hbdd
    have hpos : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    refine (frequently_sqrt_le_h.and_eventually hpos).mono fun N ⟨hle, hN⟩ => ?_
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    rw [hf, le_div_iff₀ hsqrt_pos]
    linarith

/-- The Erdős–Turán upper bound makes Singer's lower bound equivalent to `h N ~ √N`. -/
theorem singer_iff_isEquivalent_sqrt :
    (type_of% @_root_.Erdos30.erdos_30.variants.singer) ↔
      (type_of% @_root_.Erdos30.erdos_30.variants.isEquivalent_sqrt) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  constructor
  · intro hsinger ε hε
    have hdecay : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hsinger ε hε, eventually_ge_atTop 1,
      hdecay.eventually_le_const (half_pos hε)] with N hlower hN hsmall
    have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hupper : (h N : ℝ) / Real.sqrt N ≤ 1 + ε :=
      (h_div_sqrt_le N hN).trans (by linarith only [hsmall])
    constructor
    · linarith only [hlower]
    · linarith only [(div_le_iff₀ hsqrt).mp hupper]
  · intro hequiv ε hε
    filter_upwards [hequiv hε] with N hbound
    linarith only [hbound.1]

end ErdosSwarm.Erdos30
