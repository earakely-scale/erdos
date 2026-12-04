import ErdosSwarm.Erdos530Gap428.Data
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The analytic parameters of the 427/428 bound at `m₀ = 2¹⁸¹`

Step 8 of the plan in `ErdosSwarm/Erdos530Gap428/Plan.lean`: the two estimates of §4 of
`experiments/erdos530/upper-smaller-k/NOTES.md` for every host with `√M ≥ 2¹⁸¹`.

* The endpoint error `52 m^(-1/8) + 64 m^(-1/4)` is at most `52/(3·2²¹) + 64/(3·2²¹)²`,
  since `(3·2²¹)⁸ ≤ 2¹⁸¹`; with the tail `1/50000` this is below the gap `3/100000`.
* For the entropy put `r = log m / m^(1/4)`. It is antitone above `exp 4`
  (`Real.log_div_self_rpow_antitoneOn`), so `r ≤ ρ := 181·(7/10)·16/(19·2⁴⁵)`, using
  `log 2 ≤ 7/10` and `(19/16)⁴ ≤ 2`. With `q` the fingerprint rate,
  `(2 q log M)³ = 55987200000 r⁴ ≤ (2⁻³⁷)³`, `log M ≤ 2 r m` and the refinement term is
  `96 r m`. So the entropy is at most `(2⁻³⁷ + 98 ρ) m < (tail² − reserve) m`.

The bound `log M / m ≤ 2ρ` is cruder than the `256/2¹⁸¹` of the plan's docstring and still fits.
-/

namespace ErdosSwarm.Erdos530Gap428

open ErdosSwarm.Erdos530Gap

/-- `log m / m^(1/4)` at `m ≥ 2¹⁸¹` is at most its value at `2¹⁸¹`, which is at most
`181·(7/10)·16/(19·2⁴⁵)`. -/
theorem log_div_rpow_quarter_le {m : ℝ} (hm : (2 : ℝ) ^ 181 ≤ m) :
    Real.log m / m ^ (1 / 4 : ℝ) ≤ 181 * (7 / 10) * 16 / (19 * 2 ^ 45) := by
  have hexp : Real.exp (1 / 4 : ℝ)⁻¹ ≤ (2 : ℝ) ^ 181 := by
    have h1 : Real.exp (1 / 4 : ℝ)⁻¹ = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := by gcongr; exact Real.exp_one_lt_three.le
      _ ≤ 2 ^ 181 := by norm_num
  have hanti := Real.log_div_self_rpow_antitoneOn (a := 1 / 4) (by norm_num)
    (Set.mem_Ici.mpr hexp) (Set.mem_Ici.mpr (hexp.trans hm)) hm
  simp only at hanti
  refine hanti.trans ?_
  have hlog : Real.log ((2 : ℝ) ^ 181) = 181 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have hroot : (19 / 16 : ℝ) * 2 ^ 45 ≤ ((2 : ℝ) ^ 181) ^ (1 / 4 : ℝ) := by
    have h4 : ((19 / 16 : ℝ) * 2 ^ 45) = (((19 / 16 : ℝ) * 2 ^ 45) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  rw [hlog]
  calc 181 * Real.log 2 / ((2 : ℝ) ^ 181) ^ (1 / 4 : ℝ)
      ≤ 181 * (7 / 10) / ((19 / 16 : ℝ) * 2 ^ 45) := by gcongr
    _ = _ := by norm_num

/-- 8. The two analytic estimates in §4 at `m₀ = 2¹⁸¹`: the endpoint error with the tail is
below the gap, and the covering and refinement entropies fit under the Hoeffding exponent
with the reserve to spare. -/
theorem entropy_and_error {M : ℕ} (hm : (2 : ℝ) ^ 181 ≤ Real.sqrt M) :
    intervalError (Real.sqrt M) + tail < gap ∧
      coverLog M sigma + refinementLog (Real.sqrt M) <
        (tail ^ 2 - reserve) * Real.sqrt M := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = Real.sqrt M := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hM : m ^ 2 = (M : ℝ) := by rw [hmdef]; exact Real.sq_sqrt (Nat.cast_nonneg M)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ Real.rpow_pos_of_pos hm₀ _
  have hu8 : u ^ 8 = m := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hpower (a : ℝ) : m ^ a = u ^ (8 * a) := by
    rw [← hu8, ← Real.rpow_natCast_mul hu₀.le]; norm_num
  have hlarge : (3 * 2 ^ 21 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [hu8]
    exact le_trans (by norm_num) hm
  have hu₁ : 1 ≤ u := le_trans (by norm_num) hlarge
  constructor
  · have herror : intervalError m = 52 / u + 64 / u ^ 2 := by
      unfold intervalError
      rw [Real.rpow_neg hm₀.le, Real.rpow_neg hm₀.le, hpower (1/8), hpower (1/4)]
      norm_num [div_eq_mul_inv]
    rw [herror]
    calc 52 / u + 64 / u ^ 2 + tail
        ≤ 52 / (3 * 2 ^ 21 : ℝ) + 64 / (3 * 2 ^ 21 : ℝ) ^ 2 + tail := by gcongr
      _ < gap := by norm_num [tail, gap]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.log m / u ^ 2 := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 181 * (7 / 10) * 16 / (19 * 2 ^ 45) := ⟨_, rfl⟩
    have hlogm : Real.log m = r * u ^ 2 := by rw [hr]; field_simp
    have hr₀ : 0 ≤ r := by
      rw [hr]
      exact div_nonneg (Real.log_nonneg (le_trans (by norm_num) hm)) (by positivity)
    have hrρ : r ≤ ρ := by
      have h := log_div_rpow_quarter_le hm
      rw [hpower (1/4)] at h
      norm_num at h
      rw [hr, hρ]
      norm_num
      exact h
    have hlogM : Real.log M = 2 * (r * u ^ 2) := by
      rw [← hM, Real.log_pow, hlogm]; norm_num
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = fingerprintRate M sigma := ⟨_, rfl⟩
    have hq₀ : 0 ≤ q := by
      rw [hq]; unfold fingerprintRate sigma; positivity
    have hq3 : q ^ 3 = 874800000 * r / u ^ 6 := by
      have hv : 0 ≤ 3240000 * Real.log M / (sigma * Real.sqrt M) := by
        unfold sigma; positivity
      calc q ^ 3 = 3240000 * Real.log M / (sigma * Real.sqrt M) := by
            rw [hq]; unfold fingerprintRate
            rw [← Real.rpow_mul_natCast hv]; norm_num
        _ = 3240000 * (2 * (r * u ^ 2)) / (1 / 135 * u ^ 8) := by
            rw [← hmdef, hlogM, hu8]; rfl
        _ = _ := by field_simp; ring
    have hfirst : 4 * q * (r * u ^ 2) ≤ 1 / 2 ^ 37 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 37)
      calc (4 * q * (r * u ^ 2)) ^ 3 = 64 * q ^ 3 * (r * u ^ 2) ^ 3 := by ring
        _ = 64 * (874800000 * r / u ^ 6) * (r * u ^ 2) ^ 3 := by rw [hq3]
        _ = 55987200000 * r ^ 4 := by field_simp; ring
        _ ≤ 55987200000 * ρ ^ 4 := by gcongr
        _ ≤ (1 / 2 ^ 37) ^ 3 := by rw [hρ]; norm_num
    have hcover : coverLog M sigma = 4 * q * (r * u ^ 2) * m + 2 * (r * u ^ 2) := by
      unfold coverLog
      rw [← hq, ← hmdef, hlogM]; ring
    have hsecond : 2 * (r * u ^ 2) ≤ 2 * ρ * m := by
      have hpow : u ^ 2 ≤ u ^ 8 := pow_le_pow_right₀ hu₁ (by norm_num)
      calc 2 * (r * u ^ 2) ≤ 2 * (r * u ^ 8) := by gcongr
        _ = 2 * r * m := by rw [hu8]; ring
        _ ≤ 2 * ρ * m := by gcongr
    have href : refinementLog m = 96 * r * m := by
      unfold refinementLog
      rw [hpower (3/4), hlogm, ← hu8]
      norm_num
      ring
    have hthird : refinementLog m ≤ 96 * ρ * m := by
      rw [href]; gcongr
    have hconst : 1 / 2 ^ 37 + 2 * ρ + 96 * ρ < tail ^ 2 - reserve := by
      rw [hρ]; norm_num [tail, reserve]
    calc coverLog M sigma + refinementLog m
        ≤ 1 / 2 ^ 37 * m + 2 * ρ * m + 96 * ρ * m := by
          rw [hcover]
          have := mul_le_mul_of_nonneg_right hfirst hm₀.le
          linarith only [this, hsecond, hthird]
      _ = (1 / 2 ^ 37 + 2 * ρ + 96 * ρ) * m := by ring
      _ < (tail ^ 2 - reserve) * m := mul_lt_mul_of_pos_right hconst hm₀

end ErdosSwarm.Erdos530Gap428
