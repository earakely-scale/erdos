import ErdosSwarm.Erdos5WindowMoments
import Mathlib.NumberTheory.Chebyshev

/-!
# The mean number of primes in logarithmic windows

Let `S` count the incidences of a start `x < X` and a prime in `(x, x + c log x]`.
For every fixed `c ≥ 0`, we prove `S = c π(X) log X + o(X)`. Chebyshev's lower
bound then gives `S / (π(X) log X) → c`.

Put `L = log X`. Beyond `X / L²`, each window length lies between the floors
of `c (L - 2 log L)` and `c L`. The finite first-moment estimates for these two
fixed lengths bound the total. Dropping earlier starts costs at most
`⌈X / L²⌉ · c L`, and the difference in the lengths costs at most
`(2c log L + 1) π(X)`.
-/

open Filter Finset Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- Total prime incidences in the windows `(x, x + c log x]` with integer starts `x < X`. -/
noncomputable def logWindowPrimeSum (c : ℝ) (X : ℕ) : ℕ :=
  ∑ x ∈ range X, primesInWindow x ⌊c * log x⌋₊

private theorem primesInWindow_le_length (x H : ℕ) : primesInWindow x H ≤ H := by
  simpa [primesInWindow, Nat.card_Ioc] using card_filter_le (Ioc x (x + H)) Nat.Prime

private theorem primesInWindow_mono_length (x : ℕ) {h H : ℕ} (hle : h ≤ H) :
    primesInWindow x h ≤ primesInWindow x H :=
  card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left hle x)))

/-- Fixed windows of length `H` dominate everywhere. Windows of length `h` give a
lower bound after the first `M` starts, at a cost of at most `M h` incidences. -/
private theorem window_sum_bounds (w : ℕ → ℕ) (X M h H : ℕ)
    (hlo : ∀ x < X, M ≤ x → h ≤ w x) (hhi : ∀ x < X, w x ≤ H) :
    h * X.primeCounting ≤ (∑ x ∈ range X, primesInWindow x (w x)) + M * h + h ^ 2 ∧
    (∑ x ∈ range X, primesInWindow x (w x)) ≤ H * X.primeCounting + H ^ 2 := by
  have hshift := primesInWindow_le_length X H
  rw [primesInWindow_eq_sub] at hshift
  have hend : (X + H).primeCounting ≤ X.primeCounting + H := by omega
  have hinitial : h.primeCounting ≤ h := by
    simpa [primesInWindow_eq_sub] using primesInWindow_le_length 0 h
  constructor
  · have hcount : ∑ x ∈ range X, primesInWindow x h ≤
        (∑ x ∈ range X, primesInWindow x (w x)) + M * h := by
      have hsmall : (∑ x ∈ range X, if x < M then h else 0) ≤ M * h := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (card_le_card (show (range X).filter (· < M) ⊆ range M from
          fun _ hx => mem_range.mpr (mem_filter.mp hx).2)).trans_eq (card_range M)
      refine le_trans ?_ (Nat.add_le_add_left hsmall _)
      rw [← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      split_ifs with hxM
      · exact (primesInWindow_le_length x h).trans (Nat.le_add_left _ _)
      · simpa using primesInWindow_mono_length x (hlo x (mem_range.mp hx) (by omega))
    calc
      h * X.primeCounting ≤ h * (X.primeCounting - h.primeCounting + h) :=
        Nat.mul_le_mul_left h (by omega)
      _ = h * (X.primeCounting - h.primeCounting) + h ^ 2 := by ring
      _ ≤ _ := Nat.add_le_add_right
        ((mul_primeCounting_sub_le_sum_primesInWindow X h).trans hcount) _
  · calc
      _ ≤ ∑ x ∈ range X, primesInWindow x H :=
        sum_le_sum fun x hx => primesInWindow_mono_length x (hhi x (mem_range.mp hx))
      _ ≤ H * (X + H).primeCounting := sum_primesInWindow_le_mul_primeCounting X H
      _ ≤ H * (X.primeCounting + H) := Nat.mul_le_mul_left H hend
      _ = _ := by ring

private theorem logWindowPrimeSum_error_bound {c K : ℝ} (hc : 0 ≤ c) {X : ℕ}
    (hX : 0 < (X : ℝ)) (hL : 1 ≤ log (X : ℝ))
    (hπ : (X.primeCounting : ℝ) ≤ K * X / log X) :
    |((logWindowPrimeSum c X : ℝ) - c * log X * X.primeCounting) / X| ≤
      c ^ 2 * (log X ^ 2 / X) + c * (1 / log X) + c * (log X / X) +
        K * (2 * c * (log (log X) / log X) + 1 / log X) := by
  let L := log (X : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hlogL : 0 ≤ log L := log_nonneg hL
  let M := ⌈(X : ℝ) / L ^ 2⌉₊
  let h := ⌊c * (L - 2 * log L)⌋₊
  let H := ⌊c * L⌋₊
  have hcut : 0 < (X : ℝ) / L ^ 2 := by positivity
  have hlogcut : log ((X : ℝ) / L ^ 2) = L - 2 * log L := by
    rw [log_div hX.ne' (by positivity), log_pow]
    simp [L]
  have hM : (M : ℝ) ≤ X / L ^ 2 + 1 := (Nat.ceil_lt_add_one hcut.le).le
  have hH : (H : ℝ) ≤ c * L := Nat.floor_le (mul_nonneg hc hLpos.le)
  have hh : (h : ℝ) ≤ c * L := by
    refine le_trans ?_ hH
    exact_mod_cast (show h ≤ H from Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hc))
  have herr : c * L - (h : ℝ) ≤ 2 * c * log L + 1 := by
    linarith [Nat.lt_floor_add_one (c * (L - 2 * log L))]
  obtain ⟨hlo, hhi⟩ := window_sum_bounds (fun x => ⌊c * log x⌋₊) X M h H (by
    intro x _ hx
    have hcx : (X : ℝ) / L ^ 2 ≤ x := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (hlogcut ▸ log_le_log hcut hcx) hc)) (by
    intro x hx
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hc
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · simpa [L] using hLpos.le
    · exact log_le_log (by exact_mod_cast hxpos) (by exact_mod_cast hx.le))
  have hlo' : (h : ℝ) * X.primeCounting ≤
      logWindowPrimeSum c X + (M : ℝ) * h + (h : ℝ) ^ 2 := by
    exact_mod_cast hlo
  have hhi' : (logWindowPrimeSum c X : ℝ) ≤ (H : ℝ) * X.primeCounting + (H : ℝ) ^ 2 := by
    exact_mod_cast hhi
  have hbor : (M : ℝ) * h + (h : ℝ) ^ 2 ≤ (X / L ^ 2 + 1) * (c * L) + (c * L) ^ 2 :=
    add_le_add (mul_le_mul hM hh (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) hh 2)
  have hπ0 : (0 : ℝ) ≤ X.primeCounting := by positivity
  have hupper : (logWindowPrimeSum c X : ℝ) - c * L * X.primeCounting ≤ (c * L) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hH hπ0, pow_le_pow_left₀ (by positivity) hH 2]
  have hlow : c * L * X.primeCounting - logWindowPrimeSum c X ≤
      (c * L) ^ 2 + (X / L ^ 2 + 1) * (c * L) + (2 * c * log L + 1) * X.primeCounting := by
    linarith [mul_le_mul_of_nonneg_right herr hπ0]
  have hnonneg : 0 ≤ 2 * c * log L + 1 := by positivity
  have habs : |(logWindowPrimeSum c X : ℝ) - c * L * X.primeCounting| ≤
      (c * L) ^ 2 + (X / L ^ 2 + 1) * (c * L) + (2 * c * log L + 1) * X.primeCounting := by
    refine abs_le.mpr ⟨by linarith, ?_⟩
    exact hupper.trans (by
      linarith [mul_nonneg (by positivity : 0 ≤ X / L ^ 2 + 1) (mul_nonneg hc hLpos.le),
        mul_nonneg hnonneg hπ0])
  rw [abs_div, abs_of_pos hX]
  calc
    _ ≤ ((c * L) ^ 2 + (X / L ^ 2 + 1) * (c * L) +
          (2 * c * log L + 1) * (K * X / L)) / X :=
      div_le_div_of_nonneg_right (habs.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hπ hnonneg))) hX.le
    _ = _ := by
      change _ = c ^ 2 * (L ^ 2 / X) + c * (1 / L) + c * (L / X) +
        K * (2 * c * (log L / L) + 1 / L)
      field_simp [hLpos.ne', hX.ne']
      ring

/-- At every integer cutoff the total differs from `c log X · π(X)` by `o(X)`. -/
theorem tendsto_logWindowPrimeSum_sub {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun X : ℕ => ((logWindowPrimeSum c X : ℝ) -
      c * log X * X.primeCounting) / X) atTop (𝓝 0) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop := tendsto_log_atTop.comp hcast
  have hinv : Tendsto (fun X : ℕ => 1 / log X) atTop (𝓝 0) := by
    exact hlog.inv_tendsto_atTop.congr fun X => (one_div _).symm
  have h₁ : Tendsto (fun X : ℕ => log X / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
  have h₂ : Tendsto (fun X : ℕ => log X ^ 2 / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hcast
  have h₃ : Tendsto (fun X : ℕ => log (log X) / log X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
  let K := log 4 + 1
  apply squeeze_zero_norm' (a := fun X : ℕ =>
    c ^ 2 * (log X ^ 2 / X) + c * (1 / log X) + c * (log X / X) +
    K * (2 * c * (log (log X) / log X) + 1 / log X))
  · filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le one_pos),
      hlog.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with X hp hL hX
    rw [Real.norm_eq_abs]
    exact logWindowPrimeSum_error_bound hc (by exact_mod_cast hX) hL (by simpa [K] using hp)
  · have hshort := (h₂.const_mul (c ^ 2)).add (hinv.const_mul c)
    have hwidth := ((h₃.const_mul (2 * c)).add hinv).const_mul K
    simpa only [mul_zero, add_zero] using (hshort.add (h₁.const_mul c)).add hwidth

/-- Measured in units of `π(X) log X`, the mean-window total tends to the coefficient `c`. -/
theorem tendsto_logWindowPrimeSum_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun X : ℕ => (logWindowPrimeSum c X : ℝ) /
      ((X.primeCounting : ℝ) * log X)) atTop (𝓝 c) := by
  let k := log 2 / 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hshift : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun X : ℕ => log ((X : ℝ) + 1) / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_logWindowPrimeSum_sub hc)) (ε * k) (by positivity),
    hsmall.eventually_lt_const hk, eventually_gt_atTop (1 : ℕ)] with X he hs hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos := zero_lt_one.trans hX'
  have hπ := (div_le_iff₀ (log_pos hX')).mp (Chebyshev.pi_ge X)
  have hkX : k * X ≤ (X.primeCounting : ℝ) * log X := by
    dsimp [k] at hs ⊢
    linarith [(div_lt_iff₀ hXpos).mp hs]
  have hπpos := (mul_pos hk hXpos).trans_le hkX
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hXpos, div_lt_iff₀ hXpos] at he
  rw [Real.dist_eq, show (logWindowPrimeSum c X : ℝ) / (X.primeCounting * log X) - c =
      ((logWindowPrimeSum c X : ℝ) - c * log X * X.primeCounting) /
        (X.primeCounting * log X) by
          apply (eq_div_iff hπpos.ne').2
          rw [sub_mul, div_mul_cancel₀ _ hπpos.ne']
          ring,
    abs_div, abs_of_pos hπpos, div_lt_iff₀ hπpos]
  exact he.trans_le (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hkX hε.le)

end ErdosSwarm.Erdos5
