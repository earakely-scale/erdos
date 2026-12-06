import ErdosSwarm.Erdos955AliquotRatio
import ErdosSwarm.Erdos955SmallOutputs

/-!
# Aliquot sums in moving real intervals

On each residue class modulo `Y!`, the gcd approximation to `s(n)/n`
is constant. Where this slope is bounded below, a short interval of outputs
restricts the inputs in that class to a short arithmetic progression.
The small-output and gcd-error estimates control the discarded inputs.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Restricting to a periodic set of inputs with the same period multiplies
the spacing bound by the density of that set. -/
theorem card_periodic_slope_window_le_on {M : ℕ} (hM : 0 < M) {a : ℕ → ℝ}
    (ha : Function.Periodic a M) (P : ℕ → Prop) (hP : Function.Periodic P M)
    {d : ℝ} (hd : {n | P n}.HasDensity d) (S : Finset ℕ) (t : ℝ) {w c : ℝ}
    (hw : 0 ≤ w) (hc : 0 < c) :
    ((S.filter fun n => P n ∧ c ≤ a n ∧ |a n * n - t| ≤ w).card : ℝ) ≤
      d * (2 * w / c + M) := by
  let hits := S.filter fun n => P n ∧ c ≤ a n ∧ |a n * n - t| ≤ w
  let row (r : ℕ) := hits.filter fun n => n % M = r
  let W := 2 * w / c
  have hMr : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hrow (r : ℕ) : ((row r).card : ℝ) ≤ W / M + 1 := by
    rcases (row r).eq_empty_or_nonempty with he | hs
    · simp only [he, card_empty, Nat.cast_zero]
      positivity
    let b := (row r).min' hs
    have hb : b ∈ row r := min'_mem _ _
    have row_spec (n : ℕ) (hn : n ∈ row r) :
        n % M = r ∧ c ≤ a r ∧ |a r * n - t| ≤ w := by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
      have heq : a r = a n := h₂ ▸ ha.map_mod_nat n
      exact ⟨h₂, heq.symm ▸ (mem_filter.mp h₁).2.2⟩
    have hsub : row r ⊆ (range (⌊W / M⌋₊ + 1)).image (fun q => b + M * q) := by
      intro n hn
      have hbn : b ≤ n := min'_le _ _ hn
      obtain ⟨hbr, hca, hbwin⟩ := row_spec b hb
      obtain ⟨hnr, _, hnwin⟩ := row_spec n hn
      have hmod : b ≡ n [MOD M] := hbr.trans hnr.symm
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hbn).mp hmod
      have hlength : (n : ℝ) - b ≤ W := by
        apply (le_div_iff₀ hc).mpr
        calc
          _ ≤ ((n : ℝ) - b) * a r := mul_le_mul_of_nonneg_left hca
            (sub_nonneg.mpr (Nat.cast_le.mpr hbn))
          _ ≤ 2 * w := by linarith only [(abs_le.mp hbwin).1, (abs_le.mp hnwin).2]
      have hqle : (q : ℝ) ≤ W / M := by
        apply (le_div_iff₀ hMr).mpr
        rwa [mul_comm, ← Nat.cast_mul, ← hq, Nat.cast_sub hbn]
      exact mem_image.mpr ⟨q, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqle)),
        by omega⟩
    have hcount : (row r).card ≤ ⌊W / M⌋₊ + 1 := (card_le_card hsub).trans
      (card_image_le.trans (card_range _).le)
    exact (Nat.cast_le.mpr hcount).trans (by
      push_cast
      exact add_le_add_left (Nat.floor_le (div_nonneg hW hMr.le)) _)
  let classes := (range M).filter P
  have hmaps : Set.MapsTo (· % M) (↑hits) (↑classes) := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hM),
      (hP.map_mod_nat n).symm ▸ (mem_filter.mp hn).2.1⟩
  have hmean : (classes.card : ℝ) / M = d := by
    simpa only [classes, ← Nat.count_eq_card_filter_range] using
      tendsto_nhds_unique (ErdosSwarm.Erdos929.hasDensity_of_periodic hM hP) hd
  calc
    (hits.card : ℝ) = ∑ r ∈ classes, ((row r).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _r ∈ classes, (W / M + 1) := sum_le_sum fun r _ => hrow r
    _ = d * (W + M) := by
      rw [sum_const, nsmul_eq_mul, ← hmean]
      field_simp

/-- For a slope of positive period `M`, the inputs of slope at least `c`
whose products land in a closed interval of radius `w` number at most
`2*w/c + M`. Each occupied residue contributes at most one rounding error. -/
theorem card_periodic_slope_window_le {M : ℕ} (hM : 0 < M) {a : ℕ → ℝ}
    (ha : Function.Periodic a M) (S : Finset ℕ) (t : ℝ) {w c : ℝ}
    (hw : 0 ≤ w) (hc : 0 < c) :
    ((S.filter fun n => c ≤ a n ∧ |a n * n - t| ≤ w).card : ℝ) ≤ 2 * w / c + M := by
  simpa only [true_and, one_mul] using card_periodic_slope_window_le_on hM ha
    (fun _ => True) (fun _ => rfl) (Set.HasDensity.univ : (Set.univ : Set ℕ).HasDensity 1)
    S t hw hc

/-- A finite bound for the closed output interval `[t-w,t+w]`. The terms
count small outputs, gcd approximation errors, and inputs on the remaining
residue classes, respectively. -/
theorem card_aliquot_output_window_le (X : ℕ) {D Y : ℕ} (hD : 0 < D) (hY : 0 < Y)
    (t : ℝ) {w η c : ℝ} (hw : 0 ≤ w) (hη : 0 < η) (hc : 0 < c)
    (hgap : c + η ≤ 1 / (D : ℝ)) :
    (((Ioc 0 X).filter fun n => |(s n : ℝ) - t| ≤ w).card : ℝ) ≤
      ((Ioc 0 X).filter fun n => D * s n ≤ X).card + (X : ℝ) / ((Y : ℝ) * η) +
        2 * (w + η * X) / c + Y.factorial := by
  let M := Y.factorial
  let a (n : ℕ) := aliquotRatio (M.gcd n)
  let small := (Ioc 0 X).filter fun n => D * s n ≤ X
  let bad := (Ioc 0 X).filter fun n => η ≤ aliquotRatio n - a n
  let model := (Ioc 0 X).filter fun n => c ≤ a n ∧ |a n * n - t| ≤ w + η * X
  have hbad : (bad.card : ℝ) ≤ X / ((Y : ℝ) * η) :=
    card_aliquotRatio_sub_gcd_ge_le X hY (fun _ hd hdY => Nat.dvd_factorial hd hdY) hη
  have hper : Function.Periodic a M := fun n => by simp [a]
  have hmodel : (model.card : ℝ) ≤ 2 * (w + η * X) / c + M :=
    card_periodic_slope_window_le (Nat.factorial_pos Y) hper _ t (by positivity) hc
  have hcover : (Ioc 0 X).filter (fun n => |(s n : ℝ) - t| ≤ w) ⊆ small ∪ bad ∪ model := by
    intro n hn
    obtain ⟨hnI, hwin⟩ := mem_filter.mp hn
    by_cases hsmall : D * s n ≤ X
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hsmall⟩))
    by_cases herror : η ≤ aliquotRatio n - a n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnI, herror⟩))
    apply mem_union_right
    apply mem_filter.mpr
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hnI
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hratio : 1 / (D : ℝ) ≤ aliquotRatio n := by
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr hD) hnr).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast hnX.trans (lt_of_not_ge hsmall).le
    have hprod : aliquotRatio n * n = s n :=
      div_mul_cancel₀ _ hnr.ne'
    have habove : a n * n ≤ s n := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right (aliquotRatio_gcd_le M hn0) hnr.le
    have herr : (s n : ℝ) - a n * n ≤ η * X := calc
      _ = (aliquotRatio n - a n) * n := by rw [sub_mul, hprod]
      _ ≤ η * X := mul_le_mul (lt_of_not_ge herror).le (Nat.cast_le.mpr hnX) hnr.le hη.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hwin
    refine ⟨hnI, by linarith only [hgap, hratio, lt_of_not_ge herror], abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hlo, herr]
    · linarith only [hhi, habove, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) X)]
  have hcard := (card_le_card hcover).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  calc
    _ ≤ (small.card : ℝ) + bad.card + model.card := by exact_mod_cast hcard
    _ ≤ _ := by linarith only [hbad, hmodel]

/-- Given any tolerance for the fraction of positive inputs up to `X`,
one relative radius works for every real output center at all large cutoffs. -/
theorem exists_radius_card_aliquot_output_window_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (((Ioc 0 X).filter fun n => |(s n : ℝ) - t| ≤ δ * X).card : ℝ) < ε * X := by
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := exists_multiplier_card_aliquot_outside_le he
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let c := (1 / (D : ℝ)) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := min c (e * c / 4)
  have hδ : 0 < δ := lt_min hc (by positivity)
  have hgap : c + δ ≤ 1 / (D : ℝ) := calc
    c + δ ≤ c + c := add_le_add_right (min_le_left _ _) _
    _ = 1 / (D : ℝ) := by dsimp [c]; ring
  have hwidth : 4 * δ / c ≤ e := by
    apply (div_le_iff₀ hc).mpr
    linarith only [min_le_right c (e * c / 4)]
  obtain ⟨Y, hY⟩ := exists_nat_gt (1 / (e * δ))
  have hYr : 0 < (Y : ℝ) := (one_div_pos.mpr (mul_pos he hδ)).trans hY
  have hcoef : 1 / ((Y : ℝ) * δ) ≤ e := by
    apply (div_le_iff₀ (mul_pos hYr hδ)).mpr
    nlinarith only [(div_lt_iff₀ (mul_pos he hδ)).mp hY]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hout, tendsto_natCast_atTop_atTop.eventually_gt_atTop ((Y.factorial : ℝ) / e)]
    with X houtX hlarge
  intro t
  have hsmall : (((Ioc 0 X).filter fun n => D * s n ≤ X).card : ℝ) ≤ e * X :=
    (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun _ _ h => Or.inl h))).trans houtX
  have hbad : (X : ℝ) / ((Y : ℝ) * δ) ≤ e * X := calc
    _ = (1 / ((Y : ℝ) * δ)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X)
  have hlength : 2 * (δ * X + δ * X) / c ≤ e * X := calc
    _ = (4 * δ / c) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hwidth (Nat.cast_nonneg X)
  have hround := (div_lt_iff₀ he).mp hlarge
  have hbound := card_aliquot_output_window_le X hD (Nat.cast_pos.mp hYr) t
    (mul_nonneg hδ.le (Nat.cast_nonneg X)) hδ hc hgap
  dsimp only [e] at hsmall hbad hlength hround
  linarith only [hbound, hsmall, hbad, hlength, hround]

/-- Intervals of radius `o(X)` catch a vanishing fraction of positive inputs
up to `X`, for an arbitrary sequence of centers. -/
theorem tendsto_card_aliquot_output_window_div (t w : ℕ → ℝ)
    (hw : Tendsto (fun X : ℕ => w X / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ =>
      (((Ioc 0 X).filter fun n => |(s n : ℝ) - t X| ≤ w X).card : ℝ) / X) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_radius_card_aliquot_output_window_lt hε
  filter_upwards [hbound, hw.eventually_lt_const hδ, eventually_gt_atTop (0 : ℕ)]
    with X hboundX hwX hX
  have hXr : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hle := ((div_lt_iff₀ hXr).mp hwX).le
  apply (div_lt_iff₀ hXr).mpr
  exact (Nat.cast_le.mpr (card_le_card (monotone_filter_right _
    (fun _ _ hn => le_trans hn hle)))).trans_lt (hboundX (t X))

end ErdosSwarm.Erdos955
