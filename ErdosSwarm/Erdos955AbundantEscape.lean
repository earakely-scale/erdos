import ErdosSwarm.Erdos955AliquotGrowthRuns
import ErdosSwarm.Erdos955OrbitVisits

/-!
# Escape above a prescribed scale from abundant aliquot starts

At a fixed positive time `k`, an abundant start whose iterate is at most
`C * n`, with `C ≤ c ^ k`, either has initial ratio in `(1, c]` or fails
the finite power growth test at ratio `c`. The latter failure among starts
of ratio greater than `c` has density zero. As `c` decreases to one the
upper density of the ratio interval tends to zero.

For a scale `g k` eventually bounded by every such exponential `c ^ k`,
take the upper density over starts at each fixed time `k`, then let `k`
tend to infinity. In particular, for each fixed `C` the abundant starts
whose entire orbit satisfies the bound `s^[j] n ≤ C * n` have density zero.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)
open scoped symmDiff Topology

/-- Strictly abundant starts whose iterate at time `k` is at most `C` times the start. -/
def aliquotEscapeExceptions (k : ℕ) (C : ℝ) : Set ℕ :=
  {n | n < s n ∧ (s^[k] n : ℝ) ≤ C * n}

private theorem upperDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    A.upperDensity ≤ B.upperDensity :=
  limsup_le_limsup (.of_forall (partialDensity_mono_nat h))
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
    (isBoundedUnder_of ⟨1, B.partialDensity_le_one Set.univ⟩)

/-- For any positive time, the upper density of abundant starts below the
endpoint scale is bounded by the upper density of the one-sided ratio interval. -/
theorem upperDensity_aliquotEscapeExceptions_le {k : ℕ} (hk : 0 < k)
    {C c : ℝ} (hc : 1 < c) (hC : C ≤ c ^ k) :
    (aliquotEscapeExceptions k C).upperDensity ≤
      {n : ℕ | 1 < aliquotRatio n ∧ aliquotRatio n ≤ c}.upperDensity := by
  let F := {n : ℕ | c * (n : ℝ) < s n}
  let D := F ∆ aliquotPowerGrowthSet k c
  have hD : D.upperDensity = 0 :=
    (hasDensity_zero_aliquotGrowth_symmDiff hk (zero_le_one.trans hc.le)).2.limsup_eq
  have hcover : aliquotEscapeExceptions k C ⊆
      {n : ℕ | 1 < aliquotRatio n ∧ aliquotRatio n ≤ c} ∪ D := by
    rintro n ⟨ha, hslow⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst n
      simp [show s 0 = 0 by decide] at ha
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rcases le_or_gt (aliquotRatio n) c with hle | hgt
    · exact Or.inl ⟨(one_lt_div hnR).mpr (Nat.cast_lt.mpr ha), hle⟩
    · refine Or.inr (Or.inl ⟨(lt_div_iff₀ hnR).mp hgt, fun hpow => ?_⟩)
      exact (hpow k hk le_rfl).not_ge
        (hslow.trans (mul_le_mul_of_nonneg_right hC hnR.le))
  simpa only [hD, add_zero] using upperDensity_le_add_of_subset_union hcover

/-- If the endpoint scale is eventually bounded by every exponential of base
greater than one, the upper densities of the exception sets tend to zero. -/
theorem tendsto_upperDensity_aliquotEscapeExceptions (g : ℕ → ℝ)
    (hg : ∀ c > (1 : ℝ), ∀ᶠ k : ℕ in atTop, g k ≤ c ^ k) :
    Tendsto (fun k => (aliquotEscapeExceptions k (g k)).upperDensity) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le ?_, ?_⟩
  · let A := aliquotEscapeExceptions k (g k)
    have hnonneg (X : ℕ) : 0 ≤ A.partialDensity Set.univ X := by positivity
    exact le_limsup_of_frequently_le (Eventually.of_forall hnonneg).frequently
      (isBoundedUnder_of ⟨1, A.partialDensity_le_one Set.univ⟩)
  · intro ε hε
    obtain ⟨η, hη, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt hε
    have hc : 1 < 1 + η := lt_add_of_pos_right _ hη
    have hsub : {n : ℕ | 1 < aliquotRatio n ∧ aliquotRatio n ≤ 1 + η} ⊆
        {n : ℕ | |aliquotRatio n - 1| ≤ η} := by
      rintro n ⟨hlo, hhi⟩
      change |aliquotRatio n - 1| ≤ η
      rw [abs_of_nonneg (sub_nonneg.mpr hlo.le)]
      linarith only [hhi]
    filter_upwards [eventually_gt_atTop (0 : ℕ), hg _ hc] with k hk hscale
    exact ((upperDensity_aliquotEscapeExceptions_le hk hc hscale).trans
      (upperDensity_mono hsub)).trans_lt (hwindow 1)

/-- For each fixed multiplier, the abundant starts whose entire forward
orbit is at most that multiplier times the start have natural density zero. -/
theorem hasDensity_zero_abundant_bounded_aliquot_orbit (C : ℝ) :
    {n : ℕ | n < s n ∧ ∀ j : ℕ, (s^[j] n : ℝ) ≤ C * n}.HasDensity 0 := by
  let A := {n : ℕ | n < s n ∧ ∀ j : ℕ, (s^[j] n : ℝ) ≤ C * n}
  have hlim := tendsto_upperDensity_aliquotEscapeExceptions (fun _ => C)
    fun _ hc => (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop C
  have htop : A.upperDensity ≤ 0 :=
    ge_of_tendsto' hlim fun k =>
      upperDensity_mono (B := aliquotEscapeExceptions k C) fun n (hn : n ∈ A) =>
        ⟨hn.1, hn.2 k⟩
  exact tendsto_of_le_liminf_of_limsup_le (A.lowerDensity_nonneg _) htop
    (isBoundedUnder_of ⟨1, A.partialDensity_le_one Set.univ⟩)
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)

end ErdosSwarm.Erdos955
