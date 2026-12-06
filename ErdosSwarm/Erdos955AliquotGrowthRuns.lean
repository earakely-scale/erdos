import ErdosSwarm.Erdos955AliquotGrowth
import ErdosSwarm.Erdos955AliquotRatioDistribution

/-!
# Natural densities of finite runs of aliquot growth

For a fixed positive number of steps and a real factor `c ≥ 0`, the inputs
whose first step exceeds `c * n` have the same natural density as the inputs
whose every step exceeds `c` times the preceding iterate. The same density
counts inputs whose successive iterates exceed `c ^ j * n` at every positive
time `j` through the horizon.

A first-step success followed by a failed step requires either an initial
ratio close to `c` or a drop in the ratio somewhere along the finite orbit.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)
open scoped symmDiff

/-- Each of the first `k` steps exceeds `c` times the preceding iterate. -/
def aliquotStepGrowthSet (k : ℕ) (c : ℝ) : Set ℕ :=
  {n | ∀ j < k, c * (s^[j] n : ℕ) < (s^[j + 1] n : ℝ)}

/-- Each positive iterate through time `k` exceeds `c ^ j` times the starting value. -/
def aliquotPowerGrowthSet (k : ℕ) (c : ℝ) : Set ℕ :=
  {n | ∀ j, 0 < j → j ≤ k → c ^ j * (n : ℝ) < (s^[j] n : ℝ)}

private theorem lt_aliquotRatio_iff {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    c < aliquotRatio n ↔ c * (n : ℝ) < s n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [aliquotRatio, show s 0 = 0 by decide, hc.not_gt]
  · exact lt_div_iff₀ (Nat.cast_pos.mpr hn)

private theorem stepGrowth_subset_powerGrowth {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    aliquotStepGrowthSet k c ⊆ aliquotPowerGrowthSet k c := by
  intro n hstep j
  induction j with
  | zero => simp
  | succ j ih =>
    intro _ hj
    have hprev : c ^ j * (n : ℝ) ≤ (s^[j] n : ℝ) := by
      rcases j.eq_zero_or_pos with rfl | hjpos
      · simp
      · exact (ih hjpos (Nat.le_of_succ_le hj)).le
    calc
      c ^ (j + 1) * (n : ℝ) = c * (c ^ j * n) := by ring
      _ ≤ c * (s^[j] n : ℕ) := mul_le_mul_of_nonneg_left hprev hc
      _ < _ := hstep j hj

private theorem powerGrowth_subset_first {k : ℕ} (hk : 0 < k) (c : ℝ) :
    aliquotPowerGrowthSet k c ⊆ {n : ℕ | c * (n : ℝ) < s n} := by
  intro n hn
  simpa using hn 1 Nat.one_pos hk

private theorem hasDensity_zero_first_diff_stepGrowth (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ({n : ℕ | c * (n : ℝ) < s n} \ aliquotStepGrowthSet k c).HasDensity 0 := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨η, hη, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt (half_pos hδ)
  let W := {n : ℕ | |aliquotRatio n - c| ≤ η}
  have hw : ∀ᶠ X : ℕ in atTop, W.partialDensity Set.univ X < δ / 2 :=
    eventually_lt_of_limsup_lt (hwindow c)
      (isBoundedUnder_of ⟨1, W.partialDensity_le_one Set.univ⟩)
  have hcover : {n : ℕ | c * (n : ℝ) < s n} \ aliquotStepGrowthSet k c ⊆
      W ∪ aliquotRatioDropSet k η := by
    rintro n ⟨hfirst, hfail⟩
    have hr := (lt_aliquotRatio_iff hc n).mpr hfirst
    by_cases hnear : n ∈ W
    · exact Or.inl hnear
    right
    have hgap : c + η < aliquotRatio n := by
      change ¬ |aliquotRatio n - c| ≤ η at hnear
      rw [abs_of_pos (sub_pos.mpr hr)] at hnear
      linarith only [lt_of_not_ge hnear]
    change ¬ ∀ j < k, c * (s^[j] n : ℕ) < (s^[j + 1] n : ℝ) at hfail
    push Not at hfail
    obtain ⟨j, hj, hstep⟩ := hfail
    rw [Function.iterate_succ_apply'] at hstep
    have hratio : aliquotRatio (s^[j] n) ≤ c :=
      le_of_not_gt fun h => hstep.not_gt ((lt_aliquotRatio_iff hc _).mp h)
    exact ⟨j, hj.le, by linarith only [hratio, hgap]⟩
  filter_upwards [hw, (hasDensity_zero_aliquotRatioDropSet k hη).eventually_lt_const
    (half_pos hδ)] with X hwX hdropX
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt (by linarith)

/-- For a positive horizon, the first-step, successive-step and power tests
agree outside a set of natural density zero. -/
theorem hasDensity_zero_aliquotGrowth_symmDiff {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    ({n : ℕ | c * (n : ℝ) < s n} ∆ aliquotStepGrowthSet k c).HasDensity 0 ∧
    ({n : ℕ | c * (n : ℝ) < s n} ∆ aliquotPowerGrowthSet k c).HasDensity 0 := by
  have hsp := stepGrowth_subset_powerGrowth (k := k) hc
  have hpf := powerGrowth_subset_first hk c
  rw [symmDiff_of_ge (hsp.trans hpf), symmDiff_of_ge hpf]
  have hs := hasDensity_zero_first_diff_stepGrowth k hc
  exact ⟨hs, tendsto_const_nhds.squeeze hs (fun X => by positivity)
    (partialDensity_mono_nat (Set.sdiff_subset_sdiff_right hsp))⟩

private theorem hasDensity_compl_nat {A : Set ℕ} {d : ℝ} (h : A.HasDensity d) :
    Aᶜ.HasDensity (1 - d) := by
  classical
  refine (Set.HasDensity.univ_nat_hasDensity_one.sub h).congr fun X => ?_
  apply sub_eq_iff_eq_add.mpr
  simp only [partialDensity_eq_filter, Set.mem_univ, Finset.filter_true,
    Set.mem_compl_iff, ← add_div, ← Nat.cast_add]
  rw [add_comm, Finset.card_filter_add_card_filter_not]

private theorem hasDensity_firstGrowth_of_sublevel {c d : ℝ} (hc : 0 ≤ c)
    (hd : {n : ℕ | aliquotRatio n ≤ c}.HasDensity d) :
    {n : ℕ | c * (n : ℝ) < s n}.HasDensity (1 - d) := by
  convert hasDensity_compl_nat hd using 1
  ext n
  simp [← lt_aliquotRatio_iff hc n]

/-- The upper tail of the initial ratio gives the natural density of each of
the two finite growth sets. -/
theorem hasDensity_aliquotGrowth_of_sublevel {k : ℕ} (hk : 0 < k) {c d : ℝ} (hc : 0 ≤ c)
    (hd : {n : ℕ | aliquotRatio n ≤ c}.HasDensity d) :
    (aliquotStepGrowthSet k c).HasDensity (1 - d) ∧
    (aliquotPowerGrowthSet k c).HasDensity (1 - d) := by
  have hfirst := hasDensity_firstGrowth_of_sublevel hc hd
  obtain ⟨hs, hp⟩ := hasDensity_zero_aliquotGrowth_symmDiff hk hc
  have transfer {G : Set ℕ}
      (h : ({n : ℕ | c * (n : ℝ) < s n} ∆ G).HasDensity 0) : G.HasDensity (1 - d) := by
    apply hasDensity_of_agree_off hfirst h
    intro n hn
    exact ⟨fun hg => by_contra fun hf => hn (Or.inr ⟨hg, hf⟩),
      fun hf => by_contra fun hg => hn (Or.inl ⟨hf, hg⟩)⟩
  exact ⟨transfer hs, transfer hp⟩

/-- One continuous ratio distribution gives the density for all factors
`c ≥ 0` and all fixed positive horizons. -/
theorem exists_continuous_aliquotGrowth_distribution :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ t, {n : ℕ | aliquotRatio n ≤ t}.HasDensity (F t)) ∧
      ∀ k : ℕ, 0 < k → ∀ c : ℝ, 0 ≤ c →
        (aliquotStepGrowthSet k c).HasDensity (1 - F c) ∧
        (aliquotPowerGrowthSet k c).HasDensity (1 - F c) := by
  obtain ⟨F, hc, hF⟩ := exists_continuous_aliquotRatio_distribution
  exact ⟨F, hc, hF, fun _ hk c hpos => hasDensity_aliquotGrowth_of_sublevel hk hpos (hF c)⟩

/-- The density of `k` successive strict increases is the density of the
abundant numbers for every positive `k`. -/
theorem hasDensity_strictly_increasing_aliquot_iterates {k : ℕ} (hk : 0 < k) :
    {n : ℕ | ∀ j < k, s^[j] n < s^[j + 1] n}.HasDensity
      {n : ℕ | n < s n}.upperDensity := by
  obtain ⟨F, _, hF⟩ := exists_continuous_aliquotRatio_distribution
  have hab : {n : ℕ | n < s n}.HasDensity (1 - F 1) := by
    simpa only [one_mul, Nat.cast_lt] using hasDensity_firstGrowth_of_sublevel zero_le_one (hF 1)
  rw [show {n : ℕ | n < s n}.upperDensity = 1 - F 1 from hab.limsup_eq]
  simpa only [aliquotStepGrowthSet, one_mul, Nat.cast_lt] using
    (hasDensity_aliquotGrowth_of_sublevel hk zero_le_one (hF 1)).1

end ErdosSwarm.Erdos955
