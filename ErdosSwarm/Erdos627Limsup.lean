import ErdosSwarm.Erdos627Conditional
import ErdosSwarm.Erdos627Limit
import ErdosSwarm.Erdos627Lower

/-!
# The limsup in Erdős problem 627

Let `f(n)` be the maximum of `χ(G)/ω(G)` over graphs on `n` vertices. The limsup of
`f(n)/(n/log₂² n)` equals `σ²`, where `σ` is the infimum of the nonnegative slopes
for which `log₂ R(a+1,b+1) ≤ c √(ab) + D` uniformly in `a, b` for some `D`.
The known bounds on `f` give `1/2 ≤ σ ≤ 2`. Existence of the limit remains open.
-/

namespace ErdosSwarm.Erdos627

open Filter Real SimpleGraph
open _root_.Erdos627 (maxChromaticCliqueRatio)
open scoped Topology

/-- The slopes admitting a single additive constant for all off-diagonal Ramsey numbers. -/
def ramseySlopes : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∃ D : ℝ, ∀ a b : ℕ,
    logb 2 (classicalRamsey (a + 1) (b + 1) : ℝ) ≤ c * √((a : ℝ) * b) + D}

/-- The infimum of the admissible uniform Ramsey slopes. -/
noncomputable def ramseySlope : ℝ := sInf ramseySlopes

private theorem ramseySlopes_isUpperSet : IsUpperSet ramseySlopes := by
  rintro c d hcd ⟨hc, D, hD⟩
  exact ⟨hc.trans hcd, D, fun a b => (hD a b).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hcd (sqrt_nonneg _)) D)⟩

private theorem mem_ramseySlopes_of_two_lt {d : ℝ} (hd : 2 < d) : d ∈ ramseySlopes := by
  refine ⟨(by norm_num : (0 : ℝ) ≤ 2).trans hd.le,
    (eventually_upper_iff_uniform_ramsey_slopes (c := 2) (by norm_num)).mp ?_ d hd⟩
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using upper

private theorem ramseySlopes_nonempty : ramseySlopes.Nonempty :=
  ⟨3, mem_ramseySlopes_of_two_lt (by norm_num)⟩

private theorem ramseySlopes_bddBelow : BddBelow ramseySlopes := ⟨0, fun _ hc => hc.1⟩

theorem ramseySlope_nonneg : 0 ≤ ramseySlope :=
  le_csInf ramseySlopes_nonempty fun _ hc => hc.1

/-- The infimum is at most `c` exactly when every slope strictly above `c` is admissible. -/
theorem ramseySlope_le_iff {c : ℝ} :
    ramseySlope ≤ c ↔ ∀ d > c, d ∈ ramseySlopes := by
  constructor
  · intro h d hd
    obtain ⟨a, ha, had⟩ := exists_lt_of_csInf_lt ramseySlopes_nonempty (h.trans_lt hd)
    exact ramseySlopes_isUpperSet had.le ha
  · intro h
    exact le_of_forall_gt_imp_ge_of_dense fun d hd => csInf_le ramseySlopes_bddBelow (h d hd)

local notation "ratio" =>
  (fun n : ℕ => maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2))

private theorem eventually_ratio_le_iff {C : ℝ} :
    (∀ᶠ n in atTop, ratio n ≤ C) ↔
    ∀ᶠ n : ℕ in atTop, maxChromaticCliqueRatio n ≤ C * ((n : ℝ) / logb 2 n ^ 2) :=
  eventually_congr (eventually_pos_div_logb_sq.mono fun _ hn => div_le_iff₀ hn)

private theorem eventually_ratio_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 / 4 - ε ≤ ratio n := by
  filter_upwards [lower ε hε, eventually_pos_div_logb_sq] with n hl hn
  exact (le_div_iff₀ hn).mpr hl

private theorem ratio_bounded : IsBoundedUnder (· ≤ ·) atTop ratio :=
  isBoundedUnder_of_eventually_le (eventually_ratio_le_iff.mpr (upper 1 one_pos))

private theorem quarter_le_limsup_ratio : 1 / 4 ≤ limsup ratio atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact sub_le_iff_le_add.mp
    (le_limsup_of_frequently_le (eventually_ratio_lower ε hε).frequently ratio_bounded)

private theorem limsup_ratio_le_iff {C : ℝ} :
    limsup ratio atTop ≤ C ↔ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (C + ε) * ((n : ℝ) / logb 2 n ^ 2) := by
  have hcobdd := isCoboundedUnder_le_of_eventually_le atTop (eventually_ratio_lower 1 one_pos)
  rw [limsup_le_iff' hcobdd ratio_bounded]
  constructor
  · intro h ε hε
    exact eventually_ratio_le_iff.mp (h (C + ε) (lt_add_of_pos_right C hε))
  · intro h d hd
    simpa only [add_sub_cancel] using (eventually_ratio_le_iff.mpr (h (d - C) (sub_pos.mpr hd)))

/-- The eventual Ramsey slope criterion characterizes each upper bound on the limsup. -/
theorem limsup_ratio_le_sq_iff {c : ℝ} (hc : 0 ≤ c) :
    limsup ratio atTop ≤ c ^ 2 ↔ ramseySlope ≤ c := by
  rw [limsup_ratio_le_iff, eventually_upper_iff_uniform_ramsey_slopes hc, ramseySlope_le_iff]
  exact ⟨fun h d hd => ⟨hc.trans hd.le, h d hd⟩, fun h d hd => (h d hd).2⟩

/-- The limsup of the normalized chromatic-to-clique ratio equals the squared Ramsey slope. -/
theorem limsup_ratio_eq_ramseySlope_sq : limsup ratio atTop = ramseySlope ^ 2 := by
  refine le_antisymm ((limsup_ratio_le_sq_iff ramseySlope_nonneg).mpr le_rfl) ?_
  have hnonneg : 0 ≤ limsup ratio atTop :=
    (by norm_num : (0 : ℝ) ≤ 1 / 4).trans quarter_le_limsup_ratio
  apply (le_sqrt ramseySlope_nonneg hnonneg).mp
  exact (limsup_ratio_le_sq_iff (sqrt_nonneg _)).mp (sq_sqrt hnonneg).ge

/-- The unconditional bounds on the normalized ratio put the slope in `[1/2, 2]`. -/
theorem ramseySlope_bounds : 1 / 2 ≤ ramseySlope ∧ ramseySlope ≤ 2 := by
  refine ⟨?_, ramseySlope_le_iff.mpr fun _ hd => mem_ramseySlopes_of_two_lt hd⟩
  apply (sq_le_sq₀ (by norm_num) ramseySlope_nonneg).mp
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, ← limsup_ratio_eq_ramseySlope_sq]
  exact quarter_le_limsup_ratio

/-- If the limit in Erdős problem 627 exists, its value is the squared Ramsey slope. -/
theorem eq_ramseySlope_sq_of_tendsto {L : ℝ} (h : Tendsto ratio atTop (𝓝 L)) :
    L = ramseySlope ^ 2 :=
  h.limsup_eq.symm.trans limsup_ratio_eq_ramseySlope_sq

end ErdosSwarm.Erdos627
