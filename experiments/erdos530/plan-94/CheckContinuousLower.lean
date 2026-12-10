import ErdosSwarm

/-! Root-import checks for brief G5, inequality (6) for finite weighted atoms, derived from
the integer rows by rounding the center and all atoms with one common phase. -/

open Finset
open ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (isoR)

-- The exact Plan.lean statement.
example (_hg : RoundedLower) : ContinuousLower := continuous_lower _hg

-- The conclusion written out, with both signs of the isometry.
example (hg : RoundedLower) {n : ℕ} (hn : 320 ≤ n) (h4 : 4 ∣ n) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 320)) (neg : Bool) (t : ℝ) (S : Finset ℕ)
    (z mass : ℕ → ℝ) (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 320))
    (hm : ∀ j ∈ S, 0 ≤ mass j) :
    2 * (∑ j ∈ S, mass j) - (n : ℝ) / 320 + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * (W (z j - y) + V (z j - y) *
          (endpoint ((n : ℝ) / 320) y - endpoint ((n : ℝ) / 320) (isoR neg t (z j)))) :=
  continuous_lower hg n hn h4 y hy neg t S z mass hz hm

-- A center at the left endpoint, a reflection, and two coincident unit atoms at the right
-- endpoint, at the smallest radius `R = 1`.
example (hg : RoundedLower) (t : ℝ) :
    2 * 2 - 1 + beta ≤ 4 * W 0 + 2 * score 1 0 1 (isoR true t 1) := by
  have h := continuous_lower hg 320 le_rfl (by norm_num) 0 ⟨le_rfl, by norm_num⟩ true t
    {0, 1} (fun _ => 1) (fun _ => 1) (fun _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ => zero_le_one)
  norm_num [Finset.sum_pair] at h
  linarith

-- The two kernels interpolate linearly on mesh cells and meet the integer kernels at nodes.
example (k : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    W ((k + δ) / 320) = (1 - δ) * W (k / 320) + δ * W ((k + 1) / 320) := W_cell k δ h0 h1
example (k : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    V ((k + δ) / 320) = (1 - δ) * V (k / 320) + δ * V ((k + 1) / 320) := V_cell k δ h0 h1
example (d : ℤ) : W ((d : ℝ) / 320) = 320 * kg d.natAbs := W_int d
example (d : ℤ) : V ((d : ℝ) / 320) = 320 * bg d.natAbs := V_int d

-- The endpoint weight is symmetric, and on the two mesh cells right of `u` it is below
-- the envelope at `u`.
example (R x : ℝ) : endpoint R (R - x) = endpoint R x := endpoint_symm R x
example (n : ℕ) (u : ℤ) {x : ℝ} (h1 : (u : ℝ) ≤ 320 * x) (h2 : 320 * x ≤ u + 2) :
    endpoint ((n : ℝ) / 320) x ≤ (envelope n u : ℝ) / 82 ^ 2 := endpoint_le_envelope n u h1 h2

/-- info: 'ErdosSwarm.Erdos530Gap94.continuous_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuous_lower

/-- info: 'ErdosSwarm.Erdos530Gap94.continuous_lower_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuous_lower_half
