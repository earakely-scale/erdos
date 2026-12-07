import ErdosSwarm

/-!
# Density bounds for the unrestricted Erdős #669 counts

For every `k ≥ 2`, with `f_k = Erdos669.maxLinesExactly k` and `F_k = Erdos669.maxLinesAtLeast k`:
`1/(k²(k-1)) ≤ liminf f(n)/n²` and `limsup f(n)/n² ≤ 1/(k(k-1))` for both counts, bounds on any
finite limit, and neither count is `o(n²)`. No limit is assumed to exist. Instances: `k = 4` gives
`[1/48, 1/12]`, and `k = 2, 3` are covered too.
-/

open Filter Topology

/- ### Both liminf/limsup statements, for every `k ≥ 2` -/

example {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / ((k : ℝ) * (k - 1)) :=
  ErdosSwarm.Erdos669.maxLinesExactly_density_bounds hk

example {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / ((k : ℝ) * (k - 1)) :=
  ErdosSwarm.Erdos669.maxLinesAtLeast_density_bounds hk

/- ### A finite limit, if one exists, lies in the interval -/

example {k : ℕ} (hk : 2 ≤ k) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 L)) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ L ∧ L ≤ 1 / ((k : ℝ) * (k - 1)) :=
  ErdosSwarm.Erdos669.maxLinesExactly_limit_mem hk hL

example {k : ℕ} (hk : 2 ≤ k) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 L)) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ L ∧ L ≤ 1 / ((k : ℝ) * (k - 1)) :=
  ErdosSwarm.Erdos669.maxLinesAtLeast_limit_mem hk hL

/- ### Neither count is little-o of `n²` -/

example {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  ErdosSwarm.Erdos669.not_isLittleO_maxLinesExactly hk

example {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  ErdosSwarm.Erdos669.not_isLittleO_maxLinesAtLeast hk

/- ### `k = 4`: the interval `[1/48, 1/12]` -/

example :
    (1 / 48 : ℝ) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 4 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 4 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 12 :=
  ErdosSwarm.Erdos669.maxLinesExactly_four_density_bounds

example :
    (1 / 48 : ℝ) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 4 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 4 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 12 :=
  ErdosSwarm.Erdos669.maxLinesAtLeast_four_density_bounds

/-- `k = 4`: any finite limit of `f_4(n)/n²` lies in `[1/48, 1/12]`. -/
example {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 4 n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 L)) :
    1 / 48 ≤ L ∧ L ≤ 1 / 12 := by
  have h := ErdosSwarm.Erdos669.maxLinesExactly_limit_mem (k := 4) (by norm_num) hL
  norm_num at h ⊢
  exact h

/- ### The small cases `2 ≤ k < 4` are included -/

/-- `k = 2`: `1/4 ≤ liminf F_2(n)/n²` and `limsup F_2(n)/n² ≤ 1/2`. -/
example :
    (1 / 4 : ℝ) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 2 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 2 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 2 := by
  have h := ErdosSwarm.Erdos669.maxLinesAtLeast_density_bounds (k := 2) le_rfl
  norm_num at h ⊢
  exact h

/-- `k = 3`: `1/18 ≤ liminf f_3(n)/n²` and `limsup f_3(n)/n² ≤ 1/6`. -/
example :
    (1 / 18 : ℝ) ≤
        liminf (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 3 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 3 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 6 := by
  have h := ErdosSwarm.Erdos669.maxLinesExactly_density_bounds (k := 3) (by norm_num)
  norm_num at h ⊢
  exact h

#print axioms ErdosSwarm.Erdos669.maxLinesExactly_density_bounds
#print axioms ErdosSwarm.Erdos669.maxLinesAtLeast_density_bounds
#print axioms ErdosSwarm.Erdos669.maxLinesExactly_limit_mem
#print axioms ErdosSwarm.Erdos669.maxLinesAtLeast_limit_mem
#print axioms ErdosSwarm.Erdos669.not_isLittleO_maxLinesExactly
#print axioms ErdosSwarm.Erdos669.not_isLittleO_maxLinesAtLeast
#print axioms ErdosSwarm.Erdos669.maxLinesExactly_four_density_bounds
#print axioms ErdosSwarm.Erdos669.maxLinesAtLeast_four_density_bounds
