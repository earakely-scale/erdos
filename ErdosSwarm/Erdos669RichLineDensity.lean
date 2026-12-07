import ErdosSwarm.Erdos669Monotone
import ErdosSwarm.Erdos669PairBound
import ErdosSwarm.Erdos669ParallelRows

/-!
# Erdős #669: a positive liminf and an upper limsup for both unrestricted counts

Step 2 of #588 thread entry 19822. Write `f_k(n)` and `F_k(n)` for the unrestricted #669 maxima
`Erdos669.maxLinesExactly k n` and `Erdos669.maxLinesAtLeast k n` (no collinearity cap).

The real-analysis part is stated for an arbitrary `F : ℕ → ℕ`:

* `div_sq_le_of_choose_two_mul_le`: the pair bound `C(k,2)·F(n) ≤ C(n,2)` gives
  `F(n)/n² ≤ 1/(k(k-1))` for every `n`.
* `le_liminf_div_sq_of_grid`: a grid bound `a·m² ≤ F(n)` whenever `c·m ≤ n` gives
  `a/c² ≤ liminf F(n)/n²`.
* `rich_line_density_bounds`: with `c = k(k-1)` and `a = k-1` the two bounds are
  `1/(k²(k-1)) ≤ liminf F(n)/n²` and `limsup F(n)/n² ≤ 1/(k(k-1))`.

For the two #669 counts the inputs are the accepted pair bound (`Erdos669PairBound`), the
monotonicity in `n` (`Erdos669Monotone`) and the parallel-row grid
`(k-1)·m² ≤ f_k(k(k-1)m)` (`Erdos669ParallelRows`); `m = ⌊n/(k(k-1))⌋` passes to every `n`.
The exports, for every `k ≥ 2` and with no other hypothesis, are `maxLinesExactly_density_bounds`,
`maxLinesAtLeast_density_bounds`, `maxLinesExactly_limit_mem`, `maxLinesAtLeast_limit_mem`,
`not_isLittleO_maxLinesExactly`, `not_isLittleO_maxLinesAtLeast`, and the `k = 4` instances
`maxLinesExactly_four_density_bounds`, `maxLinesAtLeast_four_density_bounds` (`[1/48, 1/12]`).

The open answer definitions `erdos_669.parts.*.answer` are not used, and no limit is assumed to
exist.
-/

open Filter Topology

namespace ErdosSwarm.Erdos669

/-- The pair bound `C(k,2)·F(n) ≤ C(n,2)` gives `F(n)/n² ≤ 1/(k(k-1))` for every `n`
(for `n = 0` the left side is `0/0 = 0`). -/
theorem div_sq_le_of_choose_two_mul_le {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℕ}
    (hF : ∀ n, k.choose 2 * F n ≤ n.choose 2) (n : ℕ) :
    (F n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * (k - 1)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) * (k - 1) := by nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ((k.choose 2 * F n : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast hF n
  push_cast [Nat.cast_choose_two] at h
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- A grid bound `a·m² ≤ F(n)` for all `m, n` with `c·m ≤ n` gives `a/c² ≤ liminf F(n)/n²`,
provided `F(n)/n²` is bounded above (so that the liminf is the real one). -/
theorem le_liminf_div_sq_of_grid {F : ℕ → ℕ} {c : ℕ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a)
    (hgrid : ∀ m n : ℕ, c * m ≤ n → a * (m : ℝ) ^ 2 ≤ F n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2)) :
    a / (c : ℝ) ^ 2 ≤ liminf (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  set g : ℕ → ℝ := fun n => a * (1 / (c : ℝ) - 1 / (n : ℝ)) ^ 2 with hg
  have hlim : Tendsto g atTop (𝓝 (a / (c : ℝ) ^ 2)) := by
    have h := ((tendsto_const_nhds (x := 1 / (c : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).pow 2 |>.const_mul a
    have heq : a * (1 / (c : ℝ) - 0) ^ 2 = a / (c : ℝ) ^ 2 := by
      rw [sub_zero]
      field_simp
    rwa [heq] at h
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨0, fun n => by positivity⟩)
    hbdd.isCoboundedUnder_flip
  filter_upwards [eventually_ge_atTop c] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hc.trans_le hn
  set m := n / c with hm
  have hlt : n < c * (m + 1) := by
    rw [hm, Nat.mul_add, mul_one]
    exact Nat.lt_div_mul_add hc |>.trans_eq (by rw [Nat.mul_comm])
  have hltR : (n : ℝ) < c * ((m : ℝ) + 1) := by exact_mod_cast hlt
  have hcnR : (c : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ (n : ℝ) / c - 1 := by
    rw [sub_nonneg, le_div_iff₀ hcR, one_mul]
    exact hcnR
  have hxm : (n : ℝ) / c - 1 ≤ m := by
    have : (n : ℝ) / c < m + 1 := by rw [div_lt_iff₀ hcR]; linarith
    linarith
  have hgm : g n * (n : ℝ) ^ 2 = a * ((n : ℝ) / c - 1) ^ 2 := by
    simp only [hg]
    field_simp
  have hsq : ((n : ℝ) / c - 1) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hxm 2
  have hF : a * (m : ℝ) ^ 2 ≤ F n := hgrid m n (Nat.mul_div_le n c)
  rw [le_div_iff₀ (by positivity), hgm]
  calc a * ((n : ℝ) / c - 1) ^ 2 ≤ a * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq ha
    _ ≤ F n := hF

/-- The two density bounds for a count `F` with the `k`-row grid lower bound (in the form
`(k-1)·m² ≤ F(n)` whenever `k(k-1)·m ≤ n`) and the pair upper bound
`C(k,2)·F(n) ≤ C(n,2)`. -/
theorem rich_line_density_bounds {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℕ}
    (hgrid : ∀ m n : ℕ, k * (k - 1) * m ≤ n → (k - 1) * m ^ 2 ≤ F n)
    (hpair : ∀ n, k.choose 2 * F n ≤ n.choose 2) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ liminf (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop ≤ 1 / ((k : ℝ) * (k - 1)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hup := div_sq_le_of_choose_two_mul_le hk hpair
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) :=
    isBoundedUnder_of ⟨_, hup⟩
  refine ⟨?_, limsup_le_of_le ?_ (Eventually.of_forall hup)⟩
  · have hc : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    have h := le_liminf_div_sq_of_grid (F := F) hc (a := (k : ℝ) - 1) (by linarith)
      (fun m n hmn => by
        have := hgrid m n hmn
        have h' : (((k - 1) * m ^ 2 : ℕ) : ℝ) ≤ (F n : ℝ) := by exact_mod_cast this
        push_cast [hk1] at h'
        exact h') hbdd
    have heq : ((k : ℝ) - 1) / (((k * (k - 1) : ℕ) : ℝ)) ^ 2 = 1 / ((k : ℝ) ^ 2 * (k - 1)) := by
      push_cast [hk1]
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    rwa [heq] at h
  · exact isCoboundedUnder_le_of_le atTop (fun n => by positivity)

/-- If `F(n)/n²` has a finite limit `L`, then `1/(k²(k-1)) ≤ L ≤ 1/(k(k-1))`. -/
theorem limit_mem_Icc_of_bounds {k : ℕ} {F : ℕ → ℕ}
    (hb : 1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ liminf (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop ≤ 1 / ((k : ℝ) * (k - 1)))
    {L : ℝ} (hL : Tendsto (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ L ∧ L ≤ 1 / ((k : ℝ) * (k - 1)) := by
  obtain ⟨h1, h2⟩ := hb
  rw [hL.liminf_eq] at h1
  rw [hL.limsup_eq] at h2
  exact ⟨h1, h2⟩

/-- A count with a positive lower bound on its normalized liminf is not `o(n²)`. -/
theorem not_isLittleO_of_bounds {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℕ}
    (hb : 1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ liminf (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop) :
    ¬ (fun n : ℕ => (F n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro h
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) ^ 2 * (k - 1)) := by
    have : (0 : ℝ) < (k : ℝ) ^ 2 * (k - 1) := by nlinarith
    positivity
  have ht : Tendsto (fun n : ℕ => (F n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    h.tendsto_div_nhds_zero
  rw [ht.liminf_eq] at hb
  linarith

/- ### The two unrestricted #669 counts -/

/-- The pair bound for the exactly-`k` count, from the at-least one. -/
theorem choose_two_mul_maxLinesExactly_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    k.choose 2 * _root_.Erdos669.maxLinesExactly k n ≤ n.choose 2 :=
  (Nat.mul_le_mul_left _ (_root_.Erdos669.erdos_669.variants.exactly_le_atLeast k n)).trans
    (choose_two_mul_maxLinesAtLeast_le hk n)

/-- From the parallel-row grid `(k-1)·m² ≤ f_k(k(k-1)m)` (`grid_le_maxLinesExactly`, t-d639d4b68b)
and monotonicity (`monotone_maxLinesExactly`, t-8eeeb772e2): `(k-1)·m² ≤ f_k(n)` whenever
`k(k-1)·m ≤ n`. -/
theorem grid_le_maxLinesExactly_of_le {k : ℕ} (hk : 2 ≤ k) (m n : ℕ) (hmn : k * (k - 1) * m ≤ n) :
    (k - 1) * m ^ 2 ≤ _root_.Erdos669.maxLinesExactly k n :=
  (grid_le_maxLinesExactly hk m).trans (monotone_maxLinesExactly k hmn)

/-- **Both density bounds for `f_k`**, for every `k ≥ 2`:
`1/(k²(k-1)) ≤ liminf f_k(n)/n²` and `limsup f_k(n)/n² ≤ 1/(k(k-1))`. -/
theorem maxLinesExactly_density_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ liminf (fun n : ℕ =>
        (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / ((k : ℝ) * (k - 1)) :=
  rich_line_density_bounds hk (grid_le_maxLinesExactly_of_le hk)
    (choose_two_mul_maxLinesExactly_le hk)

/-- **Both density bounds for `F_k`**, for every `k ≥ 2`:
`1/(k²(k-1)) ≤ liminf F_k(n)/n²` and `limsup F_k(n)/n² ≤ 1/(k(k-1))`. -/
theorem maxLinesAtLeast_density_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ liminf (fun n : ℕ =>
        (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / ((k : ℝ) * (k - 1)) :=
  rich_line_density_bounds hk
    (fun m n hmn => (grid_le_maxLinesExactly_of_le hk m n hmn).trans
      (_root_.Erdos669.erdos_669.variants.exactly_le_atLeast k n))
    (choose_two_mul_maxLinesAtLeast_le hk)

/-- Any finite limit of `f_k(n)/n²` lies in `[1/(k²(k-1)), 1/(k(k-1))]` (no limit is assumed to
exist; this only constrains one if it does). -/
theorem maxLinesExactly_limit_mem {k : ℕ} (hk : 2 ≤ k) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 L)) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ L ∧ L ≤ 1 / ((k : ℝ) * (k - 1)) :=
  limit_mem_Icc_of_bounds (maxLinesExactly_density_bounds hk) hL

/-- Any finite limit of `F_k(n)/n²` lies in `[1/(k²(k-1)), 1/(k(k-1))]`. -/
theorem maxLinesAtLeast_limit_mem {k : ℕ} (hk : 2 ≤ k) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 L)) :
    1 / ((k : ℝ) ^ 2 * (k - 1)) ≤ L ∧ L ≤ 1 / ((k : ℝ) * (k - 1)) :=
  limit_mem_Icc_of_bounds (maxLinesAtLeast_density_bounds hk) hL

/-- `f_k(n)` is not `o(n²)`, for every `k ≥ 2`. -/
theorem not_isLittleO_maxLinesExactly {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun n : ℕ => (_root_.Erdos669.maxLinesExactly k n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  not_isLittleO_of_bounds hk (maxLinesExactly_density_bounds hk).1

/-- `F_k(n)` is not `o(n²)`, for every `k ≥ 2`. -/
theorem not_isLittleO_maxLinesAtLeast {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast k n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  not_isLittleO_of_bounds hk (maxLinesAtLeast_density_bounds hk).1

/-- `k = 4`: `1/48 ≤ liminf f_4(n)/n²` and `limsup f_4(n)/n² ≤ 1/12`. -/
theorem maxLinesExactly_four_density_bounds :
    (1 / 48 : ℝ) ≤ liminf (fun n : ℕ =>
        (_root_.Erdos669.maxLinesExactly 4 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 4 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 12 := by
  have h := maxLinesExactly_density_bounds (k := 4) (by norm_num)
  norm_num at h ⊢
  exact h

/-- `k = 4`: `1/48 ≤ liminf F_4(n)/n²` and `limsup F_4(n)/n² ≤ 1/12`. -/
theorem maxLinesAtLeast_four_density_bounds :
    (1 / 48 : ℝ) ≤ liminf (fun n : ℕ =>
        (_root_.Erdos669.maxLinesAtLeast 4 n : ℝ) / (n : ℝ) ^ 2) atTop ∧
      limsup (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 4 n : ℝ) / (n : ℝ) ^ 2) atTop ≤
        1 / 12 := by
  have h := maxLinesAtLeast_density_bounds (k := 4) (by norm_num)
  norm_num at h ⊢
  exact h

end ErdosSwarm.Erdos669
