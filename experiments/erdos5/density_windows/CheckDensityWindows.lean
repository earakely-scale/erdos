import ErdosSwarm

/-!
# Fixture: good prefixes in multiplicative windows give lower density (Erdős #5)

Restates the counting lemmas of `ErdosSwarm.Erdos5DensityWindows` with the Formal Conjectures
`Set.partialDensity` / `Set.lowerDensity`, and checks the cases `D = 1, q = 0` and
`A = Set.univ, q = 1, D = 2`.
-/

open Filter

open scoped Classical

/-- (1) Literal count: for every `r < q / D`, eventually `r * n < #{a ∈ range n | a ∈ A}`. -/
example {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N)
    {r : ℝ} (hr : r < q / D) :
    ∀ᶠ n : ℕ in atTop, r * n < (((Finset.range n).filter (· ∈ A)).card : ℝ) :=
  ErdosSwarm.Erdos5.eventually_mul_lt_card_of_window hD hq hw hr

/-- (2) Partial-density form. -/
example {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N)
    {r : ℝ} (hr : r < q / D) :
    ∀ᶠ n : ℕ in atTop, r < A.partialDensity Set.univ n :=
  ErdosSwarm.Erdos5.eventually_lt_partialDensity_of_window hD hq hw hr

/-- (3) Lower density at least `q / D`. -/
example {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N) :
    q / D ≤ A.lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.div_le_lowerDensity_of_window hD hq hw

/-- (4) Glue form through a prefix property `P`. -/
example {A : Set ℕ} {P : ℕ → Prop} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), P N)
    (hP : ∀ᶠ N : ℕ in atTop, P N → q ≤ A.partialDensity Set.univ N) :
    q / D ≤ A.lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.div_le_lowerDensity_of_window_of_eventually hD hq hw hP

/-- (5) Positive lower density from positive window density. -/
example {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 < q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N) :
    0 < A.lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.lowerDensity_pos_of_window hD hq hw

/- Case `D = 1`, `q = 0`: the hypothesis always holds (take `N = X`). -/

theorem window_D1_q0 (A : Set ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (1 * X), (0 : ℝ) ≤ A.partialDensity Set.univ N :=
  Eventually.of_forall fun X =>
    ⟨X, by simp, by rw [ErdosSwarm.Erdos5.partialDensity_univ_eq]; positivity⟩

example (A : Set ℕ) : (0 : ℝ) / (1 : ℕ) ≤ A.lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.div_le_lowerDensity_of_window one_pos le_rfl (window_D1_q0 A)

example (A : Set ℕ) {r : ℝ} (hr : r < 0) :
    ∀ᶠ n : ℕ in atTop, r * n < (((Finset.range n).filter (· ∈ A)).card : ℝ) :=
  ErdosSwarm.Erdos5.eventually_mul_lt_card_of_window one_pos le_rfl (window_D1_q0 A)
    (by simpa using hr)

/- Case `A = Set.univ`, `q = 1`, `D = 2`: every prefix `N = X ≥ 1` has density one. -/

theorem window_univ :
    ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (2 * X),
      (1 : ℝ) ≤ (Set.univ : Set ℕ).partialDensity Set.univ N := by
  filter_upwards [eventually_gt_atTop 0] with X hX
  refine ⟨X, by simp; omega, ?_⟩
  rw [ErdosSwarm.Erdos5.partialDensity_univ_eq]
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  simp [hX']

example : (1 : ℝ) / (2 : ℕ) ≤ (Set.univ : Set ℕ).lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.div_le_lowerDensity_of_window two_pos zero_le_one window_univ

example : 0 < (Set.univ : Set ℕ).lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.lowerDensity_pos_of_window two_pos one_pos window_univ

/-- The literal count with `r = 1/3 < 1/2`: eventually `n / 3 < #(range n) = n`. -/
example : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) * n < n := by
  filter_upwards [ErdosSwarm.Erdos5.eventually_mul_lt_card_of_window (A := Set.univ)
    (r := 1 / 3) two_pos zero_le_one window_univ (by norm_num)] with n hn
  simpa using hn

#print axioms ErdosSwarm.Erdos5.eventually_mul_lt_card_of_window
#print axioms ErdosSwarm.Erdos5.eventually_lt_partialDensity_of_window
#print axioms ErdosSwarm.Erdos5.div_le_lowerDensity_of_window
#print axioms ErdosSwarm.Erdos5.div_le_lowerDensity_of_window_of_eventually
#print axioms ErdosSwarm.Erdos5.lowerDensity_pos_of_window
