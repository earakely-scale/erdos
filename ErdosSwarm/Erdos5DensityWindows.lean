import ErdosSwarm.Erdos5GapDensity

/-!
# Erdős #5: good prefixes in every multiplicative window give lower density

A counting lemma for the positive-lower-density programme on normalized prime gaps.
Let `A : Set ℕ`, `D` a positive natural number and `q ≥ 0`. Suppose that for every
sufficiently large `X` some prefix length `N ∈ [X, D X]` satisfies
`q ≤ A.partialDensity Set.univ N`. Then:

* `eventually_mul_lt_card_of_window`: for every `r < q / D`, eventually in `n`,
  `r * n < #{a ∈ range n | a ∈ A}`;
* `div_le_lowerDensity_of_window`: `q / D ≤ A.lowerDensity Set.univ`;
* `div_le_lowerDensity_of_window_of_eventually`: the same when the window only supplies a
  prefix with some property `P`, and `P N` eventually forces `q ≤ partialDensity N`.

Proof. Evaluate the window at `X = n / D` (floor). A good prefix `N` has `X ≤ N ≤ D X ≤ n`
and at least `q N ≥ q X` members of `A` below it, so `#{a ∈ range n | a ∈ A} ≥ q X`.
Since `n < D (X + 1)`, `q X ≥ q n / D - q`, and `q < (q / D - r) n` for large `n`.
-/

open Filter Finset

namespace ErdosSwarm.Erdos5

open scoped Classical

/-- **Literal count.** If every sufficiently large `X` has a prefix length `N ∈ [X, D X]` of
density at least `q`, then for every `r < q / D` the count of `A` below `n` eventually
exceeds `r * n`. -/
theorem eventually_mul_lt_card_of_window {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ}
    (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N)
    {r : ℝ} (hr : r < q / D) :
    ∀ᶠ n : ℕ in atTop, r * n < (((Finset.range n).filter (· ∈ A)).card : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hw
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hgap : 0 < q / D - r := sub_pos.mpr hr
  have hlarge : ∀ᶠ n : ℕ in atTop, q < (q / D - r) * n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (q / (q / D - r))] with n hn
    rwa [div_lt_iff₀ hgap, mul_comm] at hn
  filter_upwards [hlarge, eventually_ge_atTop (D * (X₀ + 1))] with n hn hnX
  set X := n / D with hXdef
  have hX₁ : X₀ + 1 ≤ X := by
    rw [hXdef, Nat.le_div_iff_mul_le hD, mul_comm]
    exact hnX
  obtain ⟨N, hNmem, hNq⟩ := hX₀ X (by omega)
  rw [Finset.mem_Icc] at hNmem
  have hNn : N ≤ n := hNmem.2.trans (Nat.mul_div_le n D)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the count below `N` is at least `q N`
  have hcN : q * N ≤ (((Finset.range N).filter (· ∈ A)).card : ℝ) := by
    rw [partialDensity_univ_eq, le_div_iff₀ hN0] at hNq
    exact hNq
  -- the count is monotone in the cutoff
  have hmono : (((Finset.range N).filter (· ∈ A)).card : ℝ) ≤
      (((Finset.range n).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr hNn))
  -- `X > n / D - 1`
  have hXr : (n : ℝ) < D * ((X : ℝ) + 1) := by
    have : n < D * (X + 1) := by
      rw [hXdef]
      exact Nat.lt_mul_div_succ n hD
    exact_mod_cast this
  have hXlow : (n : ℝ) / D - 1 ≤ X := by
    rw [sub_le_iff_le_add, div_le_iff₀ hDr]
    linarith
  have hNX : (X : ℝ) ≤ N := by exact_mod_cast hNmem.1
  have hqX : q * ((n : ℝ) / D - 1) ≤ q * N :=
    mul_le_mul_of_nonneg_left (hXlow.trans hNX) hq
  have hkey : r * n < q * ((n : ℝ) / D - 1) := by
    have : q * ((n : ℝ) / D - 1) = q / D * n - q := by
      field_simp
    rw [this]
    nlinarith
  linarith

/-- The partial-density form: for every `r < q / D`, eventually `r < A.partialDensity N`. -/
theorem eventually_lt_partialDensity_of_window {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ}
    (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N)
    {r : ℝ} (hr : r < q / D) :
    ∀ᶠ n : ℕ in atTop, r < A.partialDensity Set.univ n := by
  filter_upwards [eventually_mul_lt_card_of_window hD hq hw hr, eventually_gt_atTop 0]
    with n hn hn0
  rw [partialDensity_univ_eq, lt_div_iff₀ (by exact_mod_cast hn0)]
  exact hn

/-- **Lower density.** If every sufficiently large `X` has a prefix length `N ∈ [X, D X]` of
density at least `q ≥ 0`, then `A` has lower natural density at least `q / D`. -/
theorem div_le_lowerDensity_of_window {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ}
    (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N) :
    q / D ≤ A.lowerDensity Set.univ := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (A.partialDensity_le_one Set.univ))
    ((eventually_lt_partialDensity_of_window hD hq hw hr).mono fun _ h => h.le)

/-- Glue form: the window only supplies prefixes with a property `P`, and `P N` eventually
forces density at least `q`. -/
theorem div_le_lowerDensity_of_window_of_eventually {A : Set ℕ} {P : ℕ → Prop} {D : ℕ}
    (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), P N)
    (hP : ∀ᶠ N : ℕ in atTop, P N → q ≤ A.partialDensity Set.univ N) :
    q / D ≤ A.lowerDensity Set.univ := by
  refine div_le_lowerDensity_of_window hD hq ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hP
  filter_upwards [hw, eventually_ge_atTop N₀] with X hX hXN
  obtain ⟨N, hN, hPN⟩ := hX
  exact ⟨N, hN, hN₀ N (hXN.trans (Finset.mem_Icc.mp hN).1) hPN⟩

/-- Positive lower density from a positive window density. -/
theorem lowerDensity_pos_of_window {A : Set ℕ} {D : ℕ} (hD : 0 < D) {q : ℝ} (hq : 0 < q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X), q ≤ A.partialDensity Set.univ N) :
    0 < A.lowerDensity Set.univ :=
  (div_pos hq (by exact_mod_cast hD)).trans_le (div_le_lowerDensity_of_window hD hq.le hw)

end ErdosSwarm.Erdos5
