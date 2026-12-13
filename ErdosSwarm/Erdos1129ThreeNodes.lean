import FormalConjectures.ErdosProblems.«1129»

/-!
# Erdős Problem 1129: the optimal three interpolation nodes

Formal Conjectures states `erdos_1129.variants.three_nodes` (Bernstein): among node sets
`x 0 < x 1 < x 2` in `[-1, 1]` that contain both endpoints, the only one whose Lebesgue constant is
minimal among all node sets is `-1, 0, 1`, and its Lebesgue constant is `5/4`.

* For three nodes `a < b < c` with gaps `u = b - a`, `v = c - b`, the Lagrange basis polynomials
  sum to `1`, so `L = |ℓ_a| + |ℓ_b| + |ℓ_c| ≥ 1 - 2 ℓ_a`. At the midpoint of `[b, c]`,
  `ℓ_a = -v² / (4u(u + v))`, so `L ≥ 5/4 + (v - u)(2v + u) / (4u(u + v))` (`lebesgue_mid_right`).
  The midpoint of `[a, b]` gives the same bound with `u, v` swapped (`lebesgue_mid_left`).
  Whichever gap is larger makes the excess `≥ 0`, and `> 0` unless `u = v`. So every node set has
  `Λ ≥ 5/4` (`five_quarters_le`), and `Λ ≤ 5/4` forces equal gaps (`gaps_eq_of_le`).
* For `-1, 0, 1`: on `[0, 1]`, `L(t) = 1 + t - t² ≤ 5/4`, with equality at `t = 1/2`, and
  `[-1, 0]` is symmetric (`lebesgueConstant_std`).
* A canonical node set is `-1, x 1, 1`. Minimality gives `Λ ≤ 5/4`, so the gaps are equal and
  `x 1 = 0`.
-/

namespace ErdosSwarm.Erdos1129

open _root_.Erdos1129

/-- The Lebesgue function of three nodes, written out. -/
lemma lebesgueFunction_three (x : Fin 3 → ℝ) (t : ℝ) :
    lebesgueFunction x t =
      |(t - x 1) / (x 0 - x 1) * ((t - x 2) / (x 0 - x 2))| +
      |(t - x 0) / (x 1 - x 0) * ((t - x 2) / (x 1 - x 2))| +
      |(t - x 0) / (x 2 - x 0) * ((t - x 1) / (x 2 - x 1))| := by
  rw [lebesgueFunction_eq, Fin.sum_univ_three]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]

lemma continuous_lebesgueFunction {n : ℕ} (x : Fin n → ℝ) : Continuous (lebesgueFunction x) := by
  unfold lebesgueFunction
  exact continuous_finsetSum _ fun k _ => (Polynomial.continuous _).abs

lemma le_lebesgueConstant {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x t ≤ lebesgueConstant x :=
  le_csSup ((isCompact_Icc.image (continuous_lebesgueFunction x)).bddAbove) ⟨t, ht, rfl⟩

/-- The value at the midpoint of the right gap `[b, c]`. -/
lemma lebesgue_mid_right {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    5 / 4 + ((c - b) - (b - a)) * (2 * (c - b) + (b - a)) / (4 * (b - a) * (c - a)) ≤
      |((b + c) / 2 - b) / (a - b) * (((b + c) / 2 - c) / (a - c))| +
      |((b + c) / 2 - a) / (b - a) * (((b + c) / 2 - c) / (b - c))| +
      |((b + c) / 2 - a) / (c - a) * (((b + c) / 2 - b) / (c - b))| := by
  have h1 : b - a ≠ 0 := by linarith
  have h2 : c - a ≠ 0 := by linarith
  have h3 : c - b ≠ 0 := by linarith
  have h4 : a - b ≠ 0 := by linarith
  have h5 : a - c ≠ 0 := by linarith
  have h6 : b - c ≠ 0 := by linarith
  have key : -(((b + c) / 2 - b) / (a - b) * (((b + c) / 2 - c) / (a - c))) +
      ((b + c) / 2 - a) / (b - a) * (((b + c) / 2 - c) / (b - c)) +
      ((b + c) / 2 - a) / (c - a) * (((b + c) / 2 - b) / (c - b)) =
      5 / 4 + ((c - b) - (b - a)) * (2 * (c - b) + (b - a)) / (4 * (b - a) * (c - a)) := by
    field_simp
    ring
  rw [← key]
  linarith [neg_le_abs (((b + c) / 2 - b) / (a - b) * (((b + c) / 2 - c) / (a - c))),
    le_abs_self (((b + c) / 2 - a) / (b - a) * (((b + c) / 2 - c) / (b - c))),
    le_abs_self (((b + c) / 2 - a) / (c - a) * (((b + c) / 2 - b) / (c - b)))]

/-- The value at the midpoint of the left gap `[a, b]`. -/
lemma lebesgue_mid_left {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    5 / 4 + ((b - a) - (c - b)) * (2 * (b - a) + (c - b)) / (4 * (c - b) * (c - a)) ≤
      |((a + b) / 2 - b) / (a - b) * (((a + b) / 2 - c) / (a - c))| +
      |((a + b) / 2 - a) / (b - a) * (((a + b) / 2 - c) / (b - c))| +
      |((a + b) / 2 - a) / (c - a) * (((a + b) / 2 - b) / (c - b))| := by
  have h1 : b - a ≠ 0 := by linarith
  have h2 : c - a ≠ 0 := by linarith
  have h3 : c - b ≠ 0 := by linarith
  have h4 : a - b ≠ 0 := by linarith
  have h5 : a - c ≠ 0 := by linarith
  have h6 : b - c ≠ 0 := by linarith
  have key : ((a + b) / 2 - b) / (a - b) * (((a + b) / 2 - c) / (a - c)) +
      ((a + b) / 2 - a) / (b - a) * (((a + b) / 2 - c) / (b - c)) -
      ((a + b) / 2 - a) / (c - a) * (((a + b) / 2 - b) / (c - b)) =
      5 / 4 + ((b - a) - (c - b)) * (2 * (b - a) + (c - b)) / (4 * (c - b) * (c - a)) := by
    field_simp
    ring
  rw [← key]
  linarith [le_abs_self (((a + b) / 2 - b) / (a - b) * (((a + b) / 2 - c) / (a - c))),
    le_abs_self (((a + b) / 2 - a) / (b - a) * (((a + b) / 2 - c) / (b - c))),
    neg_le_abs (((a + b) / 2 - a) / (c - a) * (((a + b) / 2 - b) / (c - b)))]

lemma mem_Icc_of_nodeSet {x : Fin 3 → ℝ} (hx : IsNodeSet x) :
    (x 1 + x 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 ∧ (x 0 + x 1) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨-, h⟩ := hx
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Set.mem_Icc] at h0 h1 h2 ⊢
  constructor <;> constructor <;> linarith

/-- The two midpoint bounds for a node set. -/
lemma mid_bounds {x : Fin 3 → ℝ} (hx : IsNodeSet x) :
    5 / 4 + ((x 2 - x 1) - (x 1 - x 0)) * (2 * (x 2 - x 1) + (x 1 - x 0)) /
        (4 * (x 1 - x 0) * (x 2 - x 0)) ≤ lebesgueConstant x ∧
      5 / 4 + ((x 1 - x 0) - (x 2 - x 1)) * (2 * (x 1 - x 0) + (x 2 - x 1)) /
        (4 * (x 2 - x 1) * (x 2 - x 0)) ≤ lebesgueConstant x := by
  have h01 : x 0 < x 1 := hx.1 (by decide)
  have h12 : x 1 < x 2 := hx.1 (by decide)
  obtain ⟨hr, hl⟩ := mem_Icc_of_nodeSet hx
  constructor
  · refine (lebesgue_mid_right h01 h12).trans ?_
    rw [← lebesgueFunction_three]
    exact le_lebesgueConstant x hr
  · refine (lebesgue_mid_left h01 h12).trans ?_
    rw [← lebesgueFunction_three]
    exact le_lebesgueConstant x hl

/-- Every node set of three nodes has Lebesgue constant at least `5/4`. -/
theorem five_quarters_le {x : Fin 3 → ℝ} (hx : IsNodeSet x) : 5 / 4 ≤ lebesgueConstant x := by
  have h01 : x 0 < x 1 := hx.1 (by decide)
  have h12 : x 1 < x 2 := hx.1 (by decide)
  obtain ⟨hR, hL⟩ := mid_bounds hx
  rcases le_total (x 1 - x 0) (x 2 - x 1) with h | h
  · have : 0 ≤ ((x 2 - x 1) - (x 1 - x 0)) * (2 * (x 2 - x 1) + (x 1 - x 0)) /
        (4 * (x 1 - x 0) * (x 2 - x 0)) := by
      apply div_nonneg
      · apply mul_nonneg <;> linarith
      · apply mul_nonneg (mul_nonneg (by norm_num) _) <;> linarith
    linarith
  · have : 0 ≤ ((x 1 - x 0) - (x 2 - x 1)) * (2 * (x 1 - x 0) + (x 2 - x 1)) /
        (4 * (x 2 - x 1) * (x 2 - x 0)) := by
      apply div_nonneg
      · apply mul_nonneg <;> linarith
      · apply mul_nonneg (mul_nonneg (by norm_num) _) <;> linarith
    linarith

/-- A node set with Lebesgue constant at most `5/4` has equal gaps. -/
theorem gaps_eq_of_le {x : Fin 3 → ℝ} (hx : IsNodeSet x) (h : lebesgueConstant x ≤ 5 / 4) :
    x 1 - x 0 = x 2 - x 1 := by
  have h01 : x 0 < x 1 := hx.1 (by decide)
  have h12 : x 1 < x 2 := hx.1 (by decide)
  obtain ⟨hR, hL⟩ := mid_bounds hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : 0 < ((x 2 - x 1) - (x 1 - x 0)) * (2 * (x 2 - x 1) + (x 1 - x 0)) /
        (4 * (x 1 - x 0) * (x 2 - x 0)) := by
      apply div_pos
      · apply mul_pos <;> linarith
      · apply mul_pos (mul_pos (by norm_num) _) <;> linarith
    linarith
  · have : 0 < ((x 1 - x 0) - (x 2 - x 1)) * (2 * (x 1 - x 0) + (x 2 - x 1)) /
        (4 * (x 2 - x 1) * (x 2 - x 0)) := by
      apply div_pos
      · apply mul_pos <;> linarith
      · apply mul_pos (mul_pos (by norm_num) _) <;> linarith
    linarith

/-- The standard nodes `-1, 0, 1`. -/
noncomputable abbrev std : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]

lemma isNodeSet_std : IsNodeSet std := by
  refine ⟨?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [std]
  · intro i
    fin_cases i <;> simp [std]

lemma lebesgueFunction_std (t : ℝ) :
    lebesgueFunction std t = |t * (t - 1) / 2| + |(t + 1) * (1 - t)| + |(t + 1) * t / 2| := by
  rw [lebesgueFunction_three]
  simp only [std, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring_nf

/-- The Lebesgue constant of `-1, 0, 1` is `5/4`. -/
theorem lebesgueConstant_std : lebesgueConstant std = 5 / 4 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · rw [lebesgueFunction_std]
    norm_num [abs_of_nonneg, abs_of_nonpos]
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [lebesgueFunction_std]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (t + 1 / 2)]

/-- A canonical three-node set is `-1, x 1, 1`. -/
lemma canonical_ends {x : Fin 3 → ℝ} (hx : IsCanonical x) : x 0 = -1 ∧ x 2 = 1 := by
  obtain ⟨⟨hmono, hI⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hx
  have h0 := (hI 0).1
  have h2 := (hI 2).2
  constructor
  · have : x 0 ≤ x i := hmono.monotone (Fin.zero_le i)
    linarith
  · have : x j ≤ x 2 := hmono.monotone (Fin.le_last j)
    linarith

/-- **Erdős #1129, three nodes** (Bernstein). -/
theorem three_nodes : type_of% @Erdos1129.erdos_1129.variants.three_nodes := by
  refine ⟨?_, lebesgueConstant_std⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hm⟩
    obtain ⟨h0, h2⟩ := canonical_ends hc
    have hle : lebesgueConstant x ≤ 5 / 4 := lebesgueConstant_std ▸ hm.2 std isNodeSet_std
    have hg := gaps_eq_of_le hc.1 hle
    have h1 : x 1 = 0 := by linarith
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl
    refine ⟨⟨isNodeSet_std, ⟨0, by simp⟩, ⟨2, by simp⟩⟩, isNodeSet_std, fun y hy => ?_⟩
    rw [lebesgueConstant_std]
    exact five_quarters_le hy

end ErdosSwarm.Erdos1129
