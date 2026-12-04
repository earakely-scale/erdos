import ErdosSwarm.Erdos588
import ErdosSwarm.Erdos588Acnodal
import ErdosSwarm.Erdos588Count
import ErdosSwarm.Erdos588Monotone
import ErdosSwarm.Erdos588Tangent
import ErdosSwarm.Erdos588Uniform

/-!
# Erdős #588 at `k = 3`: the sharp bound `n² - 3n ≤ 6 f₃(n) ≤ n² - n`

Part (c2) of the plan for the sharp three-point-line bound (Sylvester; Burr–Grünbaum–Sloane).
It assembles

* part (a), `Erdos588Acnodal`: on the acnodal cubic `P(t) = (1 + t², t (1 + t²))` no four points
  are collinear, and `P(x)` lies on the line through `P(a) ≠ P(b)` iff `x ∈ {a, b}` or
  `a b + a x + b x = 1`;
* part (b), `Erdos588Tangent`: for `t_j = tan (π/6 + (n + 1)π/(3n) + jπ/n)` the last condition
  is `n ∣ i + j + l + 1`, and `t` is injective on `j < n`;
* part (c1), `Erdos588Count`: at least `n² - 3n` ordered pairs `(i, j)` of different indices
  below `n` have their third index `sylvesterThird n i j` different from both.

The configuration is `sylvesterSet n = {P(t_j) : j < n}`: `n` points, no four on a line. Every
good ordered pair spans a line with exactly three points of it, and a line arises from at most
six ordered pairs, so there are at least `(n² - 3n)/6` three-point lines:

* `sq_sub_le_six_mul_numLinesWithPointsMax_three`: `n² - 3n ≤ 6 f₃(n)` for every `n`;
* `six_mul_numLinesWithPointsMax_three_le`: `6 f₃(n) ≤ n (n - 1)` (the accepted pair count);
* `sylvester_isBigO`: `f₃(n) - n²/6 = O(n)`, the Formal Conjectures variant `sylvester`;
* `three_lower_eventually`: the Formal Conjectures variant `three_lower`.

Here `f₃ = Erdos588.numLinesWithPointsMax 3` is the upstream function. These are solved variants
at `k = 3`; nothing is proved about the open case `k ≥ 4`.
-/

open EuclideanGeometry Real
open scoped Finset

namespace ErdosSwarm.Erdos588

/-- The `j`-th point of the configuration: parameter `t_j = tan θ_j` on the acnodal cubic. -/
noncomputable def sylvesterPoint (n j : ℕ) : ℝ² := acnodalPoint (sylvesterParam n j)

theorem sylvesterPoint_eq_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    sylvesterPoint n i = sylvesterPoint n j ↔ i = j :=
  ⟨fun h ↦ (sylvesterParam_eq_iff hi hj).1 (acnodalPoint_injective h), fun h ↦ by rw [h]⟩

/-- **Collinearity criterion.** For `i ≠ j`, the `l`-th point lies on the line through the `i`-th
and `j`-th points exactly when `l ∈ {i, j}` or `n ∣ i + j + l + 1`. -/
theorem sylvesterPoint_mem_line_iff {n i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < n)
    (hij : i ≠ j) :
    sylvesterPoint n l ∈ line[ℝ, sylvesterPoint n i, sylvesterPoint n j] ↔
      l = i ∨ l = j ∨ n ∣ i + j + l + 1 := by
  have hab : sylvesterParam n i ≠ sylvesterParam n j :=
    fun h ↦ hij ((sylvesterParam_eq_iff hi hj).1 h)
  unfold sylvesterPoint
  rw [acnodalPoint_mem_line_iff hab, sylvesterParam_eq_iff hl hi, sylvesterParam_eq_iff hl hj,
    sylvesterParam_mul_add_eq_one_iff (by omega) i j l]

/-- The `n` points `sylvesterPoint n j`, `j < n`. -/
noncomputable def sylvesterSet (n : ℕ) : Set ℝ² := sylvesterPoint n '' Set.Iio n

theorem sylvesterSet_finite (n : ℕ) : (sylvesterSet n).Finite := (Set.finite_Iio n).image _

theorem sylvesterSet_ncard (n : ℕ) : (sylvesterSet n).ncard = n := by
  have hinj : Set.InjOn (sylvesterPoint n) (Set.Iio n) :=
    fun i hi j hj h ↦ (sylvesterPoint_eq_iff hi hj).1 h
  rw [sylvesterSet, hinj.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

theorem sylvesterSet_nonCollinearFor (n : ℕ) : NonCollinearFor 4 (sylvesterSet n) := by
  refine NonCollinearFor.subset ?_ (acnodal_nonCollinearFor Set.univ)
  rintro p ⟨j, -, rfl⟩
  exact ⟨_, trivial, rfl⟩

theorem sylvesterSet_eq_image_acnodalPoint (n : ℕ) :
    sylvesterSet n = acnodalPoint '' (sylvesterParam n '' Set.Iio n) :=
  (Set.image_image acnodalPoint (sylvesterParam n) (Set.Iio n)).symm

/-- For a good ordered pair `(i, j)`, the line through points `i` and `j` contains exactly three
points of the configuration: `i`, `j` and `sylvesterThird n i j` (part (a)'s three-point lines at
part (b)'s parameters). -/
theorem line_mem_linesWithPointsFor_sylvesterSet {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ goodPairs n) :
    line[ℝ, sylvesterPoint n x.1, sylvesterPoint n x.2] ∈
      linesWithPointsFor 3 (sylvesterSet n) := by
  obtain ⟨i, j⟩ := x
  obtain ⟨hi, hj, hij, h1, h2⟩ := mem_goodPairs.1 hx
  simp only at hi hj hij h1 h2 ⊢
  have hn : 0 < n := by omega
  have hl : sylvesterThird n i j < n := sylvesterThird_lt hn i j
  rw [sylvesterSet_eq_image_acnodalPoint]
  exact acnodal_line_mem_linesWithPointsFor (Set.mem_image_of_mem _ (Set.mem_Iio.2 hi))
    (Set.mem_image_of_mem _ (Set.mem_Iio.2 hj)) (Set.mem_image_of_mem _ (Set.mem_Iio.2 hl))
    (fun h ↦ hij ((sylvesterParam_eq_iff hi hj).1 h))
    (fun h ↦ h1 ((sylvesterParam_eq_iff hi hl).1 h).symm)
    (fun h ↦ h2 ((sylvesterParam_eq_iff hj hl).1 h).symm)
    ((sylvesterParam_mul_add_eq_one_iff hn i j _).2
      ((dvd_add_iff_eq_sylvesterThird i j hl).2 rfl))

/-- **The count.** The `n` points span at least `(n² - 3n)/6` lines with exactly three of them:
there are at least `n² - 3n` good ordered pairs, and each line comes from at most six. -/
theorem sq_le_six_mul_ncard_linesWithPointsFor_sylvesterSet (n : ℕ) :
    n ^ 2 ≤ 6 * (linesWithPointsFor 3 (sylvesterSet n)).ncard + 3 * n := by
  classical
  set f : ℕ × ℕ → AffineSubspace ℝ ℝ² :=
    fun x ↦ line[ℝ, sylvesterPoint n x.1, sylvesterPoint n x.2] with hf
  have h1 := sq_le_card_goodPairs_add n
  have hfiber : ∀ L ∈ (goodPairs n).image f, #{x ∈ goodPairs n | f x = L} ≤ 6 := by
    intro L hL
    obtain ⟨⟨i, j⟩, hijG, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨hi, hj, hij, -, -⟩ := mem_goodPairs.1 hijG
    simp only at hi hj hij
    set T : Finset ℕ := {i, j, sylvesterThird n i j} with hT
    have hsub : {x ∈ goodPairs n | f x = f (i, j)} ⊆ T.offDiag := by
      intro x hx
      obtain ⟨hxG, hfx⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx1, hx2, hx12, -, -⟩ := mem_goodPairs.1 hxG
      have m1 : sylvesterPoint n x.1 ∈ f (i, j) := by
        rw [← hfx]
        exact left_mem_affineSpan_pair _ _ _
      have m2 : sylvesterPoint n x.2 ∈ f (i, j) := by
        rw [← hfx]
        exact right_mem_affineSpan_pair _ _ _
      have t1 : x.1 ∈ T := by
        rcases (sylvesterPoint_mem_line_iff hi hj hx1 hij).1 m1 with h | h | h
        · simp [hT, h]
        · simp [hT, h]
        · simp [hT, (dvd_add_iff_eq_sylvesterThird i j hx1).1 h]
      have t2 : x.2 ∈ T := by
        rcases (sylvesterPoint_mem_line_iff hi hj hx2 hij).1 m2 with h | h | h
        · simp [hT, h]
        · simp [hT, h]
        · simp [hT, (dvd_add_iff_eq_sylvesterThird i j hx2).1 h]
      exact Finset.mem_offDiag.2 ⟨t1, t2, hx12⟩
    have hT3 : #T ≤ 3 := Finset.card_le_three
    have hoff : #T.offDiag ≤ 6 := by
      rw [Finset.offDiag_card]
      have : #T * #T ≤ 3 * #T := Nat.mul_le_mul_right _ hT3
      omega
    exact (Finset.card_le_card hsub).trans hoff
  have h2 : #(goodPairs n) ≤ 6 * #((goodPairs n).image f) :=
    Finset.card_le_mul_card_image (goodPairs n) 6 hfiber
  have h3 : #((goodPairs n).image f) ≤ (linesWithPointsFor 3 (sylvesterSet n)).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (finite_linesWithPointsFor 3 (sylvesterSet_finite n))
    intro L hL
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL)
    exact line_mem_linesWithPointsFor_sylvesterSet hxG
  omega

/-- `n² ≤ 6 f₃(n) + 3n` for every `n`, for the upstream `Erdos588.numLinesWithPointsMax`. -/
theorem sq_le_six_mul_numLinesWithPointsMax_three_add (n : ℕ) :
    n ^ 2 ≤ 6 * _root_.Erdos588.numLinesWithPointsMax 3 n + 3 * n := by
  have h := ncard_le_numLinesWithPointsMax 3 (sylvesterSet n) (sylvesterSet_finite n)
    (sylvesterSet_nonCollinearFor n)
  rw [sylvesterSet_ncard] at h
  have := sq_le_six_mul_ncard_linesWithPointsFor_sylvesterSet n
  omega

/-- **Sharp lower bound for three-point lines**: `f₃(n) ≥ (n² - 3n)/6` for every `n` (natural
subtraction). -/
theorem sq_sub_le_six_mul_numLinesWithPointsMax_three (n : ℕ) :
    n ^ 2 - 3 * n ≤ 6 * _root_.Erdos588.numLinesWithPointsMax 3 n := by
  have := sq_le_six_mul_numLinesWithPointsMax_three_add n
  omega

/-- `6 f₃(n) ≤ n(n - 1)`: the pair-counting upper bound at `k = 3`. -/
theorem six_mul_numLinesWithPointsMax_three_le (n : ℕ) :
    6 * _root_.Erdos588.numLinesWithPointsMax 3 n ≤ n * (n - 1) := by
  have hreal := numLinesWithPointsMax_le_of_forall 3 n ((n * (n - 1) : ℕ) / 6 : ℝ) (by positivity)
    fun S hSn hS _ ↦ by
      have h := ncard_linesWithPointsFor_mul_le 3 hS
      rw [hSn] at h
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)] at hreal
  have : _root_.Erdos588.numLinesWithPointsMax 3 n * 6 ≤ n * (n - 1) := by exact_mod_cast hreal
  omega

/-- Sylvester: `f₃(n) = n²/6 + O(n)`; in fact `-n/2 ≤ f₃(n) - n²/6 ≤ 0` for every `n`. -/
theorem sylvester_isBigO :
    (fun n : ℕ ↦ (_root_.Erdos588.numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hlo : ((n ^ 2 : ℕ) : ℝ) ≤ ((6 * _root_.Erdos588.numLinesWithPointsMax 3 n + 3 * n : ℕ) : ℝ) :=
    by exact_mod_cast sq_le_six_mul_numLinesWithPointsMax_three_add n
  have hup : ((6 * _root_.Erdos588.numLinesWithPointsMax 3 n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
    exact_mod_cast (six_mul_numLinesWithPointsMax_three_le n).trans
      (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  push_cast at hlo hup
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, one_mul, abs_le]
  constructor <;> nlinarith

/-- Sylvester's eventual error bound `|f₃(n) - n²/6| ≤ C n` implies the three-point-line
lower bound since `C n ≤ ε n²` for `n ≥ C / ε`. -/
theorem three_lower_of_sylvester (h : type_of% @Erdos588.erdos_588.variants.sylvester) :
    type_of% @Erdos588.erdos_588.variants.three_lower := by
  obtain ⟨C, hC⟩ := h.bound
  intro ε hε
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, C / ε ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hC, hlarge] with n herror hn
  rw [Real.norm_natCast, Real.norm_eq_abs] at herror
  have hscale : C * n ≤ ((n : ℝ) * ε) * n :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hn) (Nat.cast_nonneg n)
  linarith only [(abs_le.mp herror).1, hscale]

/-- `f₃(n) ≥ (1/6 - ε) n²` eventually, for every `ε > 0`. -/
theorem three_lower_eventually :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (_root_.Erdos588.numLinesWithPointsMax 3 n : ℝ) :=
  three_lower_of_sylvester sylvester_isBigO

end ErdosSwarm.Erdos588
