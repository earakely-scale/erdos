import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap9295.LargeEvent
import ErdosSwarm.Erdos530Gap9295.Rows
import ErdosSwarm.Erdos530Gap93.Width

/-!
# W: finite width of a retained final leaf for the 0.9295 row of Erdős #530

Gap93's `Width.lean` (Lemma 7 of `experiments/erdos530/upper-slope2/NOTES.md` §5) with the
constants of the four-fifths row (`Data.lean`, `Rows.lean`). The steps are:
* Wa `nearest_radius`: for `0 < b ≤ 4/5` a certified radius `n/240` (`300 ≤ n`, `2 ∣ n`) lies
  within `ρ = 1/240` of `1/b`.
* Wb `seed_width`: an independent subset of a final leaf's live set has at most `(1 + η/2) m`
  points, from `GroupWindow` with no outsiders at `θ = η/2` and the final rules.
* Wc `error_le`, `width_error`: packing the outsiders at `K₀ = 16`, `H = 6L√(m/R)` gives the
  error (7), `R(|S| + 2V + 2D)/M ≤ U₀/√R + U₁ + U₂ R`, now at `m₀ = 2^240` and `L = 2^44`.
* Wd `averaged_lower`: `ContinuousLower` at the even radii `n/240 ≥ 5/4`, summed over the
  outsiders.
* `width_of_bounds`: for `b ≥ 4/5` the error at `R = 1` is below `ξ² M` and G2 with the
  exclusion (2) rules the leaf out; for `b < 4/5` the budget (4) at the radius nearest `1/b`
  contradicts Wd, because `β - 2δ = 1/72000`, `ρ² = 1/57600` and `R ≥ 5/4` absorb the rounding
  loss.

The lemmas of Gap93's `WidthProof` that do not depend on the row constants (`matched_empty`,
`excess_le_quadruples`, `localWeight_nonneg`, `isoR_point`, `point_mem_host`, `resetMap`,
`matched_resetMap`, `iso_resetMap_mem`) are used unchanged.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap94 (Matched point)
open ErdosSwarm.Erdos530Gap103 (iso isoR)
open ErdosSwarm.Erdos530Gap96 (diffCount progCount)
open ErdosSwarm.Erdos530Gap93 (Thresholds leavesT FinalRules IncidencePacking GroupWindow capA
  capC excess budgetLHS W localWeight loss4 mapShift group live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap93.WidthProof (matched_empty excess_le_quadruples localWeight_nonneg
  isoR_point point_mem_host resetMap matched_resetMap iso_resetMap_mem)

noncomputable section

namespace WidthProof

/-- Wa. The closest multiple of `1/120` to `1/b`, as a certified radius `n/240`. -/
theorem nearest_radius {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 4 / 5) :
    ∃ n : ℕ, 300 ≤ n ∧ 2 ∣ n ∧ |(n : ℝ) / 240 - 1 / b| ≤ rho := by
  let k := ⌊120 / b + 1 / 2⌋₊
  have hu : (150 : ℝ) ≤ 120 / b := (le_div_iff₀ hb).mpr (by linarith)
  have hlo : (k : ℝ) ≤ 120 / b + 1 / 2 := Nat.floor_le (by positivity)
  have hhi : 120 / b + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 150 ≤ k := Nat.le_floor (by push_cast; linarith)
  refine ⟨2 * k, by omega, dvd_mul_right _ _, ?_⟩
  rw [abs_le]
  push_cast
  unfold rho
  rw [show 120 / b = 120 * (1 / b) by ring] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

/-- Wb. Seed width: `|S| ≤ (1 + η/2) m` for an independent subset of a final leaf's live set,
from `GroupWindow` with no outsiders at `θ = η/2`. -/
theorem seed_width (hr : FinalRules) (hg : GroupWindow) {M : ℕ} (hm : LargeHost M)
    {C : Finset ℕ} (hC : C ⊆ host M) (hcard : (C.card : ℝ) ≤ capA * m M) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final lastLevel)) {S : Finset ℕ} (hSU : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) : (S.card : ℝ) ≤ (1 + eta / 2) * m M := by
  have hLC := live_subset_of_mem_leavesT hP
  have hSC : S ⊆ C := hSU.trans hLC
  have hS : S ⊆ host M := hSC.trans hC
  have hm0 : 0 < m M := lt_of_lt_of_le (by positivity) hm
  have hM0 : 0 < M := Nat.cast_pos.mp (Real.sqrt_pos.mp hm0)
  have hMm : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hL : 1024 ≤ lastLevel := by norm_num [lastLevel]
  have hQ := hr.quadruples hL hP hSU
  have hV := excess_le_quadruples M (subset_refl S) hind
  have hSc : (S.card : ℝ) ≤ capA * m M :=
    le_trans (by exact_mod_cast card_le_card hSC) hcard
  have hθ : (0 : ℝ) < eta / 2 := by norm_num [eta]
  have hw := (hg hM0 hS (empty_subset _) (disjoint_empty_left S) (matched_empty S)).1
    (false, 0) (eta / 2) hθ
  simp only [group, filter_empty, card_empty, Nat.cast_zero, mul_zero, add_zero,
    empty_product, empty_sdiff] at hw
  -- E ≤ |S| (5 + 12288 L³) ≤ A m (5 + 12288 L³) ≤ θ² m².
  have hnum : capA * (5 + 12288 * (lastLevel : ℝ) ^ 3) ≤ (eta / 2) ^ 2 * 2 ^ 240 := by
    norm_num [capA, lastLevel, eta]
  have hm' : (2 : ℝ) ^ 240 ≤ m M := hm
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (lastLevel : ℝ) ^ 3 := by positivity
  have hA : (0 : ℝ) ≤ capA := by norm_num [capA]
  generalize eta / 2 = θ at hw hθ hnum ⊢
  rw [hMm] at hw
  generalize (lastLevel : ℝ) ^ 3 = L at hQ hnum hL0
  generalize ((edgeFreeQuadruples P.graph S).card : ℝ) = Q at hQ hV
  generalize excess M S = V at hV hw
  generalize (S.card : ℝ) = s at hQ hV hSc hw hs0 ⊢
  generalize m M = μ at hm' hm0 hSc hw ⊢
  have h1 : s + 2 * V ≤ s * (5 + 12288 * L) := by linarith only [hV, hQ]
  have h2 : s * (5 + 12288 * L) ≤ capA * μ * (5 + 12288 * L) :=
    mul_le_mul_of_nonneg_right hSc (by linarith only [hL0])
  have h3 : capA * μ * (5 + 12288 * L) ≤ θ ^ 2 * 2 ^ 240 * μ := by
    have := mul_le_mul_of_nonneg_left hnum hm0.le
    linarith only [this]
  have h4 : θ ^ 2 * 2 ^ 240 * μ ≤ θ ^ 2 * μ * μ := by
    have := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ θ ^ 2 * μ)
    linarith only [this]
  have hpos : 0 < θ * μ ^ 2 := by positivity
  have h5 : (s + 2 * V) / (θ * μ ^ 2) ≤ θ := by
    rw [div_le_iff₀ hpos]
    nlinarith only [h1, h2, h3, h4]
  have h6 : (1 + θ) * μ ^ 2 * (1 + (s + 2 * V) / (θ * μ ^ 2)) ≤ ((1 + θ) * μ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left h5 1)
      (by positivity : (0 : ℝ) ≤ (1 + θ) * μ ^ 2)
    nlinarith only [this]
  have hT : 0 ≤ (1 + θ) * μ := by positivity
  exact (pow_le_pow_iff_left₀ hs0 hT two_ne_zero).mp (hw.trans h6)

/- ## Wc: the incidence error at `K₀ = 16`, `H = 6L√(m/R)` -/

/-- Wc arithmetic: with `x = √m`, `y = √R`, the packing loss at `K₀ = 16`, `H = 6L x/y`
gives `R(|S| + 2V + 2D)/M ≤ U₀/√R + U₁ + U₂ R`. -/
theorem error_le {x y s n V D P Q : ℝ} (hx : 2 ^ 120 ≤ x) (hy : 1 ≤ y)
    (hs : s ≤ capC * x ^ 2) (hn0 : 0 ≤ n) (hn : n * y ^ 2 ≤ capC * x ^ 2)
    (hV : V ≤ 2 * (s + 3 * (1024 * s * (lastLevel : ℝ) ^ 3)))
    (hD : D ≤ loss4 n lastLevel 16 capJ (6 * lastLevel * (x / y)) P Q)
    (hP0 : 0 ≤ P) (hP : P ^ 2 ≤ 39 * (capA * x ^ 2) ^ 3 * lastLevel)
    (hQ : Q ≤ 1024 * (capA * x ^ 2) * (lastLevel : ℝ) ^ 3) :
    y ^ 2 * (s + 2 * V + 2 * D) / (x ^ 2) ^ 2 ≤ errU0 / y + errU1 + errU2 * y ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hx2 : (2 : ℝ) ^ 240 ≤ x ^ 2 := by
    calc (2 : ℝ) ^ 240 = (2 ^ 120) ^ 2 := by norm_num
      _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hx4 : 0 < (x ^ 2) ^ 2 := by positivity
  set L : ℝ := (lastLevel : ℝ) with hL
  have hLv : L = 2 ^ 44 := by norm_num [hL, lastLevel]
  have hL0 : 0 < L := by rw [hLv]; norm_num
  have hJ : capJ = 32 * L ^ 2 + 8 * L := rfl
  have hJ0 : 0 < capJ := by rw [hJ]; positivity
  have hC0 : (0 : ℝ) < capC := by norm_num [capC]
  have hA0 : (0 : ℝ) < capA := by norm_num [capA]
  -- P ≤ 17 √L x³ with √L = 3 · 2^13.
  have hP' : P ≤ 17 * 2 ^ 22 * x ^ 3 := by
    have hc : 0 ≤ 17 * (2 ^ 22 : ℝ) * x ^ 3 := by positivity
    refine (pow_le_pow_iff_left₀ hP0 hc two_ne_zero).mp (hP.trans ?_)
    have e1 : 39 * (capA * x ^ 2) ^ 3 * L = (39 * capA ^ 3 * L) * x ^ 6 := by ring
    have e2 : (17 * (2 ^ 22 : ℝ) * x ^ 3) ^ 2 = (17 * 2 ^ 22) ^ 2 * x ^ 6 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by rw [hLv]; norm_num [capA]) (by positivity)
  set H : ℝ := 6 * L * (x / y) with hH
  have hH0 : 0 < H := by positivity
  have hD' : D ≤ 2 * 16 ^ 2 * n ^ 2 * capJ / H + n * L * (1 + 300 * capJ) + n * L * (2 * H) +
      48 * P + 100 * Q := by
    unfold loss4 at hD; linarith only [hD]
  -- (1) the multiply-assigned term
  have t1 : y ^ 2 * (2 * (2 * 16 ^ 2 * n ^ 2 * capJ / H)) / (x ^ 2) ^ 2 ≤
      1024 * capC ^ 2 * capJ / (6 * L) / 2 ^ 120 / y := by
    have hny : (n * y ^ 2) ^ 2 ≤ (capC * x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn 2
    have e : y ^ 2 * (2 * (2 * 16 ^ 2 * n ^ 2 * capJ / H)) / (x ^ 2) ^ 2 =
        1024 * capJ / (6 * L) * ((n * y ^ 2) ^ 2 / (x ^ 5 * y)) := by
      rw [hH]; field_simp; ring
    rw [e]
    calc 1024 * capJ / (6 * L) * ((n * y ^ 2) ^ 2 / (x ^ 5 * y))
        ≤ 1024 * capJ / (6 * L) * ((capC * x ^ 2) ^ 2 / (x ^ 5 * y)) := by gcongr
      _ = 1024 * capC ^ 2 * capJ / (6 * L) / x / y := by field_simp
      _ ≤ _ := by gcongr
  -- (2) the light-incidence term
  have t2 : y ^ 2 * (2 * (n * L * (1 + 300 * capJ))) / (x ^ 2) ^ 2 ≤
      2 * capC * L * (1 + 300 * capJ) / 2 ^ 240 := by
    rw [div_le_iff₀ hx4]
    have h1 : n * y ^ 2 * (2 * L * (1 + 300 * capJ)) ≤ capC * x ^ 2 * (2 * L * (1 + 300 * capJ)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h2 : capC * x ^ 2 * (2 * L * (1 + 300 * capJ)) * 2 ^ 240 ≤
        capC * x ^ 2 * (2 * L * (1 + 300 * capJ)) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx2 (by positivity)
    have e : 2 * capC * L * (1 + 300 * capJ) / 2 ^ 240 * (x ^ 2) ^ 2 =
        capC * x ^ 2 * (2 * L * (1 + 300 * capJ)) * x ^ 2 / 2 ^ 240 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith only [h1, h2]
  -- (3) the 2H term
  have t3 : y ^ 2 * (2 * (n * L * (2 * H))) / (x ^ 2) ^ 2 ≤ 24 * capC * L ^ 2 / 2 ^ 120 / y := by
    have e : y ^ 2 * (2 * (n * L * (2 * H))) / (x ^ 2) ^ 2 =
        24 * L ^ 2 * (n * y ^ 2) / (x ^ 3 * y) := by
      rw [hH]; field_simp; ring
    rw [e]
    calc 24 * L ^ 2 * (n * y ^ 2) / (x ^ 3 * y) ≤ 24 * L ^ 2 * (capC * x ^ 2) / (x ^ 3 * y) := by
          gcongr
      _ = 24 * capC * L ^ 2 / x / y := by field_simp
      _ ≤ _ := by gcongr
  -- (4) the progression term
  have t4 : y ^ 2 * (2 * (48 * P)) / (x ^ 2) ^ 2 ≤ 96 * 17 * (1 / 2 ^ 98) * y ^ 2 := by
    rw [div_le_iff₀ hx4]
    have h1 : y ^ 2 * (2 * (48 * P)) ≤ y ^ 2 * (2 * (48 * (17 * 2 ^ 22 * x ^ 3))) := by
      gcongr
    have h2 : x ^ 3 * 2 ^ 120 ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx (by positivity)
    have h3 : (0 : ℝ) ≤ y ^ 2 := by positivity
    nlinarith only [h1, h2, h3]
  -- (5) the quadruple term
  have t5 : y ^ 2 * (2 * (100 * Q)) / (x ^ 2) ^ 2 ≤
      200 * 1024 * capA * L ^ 3 / 2 ^ 240 * y ^ 2 := by
    rw [div_le_iff₀ hx4]
    have h1 : y ^ 2 * (2 * (100 * Q)) ≤
        y ^ 2 * (2 * (100 * (1024 * (capA * x ^ 2) * L ^ 3))) := by gcongr
    have h2 : x ^ 2 * 2 ^ 240 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h3 : (0 : ℝ) ≤ y ^ 2 * capA * L ^ 3 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith only [h1, h4]
  -- (6)+(7) the seed and excess terms
  have t67 : y ^ 2 * (s + 2 * V) / (x ^ 2) ^ 2 ≤
      capC * (5 + 12288 * L ^ 3) / 2 ^ 240 * y ^ 2 := by
    rw [div_le_iff₀ hx4]
    have h0 : s + 2 * V ≤ s * (5 + 12288 * L ^ 3) := by nlinarith only [hV]
    have h1 : s * (5 + 12288 * L ^ 3) ≤ capC * x ^ 2 * (5 + 12288 * L ^ 3) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have h2 : x ^ 2 * 2 ^ 240 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h3 : (0 : ℝ) ≤ y ^ 2 * capC * (5 + 12288 * L ^ 3) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 : (0 : ℝ) ≤ y ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left (h0.trans h1) h5
    nlinarith only [h4, h6]
  -- Sum.
  have hsplit : y ^ 2 * (s + 2 * V + 2 * D) / (x ^ 2) ^ 2 ≤
      y ^ 2 * (s + 2 * V) / (x ^ 2) ^ 2 +
      y ^ 2 * (2 * (2 * 16 ^ 2 * n ^ 2 * capJ / H)) / (x ^ 2) ^ 2 +
      y ^ 2 * (2 * (n * L * (1 + 300 * capJ))) / (x ^ 2) ^ 2 +
      y ^ 2 * (2 * (n * L * (2 * H))) / (x ^ 2) ^ 2 +
      y ^ 2 * (2 * (48 * P)) / (x ^ 2) ^ 2 + y ^ 2 * (2 * (100 * Q)) / (x ^ 2) ^ 2 := by
    simp only [← add_div]
    apply div_le_div_of_nonneg_right _ hx4.le
    have h5 : (0 : ℝ) ≤ y ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hD' h5]
  have hU0 : errU0 = (1024 * capC ^ 2 * capJ / (6 * L) + 24 * capC * L ^ 2) / 2 ^ 120 := by
    rw [errU0, sqrt_m0]
  have hU1 : errU1 = 2 * capC * L * (1 + 300 * capJ) / 2 ^ 240 := rfl
  have hU2 : errU2 = 96 * 17 * (1 / 2 ^ 98) + (208 * 1024 * capA * L ^ 3 + capC) / 2 ^ 240 := by
    rw [errU2, sqrt_level]
  have hcoef : capC * (5 + 12288 * L ^ 3) / 2 ^ 240 + 200 * 1024 * capA * L ^ 3 / 2 ^ 240 ≤
      (208 * 1024 * capA * L ^ 3 + capC) / 2 ^ 240 := by
    rw [hLv]; norm_num [capA, capC]
  have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
  have hc := mul_le_mul_of_nonneg_right hcoef hy2
  rw [hU0, hU1, hU2, add_div (1024 * capC ^ 2 * capJ / (6 * L)), add_div _ _ y]
  nlinarith only [hsplit, t1, t2, t3, t4, t5, t67, hc]

/-- Wc. Pack the outsiders of a final leaf with `K₀ = 16`, `H = 6L√(m/R)`: the error of the
window and budget inequalities satisfies `R E / M ≤ U₀/√R + U₁ + U₂ R`. -/
theorem width_error (hr : FinalRules) (hp : IncidencePacking) {M : ℕ} (hm : LargeHost M)
    {C : Finset ℕ} (hcard : (C.card : ℝ) ≤ capA * m M) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final lastLevel)) {S B : Finset ℕ} (hSU : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) (hB : B ⊆ P.live \ S) {R : ℝ} (hR : 1 ≤ R)
    (hRm : 128 * R ≤ m M) (hs : (S.card : ℝ) ≤ capC * m M)
    (hn : (B.card : ℝ) * R ≤ capC * m M) :
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      R * ((S.card : ℝ) + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / M ≤
        errU0 / Real.sqrt R + errU1 + errU2 * R := by
  have hL : 1024 ≤ lastLevel := by norm_num [lastLevel]
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hm' : (2 : ℝ) ^ 240 ≤ m M := hm
  have hR0 : 0 ≤ R := by linarith
  have hRm' : R ≤ m M := by linarith
  set x := Real.sqrt (m M) with hxdef
  set y := Real.sqrt R with hydef
  have hxx : x ^ 2 = m M := Real.sq_sqrt hm0
  have hyy : y ^ 2 = R := Real.sq_sqrt hR0
  have hMm : (M : ℝ) = (x ^ 2) ^ 2 := by
    rw [hxx]; exact (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hx : (2 : ℝ) ^ 120 ≤ x :=
    Real.le_sqrt_of_sq_le ((by norm_num : ((2 : ℝ) ^ 120) ^ 2 = 2 ^ 240).trans_le hm')
  have hy : 1 ≤ y := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact hR)
  have hy0 : 0 < y := by linarith
  have hyx : y ≤ x := Real.sqrt_le_sqrt hRm'
  have hxy : 1 ≤ x / y := (one_le_div hy0).mpr hyx
  have hLr : (1024 : ℝ) ≤ lastLevel := by exact_mod_cast hL
  have hH1 : (1 : ℝ) ≤ 6 * lastLevel * (x / y) := by nlinarith only [hxy, hLr]
  have hBy : (B.card : ℝ) * y ^ 2 ≤ capC * x ^ 2 := by rw [hyy, hxx]; exact hn
  have hJ := hr.reps hL hP hSU hind
  have hpack : (16 : ℝ) * B.card * (32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel) / (16 - 1) ≤
      (6 * lastLevel * (x / y)) ^ 2 := by
    have hH2 : (6 * (lastLevel : ℝ) * (x / y)) ^ 2 = 36 * (lastLevel : ℝ) ^ 2 * x ^ 2 / y ^ 2 := by
      field_simp; ring
    have hnum : 16 * capC * (32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel) ≤ 540 * (lastLevel : ℝ) ^ 2 := by
      norm_num [capC, lastLevel]
    rw [hH2, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hBy
      (by positivity : (0 : ℝ) ≤ 16 * (32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel) / 15)
    have h2 := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ x ^ 2)
    nlinarith only [h1, h2]
  obtain ⟨A, g, hmat, hD⟩ := hp hSU hind hB hJ (hr.degree hL hP) (by norm_num : (1 : ℝ) < 16)
    hH1 hpack
  refine ⟨A, g, hmat, ?_⟩
  have hLC := live_subset_of_mem_leavesT hP
  have hlive : (P.live.card : ℝ) ≤ capA * m M :=
    le_trans (by exact_mod_cast card_le_card hLC) hcard
  have hV : excess M S ≤ 2 * (S.card + 3 * (1024 * S.card * (lastLevel : ℝ) ^ 3)) := by
    have h1 := excess_le_quadruples M (subset_refl S) hind
    have h2 := hr.quadruples hL hP hSU
    linarith only [h1, h2]
  have h1024 : 1024 * (lastLevel : ℝ) ^ 2 ≤ capA * m M := by
    have := width_row.2.2.2.2.2.1
    have hA : (0 : ℝ) ≤ capA := by norm_num [capA]
    nlinarith only [this, mul_le_mul_of_nonneg_left hm' hA]
  have hPb : (progCount P.live : ℝ) ^ 2 ≤ 39 * (capA * x ^ 2) ^ 3 * lastLevel := by
    rw [hxx]; exact hr.progressions hL hP (subset_refl _) hlive h1024
  have hQb : ((edgeFreeQuadruples P.graph P.live).card : ℝ) ≤
      1024 * (capA * x ^ 2) * (lastLevel : ℝ) ^ 3 := by
    have h := hr.quadruples hL hP (subset_refl P.live)
    rw [hxx]
    have hL3 : (0 : ℝ) ≤ 1024 * (lastLevel : ℝ) ^ 3 := by positivity
    nlinarith only [h, mul_le_mul_of_nonneg_left hlive hL3]
  have key := error_le (s := S.card) (D := ((B ×ˢ S) \ A).card) hx hy
    (by rw [hxx]; exact hs) (Nat.cast_nonneg _) hBy hV hD (Nat.cast_nonneg _) hPb hQb
  rw [hyy, ← hMm] at key
  exact key

/- ## Wd: the averaged grid lower bound -/

/-- Wd. `ContinuousLower` for the measure `μ / v` (mass `R/(m v)` at every seed point),
multiplied by `v²` and averaged over the outsiders: the left side of (4) is at least
`2 v R |S|/m - v² (R - β)`. -/
theorem averaged_lower (hc : ContinuousLower) {M n : ℕ} (hn : 300 ≤ n) (h2 : 2 ∣ n)
    {S B : Finset ℕ} (hS : S ⊆ host M) (hB : B ⊆ host M) {g : ℕ → Bool × ℤ}
    (himg : ∀ u ∈ B, ∃ a ∈ host M, iso (g u) (u : ℤ) = (a : ℤ)) {v : ℝ} (hv : 0 < v)
    (hm0 : 0 < m M) (hvB : v ≤ (n : ℝ) / 240 * B.card / m M) :
    2 * v * ((n : ℝ) / 240) * S.card / m M - v ^ 2 * ((n : ℝ) / 240 - beta) ≤
      budgetLHS M ((n : ℝ) / 240) S B g := by
  set R : ℝ := (n : ℝ) / 240 with hR
  have hR0 : 0 ≤ R := by positivity
  have hBpos : (0 : ℝ) < B.card := by
    by_contra h
    push Not at h
    have h0 : (B.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, mul_zero, zero_div] at hvB
    linarith
  set μ := m M
  set SW := ∑ a ∈ S, ∑ b ∈ S, W (point M R a - point M R b)
  set Lu : ℕ → ℝ := fun u => ∑ a ∈ S,
    localWeight R (g u).1 (mapShift M R (g u)) (point M R u) (point M R a)
  have hLu : ∀ u, 0 ≤ Lu u := fun u => sum_nonneg fun a _ => localWeight_nonneg _ _ _ _ _
  have hX : 0 ≤ ∑ u ∈ B, Lu u := sum_nonneg fun u _ => hLu u
  set lhs := 2 * v * R * S.card / μ - v ^ 2 * (R - beta)
  -- One outsider.
  have hone : ∀ u ∈ B, lhs ≤ (R / μ) ^ 2 * SW + v * (R / μ) * Lu u := by
    intro u hu
    obtain ⟨a, ha, he⟩ := himg u hu
    have hy := point_mem_host hR0 (hB hu)
    have himg' : isoR (g u).1 (mapShift M R (g u)) (point M R u) ∈ Set.Icc 0 R := by
      rw [isoR_point, he]
      exact point_mem_host hR0 ha
    have h := hc n hn h2 (point M R u) hy (g u).1 (mapShift M R (g u)) himg' S
      (fun j => point M R j) (fun _ => R / (μ * v))
      (fun j hj => point_mem_host hR0 (hS hj)) (fun _ _ => by positivity)
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← hR] at h
    calc lhs = v ^ 2 * (2 * (S.card * (R / (μ * v))) - R + beta) := by
          simp only [lhs]; field_simp; ring
      _ ≤ v ^ 2 * (R / (μ * v) * (R / (μ * v)) * SW + R / (μ * v) * Lu u) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg v)
      _ = (R / μ) ^ 2 * SW + v * (R / μ) * Lu u := by field_simp
  -- Sum over the outsiders.
  have hsum : (B.card : ℝ) * lhs ≤
      B.card * ((R / μ) ^ 2 * SW) + v * (R / μ) * ∑ u ∈ B, Lu u := by
    calc (B.card : ℝ) * lhs = ∑ u ∈ B, lhs := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ B, ((R / μ) ^ 2 * SW + v * (R / μ) * Lu u) := sum_le_sum hone
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have hvX : v * (R / μ) * ∑ u ∈ B, Lu u ≤ B.card * ((R / μ) ^ 2 * ∑ u ∈ B, Lu u) := by
    have := mul_le_mul_of_nonneg_right hvB (by positivity : 0 ≤ (R / μ) * ∑ u ∈ B, Lu u)
    calc v * (R / μ) * ∑ u ∈ B, Lu u = v * ((R / μ) * ∑ u ∈ B, Lu u) := by ring
      _ ≤ R * B.card / μ * ((R / μ) * ∑ u ∈ B, Lu u) := this
      _ = _ := by ring
  show lhs ≤ (R / μ) ^ 2 * (SW + ∑ u ∈ B, Lu u)
  have hfin : (B.card : ℝ) * lhs ≤ B.card * ((R / μ) ^ 2 * (SW + ∑ u ∈ B, Lu u)) := by
    linarith only [hsum, hvX]
  exact le_of_mul_le_mul_left hfin hBpos

end WidthProof

open WidthProof in
/-- W. Lemma 7 (slope2 §5): every retained final leaf has width below `(1 + η) m`. With a
maximum independent set `S` of the live set (`|S| = x m`, `x ≤ 1 + η/2` by Wb and
`x ≥ κ - f ≥ 1 - δ + η` by the record), a failing leaf has `⌈b m⌉` outsiders, where
`x = 1 + η - δ b` and `η/(2δ) ≤ b ≤ 1`. For `b ≥ 4/5` the error at `R = 1` is below `ξ² M`,
and G2 with the exclusion (2) rules the leaf out. For `b < 4/5` the budget (4) at the radius
nearest `1/b` contradicts the averaged lower bound (5), since `β - 2δ = 1/72000`,
`ρ² = 1/57600` and `R ≥ 5/4` absorb the rounding loss `R (R b - 1)² ≤ R b² ρ²`. -/
theorem width_of_bounds (_hr : FinalRules) (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_ht : TransferBudget) (_hc : ContinuousLower)
    (_hw : type_of% @width_row) : FiniteWidth := by
  intro M hm C hC hcard P hP a hret
  by_contra hfail
  push Not at hfail
  obtain ⟨-, hw2, hw3, hw4, hw5, -, hw7⟩ := _hw
  obtain ⟨S, hSU, hSind, hScard⟩ := Erdos530Gap78.exists_indep_card_eq P.graph P.live
  have hSa : (S.card : ℝ) = a := by rw [hScard]
  have hret' : (target M : ℝ) ≤ P.fixed.card + S.card := by rw [hSa]; exact hret
  have hkeep : P ∈ retainedLeaves M C :=
    mem_filter.mpr ⟨hP, by rw [← hScard]; exact_mod_cast hret'⟩
  rw [← hSa] at hfail
  have hF := (retained_leaf_bounds _hr hm hcard hkeep).2.2
  have hSw := seed_width _hr _hg hm hC hcard hP hSU hSind
  -- The scale.
  have hm' : (2 : ℝ) ^ 240 ≤ m M := hm
  have hm0 : 0 < m M := lt_of_lt_of_le (by positivity) hm'
  have hM0 : 0 < M := Nat.cast_pos.mp (Real.sqrt_pos.mp hm0)
  have hMm : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hδ : (delta : ℝ) = 97951 / 720000 := rfl
  have hδ0 : (0 : ℝ) < delta := by rw [hδ]; norm_num
  have hη : (0 : ℝ) < eta := by norm_num [eta]
  -- `|S| ≥ (κ - f) m ≥ (1 - δ + η) m`.
  have htarget : kappa * m M ≤ (target M : ℝ) := by
    simpa only [target, seedSize, sub_sub_cancel] using Nat.le_ceil (kappa * m M)
  have hSlo : (1 - (delta : ℝ) + eta) * m M ≤ S.card := by
    have h1 : (q + eta) * m M ≤ (kappa - finalFrac) * m M :=
      mul_le_mul_of_nonneg_right hw4 hm0.le
    rw [q] at h1
    linarith only [h1, htarget, hret', hF]
  -- The outsider fraction `b` with `|S| = (1 + η - δ b) m`.
  obtain ⟨b, hsb⟩ : ∃ b : ℝ, (S.card : ℝ) = (1 + eta - (delta : ℝ) * b) * m M :=
    ⟨(1 + eta - S.card / m M) / delta, by field_simp; ring⟩
  have hδb : (delta : ℝ) * b * m M = (1 + eta) * m M - S.card := by rw [hsb]; ring
  have hb1 : b ≤ 1 := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hδ0) hm0
    linarith only [this, hδb, hSlo]
  have hδb_lo : eta / 2 ≤ (delta : ℝ) * b := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h hm0
    linarith only [this, hδb, hSw]
  have hb0 : 0 < b := pos_of_mul_pos_right (by linarith only [hδb_lo, hη]) hδ0.le
  have hUS : ((P.live \ S).card : ℝ) = P.live.card - S.card := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast card_sdiff_add_card_eq_card hSU
  have hgap : b * m M ≤ ((P.live \ S).card : ℝ) := by
    rw [hUS]
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left h hδ0
    linarith only [this, hδb, hfail]
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hgap)
  have hbB : b * m M ≤ B.card := by rw [hBcard]; exact Nat.le_ceil _
  have hBlt : (B.card : ℝ) < b * m M + 1 := by
    rw [hBcard]; exact Nat.ceil_lt_add_one (mul_pos hb0 hm0).le
  have hLC := live_subset_of_mem_leavesT hP
  have hShost : S ⊆ host M := (hSU.trans hLC).trans hC
  have hBhost : B ⊆ host M := (hBsub.trans sdiff_subset).trans (hLC.trans hC)
  have hBS : Disjoint B S := disjoint_of_subset_left hBsub sdiff_disjoint
  have hsC : (S.card : ℝ) ≤ capC * m M :=
    hSw.trans (mul_le_mul_of_nonneg_right (by norm_num [eta, capC]) hm0.le)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  rcases lt_or_ge b (4 / 5) with hb45 | hb45
  · -- The budget (4) against the lower bound (5) at the radius nearest `1/b`.
    obtain ⟨n, hn300, hn2, hnr⟩ := nearest_radius hb0 hb45.le
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (n : ℝ) / 240 := ⟨_, rfl⟩
    rw [← hR, abs_le] at hnr
    have hR54 : (5 / 4 : ℝ) ≤ R := by
      have : (300 : ℝ) ≤ n := by exact_mod_cast hn300
      rw [hR, le_div_iff₀ (by norm_num)]
      linarith only [this]
    have hR1 : 1 ≤ R := by linarith only [hR54]
    have hR0 : 0 < R := by linarith only [hR54]
    have hinvb : 1 / b ≤ 2 * (delta : ℝ) / eta := by
      rw [div_le_div_iff₀ hb0 hη]; linarith only [hδb_lo]
    have hRmax : R ≤ maxRadius := by rw [maxRadius]; linarith only [hnr.2, hinvb]
    have hRm : 128 * R ≤ m M := by linarith only [hRmax, hw5, hm']
    have hρ : (0 : ℝ) ≤ rho := by norm_num [rho]
    have hv_lo : 1 - rho ≤ R * b := by
      have h1 : (1 / b - rho) * b ≤ R * b :=
        mul_le_mul_of_nonneg_right (by linarith only [hnr.1]) hb0.le
      rw [sub_mul, one_div_mul_cancel hb0.ne'] at h1
      nlinarith only [h1, hb1, hρ]
    have hv_hi : R * b ≤ 1 + rho := by
      have h1 : R * b ≤ (1 / b + rho) * b :=
        mul_le_mul_of_nonneg_right (by linarith only [hnr.2]) hb0.le
      rw [add_mul, one_div_mul_cancel hb0.ne'] at h1
      nlinarith only [h1, hb1, hρ]
    have hv0 : 0 < R * b := mul_pos hR0 hb0
    have hloss : (R * b - 1) ^ 2 ≤ rho ^ 2 * b ^ 2 := by
      have h1 : (R - 1 / b) ^ 2 ≤ rho ^ 2 := sq_le_sq' (by linarith only [hnr.1]) hnr.2
      have h2 : R * b - 1 = b * (R - 1 / b) := by
        rw [mul_sub, mul_one_div_cancel hb0.ne']; ring
      rw [h2, mul_pow, mul_comm (rho ^ 2)]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    have hn : (B.card : ℝ) * R ≤ capC * m M := by
      have h1 : (B.card : ℝ) * R ≤ (b * m M + 1) * R :=
        mul_le_mul_of_nonneg_right hBlt.le hR0.le
      have h3 : (R * b) * m M ≤ (1 + rho) * m M := mul_le_mul_of_nonneg_right hv_hi hm0.le
      have h4 : (1 + rho + xi) * m M ≤ capC * m M := mul_le_mul_of_nonneg_right hw7.le hm0.le
      have hR1024 : 1024 * maxRadius ≤ 2 ^ 240 := by
        rw [maxRadius, hδ]; norm_num [eta, rho]
      have hRx : R ≤ xi * m M := by unfold xi; linarith only [hRmax, hR1024, hm']
      linarith only [h1, h3, h4, hRx]
    obtain ⟨A, g, hmat, herr⟩ := width_error _hr _hp hm hcard hP hSU hSind hBsub hR1 hRm hsC hn
    have hbud := _ht hM0 hn300 hn2 hShost hBhost hBS (matched_resetMap hmat)
    have hvB : R * b ≤ R * B.card / m M := by
      rw [le_div_iff₀ hm0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbB hR0.le
    have hlow := averaged_lower _hc hn300 hn2 hShost hBhost
      (fun u hu => iso_resetMap_mem hShost g (hBhost hu)) hv0 hm0 (by rw [← hR]; exact hvB)
    rw [← hR] at hlow hbud
    -- The error side: `W₀ R² E/M < 2 (1 - ρ) η R`.
    set E : ℝ := (S.card : ℝ) + 2 * excess M S + 2 * (((B ×ˢ S) \ A).card : ℝ) with hE
    have hU0 : 0 ≤ errU0 := by unfold errU0 capJ capC; positivity
    have hU2 : 0 ≤ errU2 := by unfold errU2 capA capC; positivity
    have hW0 : 0 < W 0 := by rw [Erdos530Gap93.W_zero]; norm_num
    have hsq : errU0 / Real.sqrt R ≤ errU0 / Real.sqrt (5 / 4) :=
      div_le_div_of_nonneg_left hU0 (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hR54)
    have hT : R * E / M ≤ errU0 / Real.sqrt (5 / 4) + errU1 + errU2 * maxRadius := by
      have := mul_le_mul_of_nonneg_left hRmax hU2
      linarith only [herr, hsq, this]
    have hWT : W 0 * R ^ 2 * E / M ≤
        W 0 * R * (errU0 / Real.sqrt (5 / 4) + errU1 + errU2 * maxRadius) := by
      have e : W 0 * R ^ 2 * E / M = W 0 * R * (R * E / M) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hT (mul_pos hW0 hR0).le
    have hlt := mul_lt_mul_of_pos_left hw3 hR0
    -- The lower side exceeds `R` by at least `2 v R η` with `v = R b ≥ 1 - ρ`.
    have hβ : beta - 2 * (delta : ℝ) = 1 / 72000 := by rw [hδ]; norm_num [beta]
    have hρ2 : rho ^ 2 = 1 / 57600 := by norm_num [rho]
    have hkey : R * (R * b - 1) ^ 2 ≤ (R * b) ^ 2 * (beta - 2 * delta) := by
      rw [hβ]
      have h1 : R * (R * b - 1) ^ 2 ≤ R * (rho ^ 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left hloss hR0.le
      rw [hρ2] at h1
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR54 hb0.le) hv0.le
      linarith only [h1, h3]
    have hx : 2 * (R * b) * R * (S.card : ℝ) / m M = 2 * (R * b) * R * (1 + eta - delta * b) := by
      rw [hsb]; field_simp
    have hvη := mul_le_mul_of_nonneg_left hv_lo (by positivity : (0 : ℝ) ≤ 2 * R * eta)
    rw [hx] at hlow
    nlinarith only [hlow, hbud, hWT, hlt, hkey, hvη]
  · -- `b ≥ 4/5`: the error at `R = 1` is below `ξ² M`, and G2 with (2) excludes the leaf.
    have hn1 : (B.card : ℝ) * 1 ≤ capC * m M := by
      have := mul_le_of_le_one_left hm0.le hb1
      rw [mul_one, capC]
      linarith only [hBlt, this, hm']
    obtain ⟨A, g, hmat, herr⟩ := width_error _hr _hp hm hcard hP hSU hSind hBsub le_rfl
      (by linarith only [hm']) hsC hn1
    simp only [Real.sqrt_one, div_one, one_mul, mul_one] at herr
    have hE : (S.card : ℝ) + 2 * excess M S + 2 * (((B ×ˢ S) \ A).card : ℝ) ≤ xi ^ 2 * M := by
      have := (div_le_iff₀ hMr).mp (herr.trans hw2.le)
      linarith only [this]
    obtain ⟨hg1, hg2⟩ := _hg hM0 hShost hBhost hBS hmat
    have hxi : (0 : ℝ) < xi := by norm_num [xi]
    have hgrp : ∀ τ : Bool × ℤ,
        ((group S B g τ).card : ℝ) ≤ 5 / 2 * ((1 + xi) * m M - S.card) := by
      intro τ
      have h1 := hg1 τ xi hxi
      have hfrac : ((S.card : ℝ) + 2 * excess M S + 2 * (((B ×ˢ S) \ A).card : ℝ)) / (xi * M) ≤
          xi := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hE]
      have h2 : ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g τ).card) ^ 2 ≤
          ((1 + xi) * m M) ^ 2 := by
        calc _ ≤ (1 + xi) * M * (1 + ((S.card : ℝ) + 2 * excess M S +
              2 * (((B ×ˢ S) \ A).card : ℝ)) / (xi * M)) := h1
          _ ≤ (1 + xi) * M * (1 + xi) := by gcongr
          _ = _ := by rw [hMm]; ring
      have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hg0 : (0 : ℝ) ≤ (group S B g τ).card := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have h3 := (pow_le_pow_iff_left₀ (by nlinarith only [hs2, hg0, hS0]) (by positivity)
        (by norm_num)).mp h2
      nlinarith only [h3, hs2, hg0]
    have h4 := hg2 _ hgrp
    have hex := _hx.2 b ⟨hb45, hb1⟩
    unfold groupT at hex
    -- `T(1 - δ b, b) ≤ T(x, b) ≤ (2M + E)/M`.
    have h1δb : 0 ≤ 1 - (delta : ℝ) * b := by
      have : (delta : ℝ) * b ≤ delta := by nlinarith only [hb1, hδ0]
      rw [hδ] at this ⊢; linarith only [this]
    have hc0 : 0 ≤ 9 / 2 * (1 + eta - (delta : ℝ) * b) - 5 / 2 * (1 + xi) := by
      have : (delta : ℝ) * b ≤ delta := by nlinarith only [hb1, hδ0]
      rw [hδ] at this ⊢; norm_num [eta, xi]; linarith only [this]
    have hgt : 0 < (1 + eta - (delta : ℝ) * b) ^ 2 +
        b * (9 / 2 * (1 + eta - (delta : ℝ) * b) - 5 / 2 * (1 + xi)) - (2 + xi ^ 2) := by
      nlinarith only [hex, mul_nonneg hη.le h1δb, mul_nonneg hb0.le hη.le, sq_nonneg eta]
    have hprod := mul_pos (pow_pos hm0 2) hgt
    have hBc := mul_le_mul_of_nonneg_right hbB (mul_nonneg hc0 hm0.le)
    rw [hsb, hMm] at h4
    rw [hsb, hMm] at hE
    nlinarith only [h4, hE, hBc, hprod]

end

end ErdosSwarm.Erdos530Gap9295
