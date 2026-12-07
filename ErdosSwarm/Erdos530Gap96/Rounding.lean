import ErdosSwarm.Erdos530Gap75.SeedLower
import ErdosSwarm.Erdos530Gap96.Charge

/-!
# Common rounding for the two-tent bound in Erdős #530

In Lemma 4 of `experiments/erdos530/upper-deletion-sharper/NOTES.md`, one uniform shift
rounds all atoms and the centre to the mesh of step `1/12`. Both tents are affine on each
mesh interval, so the mean rounded weight of each pair is its original weight.

`two_tent_of_grid` proves (9) conditional on the grid inequality at every centre.
`two_tent_of_charges` takes the potential and energy bounds (10) as its hypothesis.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset MeasureTheory
open ErdosSwarm.Erdos530Gap103 (sum_by_index tent_cell)
open ErdosSwarm.Erdos530Gap75 (integral_floor_sub intervalIntegrable_sum')

private theorem W96_mesh (j : ℤ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    W96 (((j : ℝ) + t) / 12) = (1 - t) * gridW j + t * gridW (j + 1) := by
  have shape (x : ℝ) : W96 (x / 12) =
      3 * max 0 (1 - |x| / ((1 : ℤ) : ℝ)) + 1 / 8 * max 0 (1 - |x| / ((72 : ℤ) : ℝ)) := by
    unfold W96 tent
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    push_cast
    ring_nf
  unfold gridW
  push_cast
  rw [shape, shape, shape, tent_cell (by norm_num : (0 : ℤ) < 1) j t ht₀ ht₁,
    tent_cell (by norm_num : (0 : ℤ) < 72) j t ht₀ ht₁]
  ring

/-- The mean grid weight of two points rounded with a common shift is their two-tent weight. -/
theorem integral_gridW_floor (x y : ℝ) :
    IntervalIntegrable (fun v : ℝ => gridW (⌊12 * x + v⌋ - ⌊12 * y + v⌋)) volume 0 1 ∧
    ∫ v in (0 : ℝ)..1, gridW (⌊12 * x + v⌋ - ⌊12 * y + v⌋) = W96 (x - y) := by
  obtain ⟨hint, hmean⟩ := integral_floor_sub gridW (12 * x) (12 * y)
  refine ⟨hint, ?_⟩
  rw [hmean, ← W96_mesh _ (Int.fract_nonneg _) (Int.fract_lt_one _).le, Int.floor_add_fract]
  congr 1
  ring

private theorem floor_mem_nodes {n : ℕ} {x v : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (n / 12))
    (hv : v ∈ Set.Ico (0 : ℝ) 1) : ⌊12 * x + v⌋ ∈ Icc (0 : ℤ) n := by
  refine mem_Icc.mpr ⟨Int.floor_nonneg.mpr (by linarith only [hx.1, hv.1]), ?_⟩
  rw [← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  linarith only [hx.2, hv.2]

/-- Apply the grid inequality at a fixed centre after collecting the atoms at each node. -/
private theorem bound_at_nodes (n : ℕ) (S : Finset ℕ) (J : ℕ → ℤ)
    (hJ : ∀ a ∈ S, J a ∈ Icc (0 : ℤ) n) (i : ℤ) {w : ℝ} (hw : 0 ≤ w)
    (hgrid : ∀ u : ℤ → ℝ, (∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j) →
      2 * ∑ j ∈ Icc (0 : ℤ) n, u j - n / 12 + 2 + 1 / 50 ≤
        gridForm n u u + 25 / 2 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j) :
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, gridW (J a - J b) + 25 / 2 * w * ∑ a ∈ S, gridW (i - J a) := by
  let u (j : ℤ) : ℝ := w * ((S.filter fun a => J a = j).card : ℝ)
  have collect (f : ℤ → ℝ) :
      ∑ j ∈ Icc (0 : ℤ) n, u j * f j = w * ∑ a ∈ S, f (J a) := by
    rw [sum_by_index S J hJ f, mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  have mass : ∑ j ∈ Icc (0 : ℤ) n, u j = S.card * w := by
    simpa [mul_comm w] using collect (fun _ => 1)
  have potential : ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j =
      w * ∑ a ∈ S, gridW (i - J a) := by
    rw [← collect (fun j => gridW (i - j))]
    exact sum_congr rfl fun j _ => by rw [← gridW_neg (i - j), neg_sub, mul_comm]
  have energy : gridForm n u u = w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, gridW (J a - J b) := by
    have row (j : ℤ) := collect (fun k => gridW (j - k))
    calc
      gridForm n u u =
          ∑ j ∈ Icc (0 : ℤ) n, u j * ∑ k ∈ Icc (0 : ℤ) n, u k * gridW (j - k) := by
            simp only [gridForm, mul_sum, mul_assoc]
      _ = w * ∑ a ∈ S, ∑ k ∈ Icc (0 : ℤ) n, u k * gridW (J a - k) := collect _
      _ = _ := by
        simp_rw [row]
        rw [← mul_sum, sq, mul_assoc]
  have h := hgrid u (fun j _ => mul_nonneg hw (Nat.cast_nonneg _))
  simpa only [mass, energy, potential, mul_assoc] using h

/-- The continuous two-tent bound (9), conditional on the grid inequality at every centre.
The plan takes `150 ≤ n`. Rounding works for every length satisfying the grid hypothesis. -/
theorem two_tent_of_grid (n : ℕ) (_hn : 150 ≤ n) (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Icc (0 : ℝ) (n / 12)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (n / 12))
    (hgrid : ∀ i ∈ Icc (0 : ℤ) n, ∀ u : ℤ → ℝ, (∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j) →
      2 * ∑ j ∈ Icc (0 : ℤ) n, u j - n / 12 + 2 + 1 / 50 ≤
        gridForm n u u + 25 / 2 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j) :
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) + 25 / 2 * w * ∑ a ∈ S, W96 (z - y a) := by
  let K (x t v : ℝ) := gridW (⌊12 * x + v⌋ - ⌊12 * t + v⌋)
  let row (x v : ℝ) := ∑ b ∈ S, K x (y b) v
  let energy (v : ℝ) := ∑ a ∈ S, row (y a) v
  have intRow (x : ℝ) : IntervalIntegrable (row x) volume 0 1 :=
    intervalIntegrable_sum' S fun b _ => (integral_gridW_floor x (y b)).1
  have intEnergy : IntervalIntegrable energy volume 0 1 :=
    intervalIntegrable_sum' S fun a _ => intRow (y a)
  have meanRow (x : ℝ) : ∫ v in (0 : ℝ)..1, row x v = ∑ b ∈ S, W96 (x - y b) := by
    unfold row
    rw [intervalIntegral.integral_finsetSum (f := fun b => K x (y b)) fun b _ =>
      (integral_gridW_floor x (y b)).1]
    exact sum_congr rfl fun b _ => (integral_gridW_floor x (y b)).2
  have meanEnergy : ∫ v in (0 : ℝ)..1, energy v = ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) := by
    unfold energy
    rw [intervalIntegral.integral_finsetSum (f := fun a => row (y a)) fun a _ => intRow (y a)]
    exact sum_congr rfl fun a _ => meanRow (y a)
  calc
    _ = ∫ _v in (0 : ℝ)..1, 2 * (S.card * w) - n / 12 + 2 + 1 / 50 := by simp
    _ ≤ ∫ v in (0 : ℝ)..1, w ^ 2 * energy v + 25 / 2 * w * row z v := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
        ((intEnergy.const_mul _).add ((intRow z).const_mul _))
      intro v hv
      have hshift : v ∈ Set.Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      exact bound_at_nodes n S (fun a => ⌊12 * y a + v⌋)
        (fun a ha => floor_mem_nodes (hy a ha) hshift) _ hw
        (hgrid _ (floor_mem_nodes hz hshift))
    _ = _ := by
      rw [intervalIntegral.integral_add (intEnergy.const_mul _) ((intRow z).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, meanEnergy, meanRow]

/-- The continuous two-tent bound (9), conditional on charges satisfying (10) at every centre. -/
theorem two_tent_of_charges (n : ℕ) (hn : 150 ≤ n) (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hy : ∀ a ∈ S, y a ∈ Set.Icc (0 : ℝ) (n / 12)) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (n / 12))
    (hcert : ∀ i ∈ Icc (0 : ℤ) n, ∃ c : ℤ → ℝ,
      (∀ j ∈ Icc (0 : ℤ) n, 1 ≤ gridPot n c j + 25 / 4 * gridW (j - i)) ∧
      gridForm n c c ≤ n / 12 - 2 - 1 / 50) :
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) + 25 / 2 * w * ∑ a ∈ S, W96 (z - y a) := by
  apply two_tent_of_grid n hn S y hw hy hz
  intro i hi u hu
  obtain ⟨c, hpot, henergy⟩ := hcert i hi
  exact charge_inequality_of_energy n i c u hu hpot henergy

end ErdosSwarm.Erdos530Gap96
