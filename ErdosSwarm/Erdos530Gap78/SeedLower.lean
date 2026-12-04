import ErdosSwarm.Erdos530Gap78.Rounding
import ErdosSwarm.Erdos530Gap78.Energy
import ErdosSwarm.Erdos530Gap78.Charging
import ErdosSwarm.Erdos530Gap78.Cover
import ErdosSwarm.Erdos530Gap78.Host
import ErdosSwarm.Erdos530Gap103.SeedLower

/-!
# From the grid inequality to the seed lower bound (77/78 plan, briefs A3b-4 and A3c)

`GridLowerUpTo top` is the statement of `grid_lower` of `Plan.lean` (inequality (3) of §2 of
`experiments/erdos530/upper-smaller-k2/NOTES.md` on the 769 nodes of mesh `1/24`) at the
centres `0 ≤ i ≤ top`. `GridLowerUpTo 768` is `grid_lower` itself, and `GridLowerUpTo 384` is
the half that the certificate `experiments/erdos530/grid-certificate-78/` covers.

Proved here, each from the previous statement as an explicit hypothesis:

* `grid_lower_of_half : GridLowerUpTo 384 → GridLowerUpTo 768`, by the reflection
  `j ↦ 768 − j`, which sends the centre `i` to `768 − i` and the peak `(σ, k)` to
  `(¬σ, 768 − k)` and preserves `fLow`, the grid weights, admissibility and the mass;
* `seed_lower_of_grid : GridLowerUpTo 768 → seed_lower`, by `rounding` (`Rounding.lean`) and
  regrouping the seed by rounded index, as in `Erdos530Gap103/SeedLower.lean`;
* `visible_gap_89_of_grid : GridLowerUpTo 768 → ∀ N ≥ 2^720, ℓ(N) < (88/89)√N`, by the
  accepted `second_occurrence`, `missing_energy`, `cover_7_of_inputs` and
  `visible_gap_89_of_cover`.

Not proved here: `GridLowerUpTo 384` (from `grid_cells78` and the bridge of brief A3b-2).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset
open Erdos530Gap103 (sum_Icc_reflect sum_by_index)

noncomputable section

/-- The statement of `grid_lower` (`Plan.lean`) at the centres `0 ≤ i ≤ top`: for every
admissible peak, every nonnegative grid mass of total at least `31 − 10⁻⁵` has
`uᵀGu + 2 s Zᵀu ≥ 32 + 15/1000`. -/
def GridLowerUpTo (top : ℤ) : Prop :=
  ∀ (u : ℤ → ℝ), (∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j) →
    31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j →
    ∀ {i : ℤ}, i ∈ Icc (0 : ℤ) top → ∀ {peak : Option (Bool × ℤ)}, Admissible i peak →
      32 + 15 / 1000 ≤
        ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k) +
          2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j

/- ## The reflection `j ↦ 768 − j` -/

/-- The reflected peak: the orientation flips and the endpoint `k` goes to `768 − k`. -/
def reflectPeak : Option (Bool × ℤ) → Option (Bool × ℤ)
  | none => none
  | some (right, k) => some (!right, 768 - k)

theorem psi_reflect (y : ℝ) : psi (32 - y) = psi y := by
  unfold psi
  by_cases h : 0 ≤ y ∧ y ≤ 32
  · rw [if_pos h, if_pos ⟨by linarith only [h.2], by linarith only [h.1]⟩, sub_sub_cancel,
      add_comm]
  · rw [if_neg h, if_neg fun h' => h ⟨by linarith only [h'.2], by linarith only [h'.1]⟩]

theorem gridWeight_neg (n : ℤ) : gridWeight (-n) = gridWeight n := by
  unfold gridWeight
  rw [show ((-n : ℤ) : ℝ) / 24 = -((n : ℝ) / 24) by push_cast; ring, kernel_neg]

theorem fLow_reflect (i : ℤ) : fLow (768 - i) = fLow i := by
  unfold fLow
  have e1 : ((768 - i - 1 : ℤ) : ℝ) / 24 = 32 - ((i + 1 : ℤ) : ℝ) / 24 := by push_cast; ring
  have e2 : ((768 - i : ℤ) : ℝ) / 24 = 32 - (i : ℝ) / 24 := by push_cast; ring
  have e3 : ((768 - i + 1 : ℤ) : ℝ) / 24 = 32 - ((i - 1 : ℤ) : ℝ) / 24 := by push_cast; ring
  have c1 : (1 ≤ 768 - i) ↔ (i + 1 ≤ 768) := by omega
  have c2 : (768 - i + 1 ≤ 768) ↔ (1 ≤ i) := by omega
  have key : ∀ X C Y : ℝ, min X (min C Y) = min Y (min C X) := fun X C Y => by
    rw [min_left_comm, min_comm X Y, ← min_left_comm]
  rw [e1, e2, e3, psi_reflect, psi_reflect, psi_reflect]
  simp only [c1, c2]
  exact key _ _ _

/-- The node scores are invariant under the reflection of centre, peak and node. -/
theorem nodeScore_reflect (i : ℤ) (peak : Option (Bool × ℤ)) (j : ℤ) :
    nodeScore (768 - i) (reflectPeak peak) (768 - j) = nodeScore i peak j := by
  have hw : gridWeight (768 - j - (768 - i)) = gridWeight (j - i) := by
    rw [show 768 - j - (768 - i) = -(j - i) by ring, gridWeight_neg]
  rcases peak with _ | ⟨right, k⟩
  · simp only [reflectPeak, nodeScore, hw, fLow_reflect]
  · have hr : (if (!right) = true then 768 - j - (768 - k) else 768 - k - (768 - j)) =
        if right = true then j - k else k - j := by
      cases right <;> simp
    simp only [reflectPeak, nodeScore, hw, fLow_reflect, hr]

theorem admissible_reflect {i : ℤ} {peak : Option (Bool × ℤ)} (h : Admissible i peak) :
    Admissible (768 - i) (reflectPeak peak) := by
  rcases peak with _ | ⟨right, k⟩
  · trivial
  · cases right <;> simp only [Admissible, reflectPeak] at h ⊢ <;> simp at h ⊢ <;> omega

/-- **Brief A3b-4, the reflection.** The grid inequality at the centres `i ≤ 384` gives it at
all 769 centres. -/
theorem grid_lower_of_half (hc : GridLowerUpTo 384) : GridLowerUpTo 768 := by
  intro u hu hmass i hi peak hpeak
  rw [mem_Icc] at hi
  rcases le_or_gt i 384 with h | h
  · exact hc u hu hmass (mem_Icc.mpr ⟨hi.1, h⟩) hpeak
  · have key := hc (fun j => u (768 - j))
      (fun j hj => hu _ (by rw [mem_Icc] at hj ⊢; omega))
      (hmass.trans (sum_Icc_reflect u).symm.le) (i := 768 - i)
      (mem_Icc.mpr ⟨by omega, by omega⟩) (admissible_reflect hpeak)
    have h1 : ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768,
        u (768 - j) * u (768 - k) * gridWeight (j - k) =
          ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k) := by
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_Icc_reflect fun j =>
        ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k))
      refine Eq.trans (sum_congr rfl fun k _ => ?_) (sum_Icc_reflect fun k =>
        u (768 - j) * u k * gridWeight (768 - j - k))
      show _ = u (768 - j) * u (768 - k) * gridWeight (768 - j - (768 - k))
      rw [show 768 - j - (768 - k) = -(j - k) by ring, gridWeight_neg]
    have h2 : ∑ j ∈ Icc (0 : ℤ) 768, u (768 - j) * nodeScore (768 - i) (reflectPeak peak) j =
        ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j := by
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_Icc_reflect fun j =>
        u j * nodeScore i peak j)
      show _ = u (768 - j) * nodeScore i peak (768 - j)
      rw [← nodeScore_reflect i peak (768 - j), sub_sub_cancel]
    rw [h1, h2] at key
    exact key

/- ## The seed lower bound -/

/-- **Brief A3c.** §2 of the note: the reverse strict inequality of (2) at every seed, centre
and isometry, from `rounding` and the grid inequality. With
`u j = w · #{a ∈ S : J a = j}` the rounded functional is the grid functional. -/
theorem seed_lower_of_grid (hg : GridLowerUpTo 768) {ι : Type*} (S : Finset ι) (y : ι → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
    (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    32 + 14 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a)) := by
  obtain ⟨J, i, peak, hJ, hi, hadm, hle⟩ := rounding S y hw hy ht neg r hgt
  refine lt_of_lt_of_le ?_ hle
  set u : ℤ → ℝ := fun j => w * ((S.filter fun a => J a = j).card : ℝ) with hu
  have hu0 : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j := fun j _ => mul_nonneg hw (Nat.cast_nonneg _)
  have hm : ∑ j ∈ Icc (0 : ℤ) 768, u j = S.card * w := by
    have h := sum_by_index S J hJ (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [h, Finset.sum_mul, hu]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have key := hg u hu0 (hm ▸ hmass) hi hadm
  have e1 : w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') =
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768, u j * u j' * gridWeight (j - j') := by
    have h1 : ∀ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') =
        ∑ j' ∈ Icc (0 : ℤ) 768, ((S.filter fun a' => J a' = j').card : ℝ) *
          gridWeight (J a - j') := fun a _ =>
      sum_by_index S J hJ (fun j' => gridWeight (J a - j'))
    rw [Finset.sum_congr rfl h1,
      sum_by_index S J hJ (fun j => ∑ j' ∈ Icc (0 : ℤ) 768,
        ((S.filter fun a' => J a' = j').card : ℝ) * gridWeight (j - j')),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [hu]; ring
  have e2 : 2 * sCoef * w * ∑ a ∈ S, nodeScore i peak (J a) =
      2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j := by
    rw [sum_by_index S J hJ (fun j => nodeScore i peak j), mul_assoc, Finset.mul_sum]
    refine congrArg (2 * sCoef * ·) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [hu]; ring
  rw [e1, e2]
  linarith only [key]

/- ## The stage-1 milestone -/

/-- The cover inputs of `Cover.lean`, given the grid inequality. -/
theorem coverInputs_of_grid (hg : GridLowerUpTo 768) : CoverInputs where
  charging := @second_occurrence
  energy := @missing_energy
  lower := @seed_lower_of_grid hg

set_option exponentiation.threshold 1024 in
/-- `ℓ(N) < (88/89)·√N` for `N ≥ 2^720`, given the grid inequality. -/
theorem visible_gap_89_of_grid (hg : GridLowerUpTo 768) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (88 / 89) * Real.sqrt N :=
  visible_gap_89_of_cover (fun hm => cover_7_of_inputs (coverInputs_of_grid hg) hm) N hN

end

end ErdosSwarm.Erdos530Gap78
