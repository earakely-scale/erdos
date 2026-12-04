import ErdosSwarm.Erdos530Gap103.Rounding
import ErdosSwarm.Erdos530Gap103.GridCertificate

/-!
# The seed lower bound of §4 for the 102/103 upper bound in Erdős #530

Lemma 7 of the plan in `ErdosSwarm/Erdos530Gap103/Plan.lean` (§4 of
`experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`): `seed_lower`, assembled from

* `rounding` (`Rounding.lean`): one common shift rounds the seed and the centre to the grid
  of step `1/24` without increasing the functional, and
* `grid_lower` (`GridCertificate.lean`): the grid functional exceeds
  `32 + 2 c s² + 14/1000` for every nonnegative mass vector of total mass at least
  `31 − 10⁻⁵`, every centre, orientation and translate of the envelope.

The only work here is regrouping the sums over the seed by rounded index (`sum_by_index`).
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset

noncomputable section

/-- Regrouping a sum over the seed by rounded index. -/
theorem sum_by_index {ι : Type*} (S : Finset ι) (J : ι → ℤ) {T : Finset ℤ}
    (hJ : ∀ a ∈ S, J a ∈ T) (f : ℤ → ℝ) :
    ∑ a ∈ S, f (J a) = ∑ j ∈ T, ((S.filter fun a => J a = j).card : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to hJ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f j) (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- Lemma 7 of the plan (§4 of the note for `R = 32`): inequality (1) fails strictly at every
seed, centre and isometry. The seed is any finite family of points of `(0, 32)` with common
mass `w` and total mass at least `A = 31 − 10⁻⁵`. `rounding` moves the seed and the centre to
the nodes `j/24`, `0 ≤ j ≤ 768`, without increasing the functional; with
`u j = w · #{a ∈ S : J a = j}` the grid functional is the one bounded by `grid_lower`. -/
theorem seed_lower {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ) :
    32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S,
          (zScore (y a - t) - vCharge (y a - t) * psi (isoR neg r (y a))) +
        2 * cCharge * sCoef ^ 2 * psi t := by
  obtain ⟨J, i, right, k, hJ, hi, hle⟩ := rounding S y hw hy ht neg r
  refine lt_of_lt_of_le ?_ hle
  set u : ℤ → ℝ := fun j => w * ((S.filter fun a => J a = j).card : ℝ) with hu
  have hu0 : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j := fun j _ => mul_nonneg hw (Nat.cast_nonneg _)
  have hm : ∑ j ∈ Icc (0 : ℤ) 768, u j = S.card * w := by
    have h := sum_by_index S J hJ (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [h, Finset.sum_mul, hu]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have key := grid_lower hu0 (hm ▸ hmass) hi right k
  have e1 : w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (((J a - J a' : ℤ) : ℝ) / 24) =
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
          u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24) := by
    have h1 : ∀ a ∈ S, ∑ a' ∈ S, kernel (((J a - J a' : ℤ) : ℝ) / 24) =
        ∑ j' ∈ Icc (0 : ℤ) 768, ((S.filter fun a' => J a' = j').card : ℝ) *
          kernel (((J a - j' : ℤ) : ℝ) / 24) := fun a _ =>
      sum_by_index S J hJ (fun j' => kernel (((J a - j' : ℤ) : ℝ) / 24))
    rw [Finset.sum_congr rfl h1,
      sum_by_index S J hJ (fun j => ∑ j' ∈ Icc (0 : ℤ) 768,
        ((S.filter fun a' => J a' = j').card : ℝ) * kernel (((j - j' : ℤ) : ℝ) / 24)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [hu]; ring
  have e2 : w * ∑ a ∈ S, (zScore (((J a - i : ℤ) : ℝ) / 24) -
        vGrid (J a - i) * envelope (if right then J a - k else k - J a)) =
      ∑ j ∈ Icc (0 : ℤ) 768,
          u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
            vGrid (j - i) * envelope (if right then j - k else k - j)) := by
    rw [sum_by_index S J hJ (fun j => zScore (((j - i : ℤ) : ℝ) / 24) -
        vGrid (j - i) * envelope (if right then j - k else k - j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu]; ring
  have e3 : 2 * sCoef * w * ∑ a ∈ S, (zScore (((J a - i : ℤ) : ℝ) / 24) -
        vGrid (J a - i) * envelope (if right then J a - k else k - J a)) =
      2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
          u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
            vGrid (j - i) * envelope (if right then j - k else k - j)) := by
    rw [← e2]; ring
  rw [e1, e3]
  exact key

end

end ErdosSwarm.Erdos530Gap103
