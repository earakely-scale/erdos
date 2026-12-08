import ErdosSwarm.Erdos28Collisions
import ErdosSwarm.Erdos28Mesh

/-!
# Squared representation counts on fourfold sums

In a prefix of an arbitrary set of naturals, two pairs at the same positive
distance give two representations of their cross sum. We charge the resulting
collisions to the square of the ordered representation count at sums with at
least four representations. At smaller sums a collision must use a diagonal
`a + a`, and each prefix element contributes at most one such collision.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open Erdos530Gap (differenceStarts)
open scoped Classical

/-- Sum of squared ordered representation counts over the fourfold sums strictly below `X`. -/
noncomputable def fourfoldSquareMass (A : Set ℕ) (X : ℕ) : ℕ :=
  ∑ s ∈ (range X).filter (fun s => 4 ≤ sumRep A s), (sumRep A s) ^ 2

/-- Increasing the cutoff preserves every summand and adds only nonnegative terms. -/
theorem fourfoldSquareMass_mono (A : Set ℕ) : Monotone (fourfoldSquareMass A) :=
  fun _ _ h => sum_le_sum_of_subset (filter_subset_filter _ (range_mono h))

/-- The ordered pairs split into two orientations of each distinct pair and the diagonal. -/
theorem twice_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith only [ih]

/-- At a diagonal sum keep one comparison for its midpoint. The excess can
be bounded by summing over all sums, since different midpoints give different sums. -/
private theorem diagonal_sum_le {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (u : ℕ → ℕ) :
    ∑ a ∈ S, u (2 * a) ≤ S.card + ∑ s ∈ range (2 * N), (u s - 1) := by
  have hsub : S.image (2 * ·) ⊆ range (2 * N) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp (hS ha)) (by decide))
  calc
    _ ≤ ∑ a ∈ S, (1 + (u (2 * a) - 1)) := sum_le_sum fun _ _ => by omega
    _ = S.card + ∑ s ∈ S.image (2 * ·), (u s - 1) := by
      rw [sum_image (by intro a _ b _ hab; dsimp at hab; omega), sum_add_distrib]
      simp
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset hsub) _

private theorem collision_weight_le {u r : ℕ} (hu : 2 * u ≤ r) :
    8 * u.choose 2 + 4 * (u - 1) ≤ if 4 ≤ r then r ^ 2 else 0 := by
  split_ifs with hfour
  · have hsq := Nat.pow_le_pow_left hu 2
    nlinarith only [hsq, twice_choose_two_add u, Nat.sub_le u 1]
  · have hlt : u < 2 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, show u - 1 = 0 by omega]

/-- Repeated positive differences in a finite subset of a prefix charge either
a midpoint in that subset or an ordered representation count of at least four. -/
theorem four_mul_sum_choose_differenceStarts_le (A : Set ℕ) {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) ≤
      4 * S.card + fourfoldSquareMass A (2 * N) := by
  have hu (s : ℕ) : 2 * strictSumCount S s ≤ sumRep A s := by
    calc
      _ ≤ sumRep (S : Set ℕ) s := by
        rw [sumRep_eq_twice_strictSumCount]
        exact Nat.le_add_right _ _
      _ ≤ sumRep A s := by
        rw [sumRep_def, sumRep_def]
        apply card_le_card
        intro p hp
        simp only [mem_filter] at hp ⊢
        exact ⟨hp.1, hA hp.2.1, hA hp.2.2⟩
  have weights := sum_le_sum (s := range (2 * N)) fun s _ => collision_weight_le (hu s)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter] at weights
  have diagonals := diagonal_sum_le hS (strictSumCount S)
  rw [sum_choose_two_differenceStarts_eq hS]
  unfold fourfoldSquareMass
  omega

/-- A prefix of size `m` has at most `N - 1` possible positive differences.
The excess pairs force squared representation mass above the fourfold threshold. -/
theorem two_mul_prefixCount_sq_le_fourfold_square_mass (A : Set ℕ) (N : ℕ) :
    2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 6 * prefixCount A N + fourfoldSquareMass A (2 * N) := by
  let S := (range N).filter (· ∈ A)
  have hS : S ⊆ range N := filter_subset _ _
  have hcard : S.card = prefixCount A N := by
    rw [← Set.ncard_coe_finset, prefixCount]
    congr 1
    ext a
    simp [S, and_comm]
  have hmass := four_mul_sum_choose_differenceStarts_le A hS (fun _ ha => (mem_filter.mp ha).2)
  rw [sum_choose_two_differenceStarts_eq hS] at hmass
  have collisions := choose_card_le_sum_collisions hS
  have pairs := twice_choose_two_add S.card
  rw [← hcard]
  omega

/-- A collision bound for a prefix of size `m ≥ (3/2)√N` forces a linear
contribution from its weight `w`, up to a square-root error. -/
theorem half_sub_sqrt_le_of_prefix_sq_bound {N m w : ℕ} (hN : 1 ≤ N)
    (hdense : (3 / 2 : ℝ) * Real.sqrt N ≤ (m : ℝ))
    (hbound : 2 * m ^ 2 ≤ 4 * (N - 1) + 6 * m + w) :
    (N : ℝ) / 2 - 9 * Real.sqrt N ≤ (w : ℝ) := by
  have hweak : 2 * m ^ 2 ≤ 4 * N + 6 * m + w := by
    apply hbound.trans
    gcongr
    exact Nat.sub_le _ _
  have hreal : (2 : ℝ) * (m : ℝ) ^ 2 ≤ 4 * N + 6 * (m : ℝ) + (w : ℝ) := by
    exact_mod_cast hweak
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hprod := mul_nonneg (sub_nonneg.mpr hdense)
    (show 0 ≤ (m : ℝ) + (3 / 2) * Real.sqrt N - 3 by linarith)
  nlinarith only [hreal, hprod, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- A prefix at the three-halves square-root threshold forces a linear
contribution to the squared counts, with an explicit square-root error. -/
theorem half_sub_sqrt_le_fourfold_square_mass (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hdense : (3 / 2 : ℝ) * Real.sqrt N ≤ (prefixCount A N : ℝ)) :
    (N : ℝ) / 2 - 9 * Real.sqrt N ≤ (fourfoldSquareMass A (2 * N) : ℝ) :=
  half_sub_sqrt_le_of_prefix_sq_bound hN hdense (two_mul_prefixCount_sq_le_fourfold_square_mass A N)

end ErdosSwarm.Erdos28
