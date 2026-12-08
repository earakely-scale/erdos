import ErdosSwarm.Erdos28SquareTail
import Mathlib.Analysis.Complex.Norm

/-!
# Finite generating polynomials at cutoffs of low first moment

The square of the basis polynomial below `N` has the full representation
counts as its coefficients in degrees below `N`. The remaining coefficients
count pairs whose sums lie in `[N, 2N)`. At any complex argument of norm at
most one, each such pair has weight at most `‖z‖ ^ N`.

The absolute discrepancy from two representations per target is determined by
the first moment and the numbers of missing sums and singleton representations.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical Pointwise

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)

/-- Evaluation at `z` of the generating polynomial of the elements of `A` below `N`. -/
noncomputable def basisPrefixSum (A : Set ℕ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ a ∈ (range N).filter (· ∈ A), z ^ a

/-- Total absolute deviation from two ordered representations at targets below `X`. -/
noncomputable def sumRepDiscrepancy (A : Set ℕ) (X : ℕ) : ℝ :=
  ∑ s ∈ range X, |(sumRep A s : ℝ) - 2|

/-- Passing from signed to absolute discrepancy adds four per missing sum and
two per singleton. -/
theorem sumRepDiscrepancy_add_two_mul (A : Set ℕ) (X : ℕ) :
    sumRepDiscrepancy A X + 2 * X =
      (M(A,X) : ℝ) + 4 * ((range X).filter (fun s => sumRep A s = 0)).card +
        2 * ((range X).filter (fun s => sumRep A s = 1)).card := by
  have point (r : ℕ) : |(r : ℝ) - 2| + r = 2 + 2 * ((r - 2 : ℕ) : ℝ) := by
    by_cases hr : 2 ≤ r
    · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr'), Nat.cast_sub hr]
      push_cast
      ring
    · interval_cases r <;> norm_num
  have hsum := sum_congr (s₁ := range X) rfl (fun s _ => point (sumRep A s))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    ← Nat.cast_sum] at hsum
  have hbalance : 2 * (X : ℝ) + (↑(∑ s ∈ range X, (sumRep A s - 2) : ℕ) : ℝ) =
      M(A,X) + 2 * (((range X).filter (fun s => sumRep A s = 0)).card : ℝ) +
        ((range X).filter (fun s => sumRep A s = 1)).card := by
    exact_mod_cast sumRep_excess_balance A X
  unfold sumRepDiscrepancy
  linarith only [hsum, hbalance]

private theorem basisPrefixSum_sq (A : Set ℕ) (N : ℕ) (z : ℂ) :
    basisPrefixSum A N z ^ 2 =
      ∑ s ∈ range (2 * N), (sumRep (A ∩ Set.Iio N) s : ℂ) * z ^ s := by
  let S := (range N).filter (· ∈ A)
  let total (p : ℕ × ℕ) := p.1 + p.2
  have maps (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : total p ∈ range (2 * N) := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have haN := mem_range.mp (mem_filter.mp ha).1
    have hbN := mem_range.mp (mem_filter.mp hb).1
    exact mem_range.mpr (by dsimp only [total]; omega)
  have fiber (s : ℕ) : (((S ×ˢ S).filter (fun p => total p = s)).card : ℕ) =
      sumRep (A ∩ Set.Iio N) s := by
    rw [sumRep_def]
    congr 1
    ext p
    simp only [S, total, mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal,
      Set.mem_inter_iff, Set.mem_Iio]
    tauto
  calc
    basisPrefixSum A N z ^ 2 = ∑ p ∈ S ×ˢ S, z ^ total p := by
      simp only [basisPrefixSum, S, total, sq, sum_product, pow_add, sum_mul]
      simp only [mul_sum]
    _ = _ := by
      simpa only [sum_const, nsmul_eq_mul, fiber] using
        (sum_fiberwise_of_maps_to' maps (fun s : ℕ => z ^ s)).symm

private theorem sumRep_inter_Iio_of_lt (A : Set ℕ) {s N : ℕ} (hs : s < N) :
    sumRep (A ∩ Set.Iio N) s = sumRep A s := by
  rw [sumRep_def, sumRep_def]
  apply congrArg card
  ext p
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_inter_iff, Set.mem_Iio]
  exact ⟨fun h => ⟨h.1, h.2.1.1, h.2.2.1⟩, fun ⟨he, ha, hb⟩ =>
    ⟨he, ⟨ha, by omega⟩, hb, by omega⟩⟩

/-- At every argument in the closed unit disk, the error in replacing the
square by twice the geometric sum is bounded by the discrepancy below `N`
and the representation mass between `N` and `2N` discounted by `‖z‖ ^ N`. -/
theorem norm_basisPrefixSum_sq_sub_geom_le (A : Set ℕ) (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖basisPrefixSum A N z ^ 2 - 2 * ∑ s ∈ range N, z ^ s‖ ≤
      sumRepDiscrepancy A N + ((M(A,2 * N) - M(A,N) : ℕ) : ℝ) * ‖z‖ ^ N := by
  let B := A ∩ Set.Iio N
  have hcoeff {S : Set ℕ} (hS : S ⊆ A) (s : ℕ) : sumRep S s ≤ sumRep A s := by
    rw [sumRep_def, sumRep_def]
    exact card_le_card (monotone_filter_right _ fun _ _ h => ⟨hS h.1, hS h.2⟩)
  have hN : N ≤ 2 * N := by omega
  have hsplit : basisPrefixSum A N z ^ 2 - 2 * ∑ s ∈ range N, z ^ s =
      (∑ s ∈ range N, ((sumRep A s : ℂ) - 2) * z ^ s) +
        ∑ s ∈ Ico N (2 * N), (sumRep B s : ℂ) * z ^ s := by
    rw [basisPrefixSum_sq, ← sum_range_add_sum_Ico _ hN, mul_sum]
    have hlow : ∑ s ∈ range N, (sumRep (A ∩ Set.Iio N) s : ℂ) * z ^ s =
        ∑ s ∈ range N, (sumRep A s : ℂ) * z ^ s :=
      sum_congr rfl fun s hs => congrArg (fun c : ℕ => (c : ℂ) * z ^ s)
        (sumRep_inter_Iio_of_lt A (mem_range.mp hs))
    rw [hlow]
    simp_rw [sub_mul, sum_sub_distrib]
    dsimp only [B]
    abel
  have hhead : ‖∑ s ∈ range N, ((sumRep A s : ℂ) - 2) * z ^ s‖ ≤ sumRepDiscrepancy A N := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro s _
    have hnorm (r : ℕ) : ‖(r : ℂ) - 2‖ = |(r : ℝ) - 2| := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat,
        Real.norm_eq_abs] using Complex.norm_real ((r : ℝ) - 2)
    rw [norm_mul, norm_pow, hnorm]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have htail : ‖∑ s ∈ Ico N (2 * N), (sumRep B s : ℂ) * z ^ s‖ ≤
      ((M(A,2 * N) - M(A,N) : ℕ) : ℝ) * ‖z‖ ^ N := by
    have hsum := sum_range_add_sum_Ico (sumRep A) hN
    have hdiff : ∑ s ∈ Ico N (2 * N), sumRep A s = M(A,2 * N) - M(A,N) := by omega
    calc
      _ ≤ ∑ s ∈ Ico N (2 * N), ‖(sumRep B s : ℂ) * z ^ s‖ := norm_sum_le ..
      _ ≤ ∑ s ∈ Ico N (2 * N), (sumRep A s : ℝ) * ‖z‖ ^ N := by
        apply sum_le_sum
        intro s hs
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul (by exact_mod_cast hcoeff (S := B) Set.inter_subset_left s)
          (pow_le_pow_of_le_one (norm_nonneg z) hz (mem_Ico.mp hs).1)
          (by positivity) (by positivity)
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, hdiff]
  rw [hsplit]
  exact (norm_add_le ..).trans (add_le_add hhead htail)

/-- A single first moment at `X ≥ 2N` controls the polynomial throughout
the closed unit disk when the sumset has only finitely many holes. -/
theorem norm_basisPrefixSum_sq_sub_geom_le_of_cofinite (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (N X : ℕ) (hNX : 2 * N ≤ X) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖basisPrefixSum A N z ^ 2 - 2 * ∑ s ∈ range N, z ^ s‖ ≤
      (M(A,X) : ℝ) - 2 * X + 4 * ((A + A)ᶜ.ncard : ℝ) +
        2 * Real.sqrt M(A,X) + M(A,X) * ‖z‖ ^ N := by
  let Z := ((range X).filter (fun s => sumRep A s = 0)).card
  let U := ((range X).filter (fun s => sumRep A s = 1)).card
  have hZ : Z ≤ (A + A)ᶜ.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun s hs => hA.mem_toFinset.mpr
      ((sumRep_eq_zero_iff_not_mem_add A s).mp (mem_filter.mp hs).2)
  have hodd : U ≤ ((range X).filter (fun s => Odd (sumRep A s))).card :=
    card_le_card (monotone_filter_right _ fun s _ hs => hs ▸ odd_one)
  have hU : (U : ℝ) ≤ Real.sqrt M(A,X) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_left hodd 2).trans (sq_card_odd_sumRep_le_sum A X)
  have hD : sumRepDiscrepancy A N ≤ sumRepDiscrepancy A X :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  have hM : M(A,2 * N) - M(A,N) ≤ M(A,X) :=
    (Nat.sub_le ..).trans (sum_le_sum_of_subset (range_mono hNX))
  refine (norm_basisPrefixSum_sq_sub_geom_le A N z hz).trans (add_le_add ?_ ?_)
  · have hb : sumRepDiscrepancy A X + 2 * X = (M(A,X) : ℝ) + 4 * Z + 2 * U :=
      sumRepDiscrepancy_add_two_mul A X
    linarith only [hb, hD, hU, (show (Z : ℝ) ≤ (A + A)ᶜ.ncard by exact_mod_cast hZ)]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)

end ErdosSwarm.Erdos28
