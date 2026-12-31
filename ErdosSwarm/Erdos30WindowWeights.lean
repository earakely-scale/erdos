import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Grouping moment equations by gap for Erdős 30

In a gap of length L+r+1 there are r+1 empty windows of length L. When r ≤ L,
all their products share L-r factors. One coefficient per gap therefore suffices
for all moment equations. The identity requires no division.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {K ι β : Type*} [CommSemiring K]

/-- Factors of the j-th window outside the intersection of all windows. -/
def windowEnds (f : ℕ → K) (L r j : ℕ) : K :=
  (∏ k ∈ range (r-j), f (j+k)) * ∏ k ∈ range j, f (L+k)

/-- Split off the common interval of indices from r through L-1. -/
theorem prod_window_eq_core_mul_ends (f : ℕ → K) {L r j : ℕ} (hj : j ≤ r) (hr : r ≤ L) :
    (∏ k ∈ range L, f (j+k)) = (∏ k ∈ range (L-r), f (r+k)) * windowEnds f L r j := by
  have h := prod_range_add (fun k => f (j+k)) (r-j) ((L-r)+j)
  rw [show r-j+((L-r)+j) = L by omega, prod_range_add (fun k => f (j+(r-j+k))) (L-r) j] at h
  simp only [← Nat.add_assoc, Nat.add_sub_of_le hj, Nat.add_sub_of_le hr] at h
  rw [h, windowEnds, mul_left_comm]

/-- Compress simultaneous vanishing moments into one row per gap.
The common products give coefficients nonzero on every gap in s. -/
theorem exists_gap_moment_coefficients (s : Finset ι) (f : ι → ℕ → K) (L : ℕ)
    (r : ι → ℕ) (v : ι → ℕ → β → K) (hr : ∀ i ∈ s, r i ≤ L)
    (hn : ∀ i ∈ s, (∏ k ∈ range L, f i k) ≠ 0)
    (hv : ∀ b, ∑ i ∈ s, ∑ j ∈ range (r i + 1),
      (∏ k ∈ range L, f i (j+k)) * v i j b = 0) :
    ∃ w : ι → K, (∀ i ∈ s, w i ≠ 0) ∧
      ∀ b, ∑ i ∈ s, w i * (∑ j ∈ range (r i + 1), windowEnds (f i) L (r i) j * v i j b) = 0 := by
  refine ⟨fun i => ∏ k ∈ range (L-r i), f i (r i+k), ?_, ?_⟩
  · intro i hi he
    have h := prod_window_eq_core_mul_ends (f i) (Nat.zero_le _) (hr i hi)
    simp only [Nat.zero_add, he, zero_mul] at h
    exact hn i hi h
  · intro b
    refine Eq.trans ?_ (hv b)
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [prod_window_eq_core_mul_ends (f i) (Nat.le_of_lt_succ (mem_range.mp hj)) (hr i hi),
      mul_assoc]

end ErdosSwarm.Erdos30
