import ErdosSwarm.Erdos588Finite
import ErdosSwarm.Erdos669BurrGrunbaumSloane

/-!
# Erdős #669 for at most `k` points

With fewer than `k` points, no line can contain `k` of them. At `n = k ≥ 2`, the collinear
configuration from Erdős #588 attains one line, and the pair-counting bound gives at most one.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos669

theorem maxLinesAtLeast_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    _root_.Erdos669.maxLinesAtLeast k n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨S, hS, rfl⟩
  have hempty : _root_.Erdos669.linesWithAtLeastPointsFor k (S : Set ℝ²) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro L hL
    have hcard := Set.ncard_le_ncard (Set.inter_subset_right (s := (L : Set ℝ²))) S.finite_toSet
    rw [Set.ncard_coe_finset, hS] at hcard
    exact h.not_ge (hL.2.trans hcard)
  simp [hempty]

theorem maxLinesExactly_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    _root_.Erdos669.maxLinesExactly k n = 0 :=
  Nat.eq_zero_of_le_zero ((_root_.Erdos669.erdos_669.variants.exactly_le_atLeast k n).trans_eq
    (maxLinesAtLeast_eq_zero_of_lt h))

private theorem one_le_maxLinesExactly_self {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ _root_.Erdos669.maxLinesExactly k k := by
  simpa only [ErdosSwarm.Erdos588.numLinesWithPointsMax_self hk] using
    numLinesWithPointsMax_le_maxLinesExactly k k

theorem maxLinesAtLeast_self {k : ℕ} (hk : 2 ≤ k) :
    _root_.Erdos669.maxLinesAtLeast k k = 1 := by
  refine le_antisymm ?_ ((one_le_maxLinesExactly_self hk).trans
    (_root_.Erdos669.erdos_669.variants.exactly_le_atLeast k k))
  apply le_of_mul_le_mul_left ?_ (Nat.choose_pos hk)
  simpa only [mul_one] using choose_two_mul_maxLinesAtLeast_le hk k

theorem maxLinesExactly_self {k : ℕ} (hk : 2 ≤ k) :
    _root_.Erdos669.maxLinesExactly k k = 1 :=
  le_antisymm ((_root_.Erdos669.erdos_669.variants.exactly_le_atLeast k k).trans_eq
    (maxLinesAtLeast_self hk)) (one_le_maxLinesExactly_self hk)

end ErdosSwarm.Erdos669
