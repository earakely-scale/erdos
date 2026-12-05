import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairs of rows for Erdős problem 530

The last step of the proof of (3) in Theorem 2 of
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2, reads
"Now `Σ_{x<y} min(n_x, n_y) ≤ (k − 1)N/2`, proving (3)", where the `k` rows `x` have sizes
`n_x` and `N = Σ_x n_x`.  That pair count is Lean-checked here, cleared of the division:
`two_mul_sum_min_le`.

Status.  Only this count over pairs of rows is Lean-checked in this file.  The random dilation
and the collision count of (2), and the passage from (2) to (3) that uses this count, are
Lean-checked in `ErdosSwarm.Erdos530RowGcd`; the choice of the prime in the asymptotic (4)
remains a paper proof.
-/

namespace ErdosSwarm.Erdos530RowPairs

/-- **Pairs of rows.**  For row sizes `n x`, `x ∈ s`, twice the sum of `min (n x) (n y)` over
the pairs `x < y` of rows is at most `(k − 1) · N`, where `k = s.card` and `N = Σ_x n x`.
(`s.card - 1` is truncated; both sides are `0` for empty `s`.)

Proof: `2 · min a b ≤ a + b`, and each row lies in `k − 1` pairs.  The induction adds a largest
row `a`: the new pairs are `(x, a)` for `x ∈ s`, and
`2 · Σ_{x ∈ s} min (n x) (n a) ≤ Σ_{x ∈ s} n x + |s| · n a`.

This is the last step of (3) in Theorem 2 of `experiments/erdos530/lower-middle-energy/NOTES.md`;
(2) and the passage to (3) are Lean-checked in `ErdosSwarm.Erdos530RowGcd`; the asymptotic (4)
remains a paper proof. -/
theorem two_mul_sum_min_le {ι : Type*} [LinearOrder ι] (s : Finset ι) (n : ι → ℕ) :
    2 * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), min (n x) (n y) ≤
      (s.card - 1) * ∑ x ∈ s, n x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    -- no row of `insert a s` lies above `a`
    have htop : (insert a s).filter (fun y => a < y) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact lt_irrefl _
      · exact lt_asymm (ha y hy)
    -- an old row `x` gains exactly the pair `(x, a)`
    have hrow : ∀ x ∈ s, ∑ y ∈ (insert a s).filter (fun y => x < y), min (n x) (n y) =
        min (n x) (n a) + ∑ y ∈ s.filter (fun y => x < y), min (n x) (n y) := by
      intro x hx
      rw [Finset.filter_insert, if_pos (ha x hx), Finset.sum_insert]
      exact fun h => has (Finset.mem_of_mem_filter a h)
    have hmin : 2 * ∑ x ∈ s, min (n x) (n a) ≤ ∑ x ∈ s, n x + s.card * n a := by
      calc 2 * ∑ x ∈ s, min (n x) (n a) = ∑ x ∈ s, 2 * min (n x) (n a) := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ s, (n x + n a) := Finset.sum_le_sum fun x _ => by omega
        _ = ∑ x ∈ s, n x + s.card * n a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [Finset.sum_insert has, htop, Finset.sum_empty, zero_add, Finset.sum_congr rfl hrow,
      Finset.sum_add_distrib, Finset.card_insert_of_notMem has, Finset.sum_insert has,
      Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [Finset.card_eq_zero] at h0
      subst h0
      simp
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hc] at hmin ⊢
      rw [hc, Nat.succ_sub_one] at ih
      nlinarith [ih, hmin]

end ErdosSwarm.Erdos530RowPairs
