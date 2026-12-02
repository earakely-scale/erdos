import ErdosSwarm.Erdos28
import ErdosSwarm.WeakSidon

/-! # Weak Sidon tails for Erdős Problem 28 -/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset

/-- If every sum from `M` onwards has at most three ordered representations,
each sum determines at most one unordered pair of distinct elements in the tail. -/
theorem isWeakSidon_tail_of_sumRep_le_three {A : Set ℕ} {M : ℕ}
    (h : ∀ n ≥ M, sumRep A n ≤ 3) : IsWeakSidon (A ∩ Set.Ici M) := by
  classical
  intro a ha b hb c hc d hd hab hcd hsum
  by_contra hdifferent
  have hbound := h (a + b) (ha.2.trans (Nat.le_add_right a b))
  apply hbound.not_gt
  rw [sumRep_def]
  have pair_mem {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y = a + b) :
      (x, y) ∈ (antidiagonal (a + b)).filter (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A) := by
    simp [hx, hy, hxy]
  apply three_lt_card_iff.mpr
  refine ⟨(a, b), (b, a), (c, d), (d, c), pair_mem ha.1 hb.1 rfl,
    pair_mem hb.1 ha.1 (Nat.add_comm b a), pair_mem hc.1 hd.1 hsum.symm,
    pair_mem hd.1 hc.1 ((Nat.add_comm d c).trans hsum.symm), ?_⟩
  simp only [ne_eq, Prod.mk.injEq]
  omega

end ErdosSwarm.Erdos28
