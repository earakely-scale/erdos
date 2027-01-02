import ErdosSwarm

/-!
# Tests for Erdos30ResiduePairs
-/

open Finset ErdosSwarm.Erdos30 ErdosSwarm.Erdos30.TwoWidths

example {J : ℕ} [NeZero J] {N n q : ℕ} {A : Finset ℕ} (hJ : J = N+n) (hn : 0 < n) (hq : 0 < q)
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (w v : ℕ → ℝ) (t : ℝ)
    (hw : ∀ i < n, ∀ j < n, t*(v i*v j) ≤ w i*w j) :
    energy J A q n w - t * energy J A q n v ≤
      mask q n w - t * mask q n v +
      (A.card-1:ℝ) * ∑ i ∈ range n, (w i^2-t*v i^2) :=
  ErdosSwarm.Erdos30.TwoWidths.energy_sub_le hJ hn hq hA hs w v t hw

#print axioms ErdosSwarm.Erdos30.TwoWidths.energy_sub_le

example (w : ℕ → ℝ) :
    energy 3 ∅ 1 3 w - 1 * energy 3 ∅ 1 3 w ≤
      mask 1 3 w - 1 * mask 1 3 w +
      ((∅ : Finset ℕ).card-1:ℝ) * ∑ i ∈ range 3, (w i^2-1*w i^2) :=
  energy_sub_le (N := 0) (n := 3) (J := 3) (q := 1) (A := ∅)
    rfl (by decide) (by decide) (by simp)
    (by simp [IsSidon]) w w 1 (by intros; simp)
