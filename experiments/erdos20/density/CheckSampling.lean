import ErdosSwarm

/-! Test independent draws, including restriction to two of three positions. -/

open Finset ErdosSwarm.Erdos20
open _root_.Erdos20 (f)
open scoped Classical

variable {I α : Type} [Fintype I] {n m k M : ℕ}

example {w : I → ℝ} (hs : ∑ i, w i = 1) (e : Fin k ↪ Fin m) (g : (Fin k → I) → ℝ) :
    ∑ x : Fin m → I, (∏ j, w (x j)) * g (x ∘ e) =
      ∑ y : Fin k → I, (∏ j, w (y j)) * g y :=
  draw_marginal hs e g

example {w : I → ℝ} (hs : ∑ i, w i = 1) (g : (Fin 2 → I) → ℝ) :
    ∑ x : Fin 3 → I, drawWeight w x * g (fun i => x i.castSucc) =
      ∑ y : Fin 2 → I, drawWeight w y * g y :=
  draw_marginal hs (Fin.castSuccEmb : Fin 2 ↪ Fin 3) g

example (hn : 1 ≤ n) (hk : 2 ≤ k) (hM : 1 ≤ M)
    (hf : f n k ≤ M + 1) (A : I → Set α) (hu : ∀ i, (A i).ncard = n)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    1 ≤ (k : ℝ) ^ k * (M : ℝ) ^ (k - 1) *
      ∑ x : Fin k → I, if ∃ R, ∀ i j, i ≠ j → A (x i) ∩ A (x j) = R
        then ∏ i, w (x i) else 0 :=
  one_le_mul_flowerMass hn hk hM hf A hu w hw hs

example (A : I → Set α) (w : I → ℝ) (hs : ∑ i, w i = 1) :
    flowerMass 2 A w = 1 := by
  have h (x : Fin 2 → I) : FlowerTuple (A ∘ x) := by
    refine ⟨A (x 0) ∩ A (x 1), fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact Set.inter_comm _ _
  simpa only [flowerMass, if_pos (h _)] using sum_drawWeight hs (Fin 2)

#print axioms ErdosSwarm.Erdos20.sum_drawWeight
#print axioms ErdosSwarm.Erdos20.draw_marginal
#print axioms ErdosSwarm.Erdos20.flowerMass_nonneg
#print axioms ErdosSwarm.Erdos20.one_le_mul_flowerMass
