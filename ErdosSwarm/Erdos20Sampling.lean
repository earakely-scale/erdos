import ErdosSwarm.Erdos20Samples

/-!
# A weighted sampling estimate for sunflowers

For an arbitrary probability law on a finite list of sets, the expected
number of ordered witnesses in a sample of size kM bounds the probability
of a witness in k independent draws. The loss depends only on k.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)
open scoped Classical

variable {I α : Type} [Fintype I] {m n k M : ℕ}

/-- Product weight for independent samples. -/
noncomputable def drawWeight {J : Type} [Fintype J] (w : I → ℝ) (x : J → I) : ℝ :=
  ∏ j, w (x j)

theorem sum_drawWeight {w : I → ℝ} (hw : ∑ i, w i = 1) (J : Type) [Fintype J] [DecidableEq J] :
    ∑ x : J → I, drawWeight w x = 1 := by
  simpa only [hw, prod_const_one, drawWeight] using
    (Fintype.prod_sum (fun (_ : J) (i : I) => w i)).symm

/-- Restriction to any ordered list of different positions preserves the product law. -/
theorem draw_marginal {w : I → ℝ} (hw : ∑ i, w i = 1)
    (e : Fin k ↪ Fin m) (g : (Fin k → I) → ℝ) :
    ∑ x : Fin m → I, drawWeight w x * g (x ∘ e) =
      ∑ y : Fin k → I, drawWeight w y * g y := by
  let P := fun i => i ∈ Set.range e
  let J := {i // ¬ P i}
  let _ : Fintype {i // P i} := Subtype.fintype P
  let b : Fin k ≃ {i // P i} := Equiv.ofInjective e e.injective
  let split : (Fin m → I) ≃ (Fin k → I) × (J → I) :=
    (Equiv.piEquivPiSubtypeProd P (fun _ => I)).trans
      (Equiv.prodCongr (b.symm.arrowCongr (Equiv.refl I)) (Equiv.refl _))
  calc
    _ = ∑ p : (Fin k → I) × (J → I),
        (drawWeight w p.1 * g p.1) * drawWeight w p.2 := by
      apply Fintype.sum_equiv split
      intro x
      change drawWeight w x * g (x ∘ e) =
        (drawWeight w (x ∘ e) * g (x ∘ e)) * drawWeight w (fun j : J => x j.val)
      rw [mul_right_comm]
      congr 1
      unfold drawWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => w (x i))]
      congr 1
      symm
      apply Fintype.prod_equiv b
      intro i
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, sum_drawWeight hw, mul_one]

/-- Probability of equal pairwise intersections, with k independent draws.
All constant tuples contribute. -/
noncomputable def flowerMass (k : ℕ) (A : I → Set α) (w : I → ℝ) : ℝ :=
  ∑ x : Fin k → I, if FlowerTuple (A ∘ x) then drawWeight w x else 0

theorem flowerMass_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) (A : I → Set α) :
    0 ≤ flowerMass k A w := by
  apply sum_nonneg
  intro x _
  split
  · exact prod_nonneg fun i _ => hw (x i)
  · exact le_rfl

private theorem expected_count {w : I → ℝ} (hw : ∑ i, w i = 1)
    (A : I → Set α) (m k : ℕ) :
    ∑ x : Fin m → I, drawWeight w x * ((sampleFlowers k (A ∘ x)).card : ℝ) =
      (Fintype.card (Fin k ↪ Fin m) : ℝ) * flowerMass k A w := by
  have count (x : Fin m → I) :
      ((sampleFlowers k (A ∘ x)).card : ℝ) =
        ∑ e : Fin k ↪ Fin m, if FlowerTuple (A ∘ (x ∘ e)) then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [count, mul_sum]
  rw [sum_comm]
  have marg (e : Fin k ↪ Fin m) :
      ∑ x : Fin m → I, drawWeight w x * (if FlowerTuple (A ∘ (x ∘ e)) then 1 else 0) =
        flowerMass k A w := by
    rw [draw_marginal hw e (fun y => if FlowerTuple (A ∘ y) then 1 else 0)]
    simp [flowerMass, mul_ite]
  simp_rw [marg]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- Sample kM times. The deletion bound forces at least M witnesses in
every sample, while each embedding has the same probability of success. -/
theorem one_le_mul_flowerMass (hn : 1 ≤ n) (hk : 2 ≤ k) (hM : 1 ≤ M)
    (hf : f n k ≤ M + 1) (A : I → Set α) (hu : ∀ i, (A i).ncard = n)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    1 ≤ (k : ℝ) ^ k * (M : ℝ) ^ (k - 1) * flowerMass k A w := by
  have many (x : Fin (k * M) → I) : M ≤ (sampleFlowers k (A ∘ x)).card := by
    have h := sample_card_le hn hk (A ∘ x) (fun i => hu (x i))
    have h' := Nat.mul_le_mul_left (k - 1) (show f n k - 1 ≤ M by omega)
    have e : (k - 1) * M + M = k * M := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have emb : Fintype.card (Fin k ↪ Fin (k * M)) ≤ (k * M) ^ k := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun e : Fin k ↪ Fin (k * M) => (e : Fin k → Fin (k * M)))
        (fun _ _ h => Function.Embedding.ext (congrFun h))
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < M by exact_mod_cast hM)
  calc
    1 * (M : ℝ) = ∑ x : Fin (k * M) → I, drawWeight w x * M := by
      rw [← sum_mul, sum_drawWeight hs]
    _ ≤ ∑ x : Fin (k * M) → I,
        drawWeight w x * ((sampleFlowers k (A ∘ x)).card : ℝ) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast many x)
        (prod_nonneg fun j _ => hw (x j))
    _ = _ := expected_count hs A (k * M) k
    _ ≤ ((k : ℝ) * M) ^ k * flowerMass k A w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast emb) (flowerMass_nonneg hw k A)
    _ = _ := by
      rw [mul_pow, show (M : ℝ) ^ k = (M : ℝ) ^ (k - 1) * M by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

end ErdosSwarm.Erdos20
