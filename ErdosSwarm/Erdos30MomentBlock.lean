import Mathlib

/-!
# Consecutive support for cyclic moments

The weights of a block of length n give a polynomial of degree below n.
In Singer coordinates the moments of complementary degree d supply a
triangular array of distinct roots, even at d = q.
-/

namespace ErdosSwarm.Erdos30

open Finset Polynomial

/-- A block supporting all the indicated zero moments is strictly longer
than the number of monomials in two variables of degree at most d. -/
theorem moment_block_bound {K : Type*} [Field K] {q d n : ℕ} {t : K}
    (ht : IsPrimitiveRoot t (q^2+q+1)) (hd : d ≤ q) (hn : 0 < n)
    (w : ℕ → K) (hw : w 0 ≠ 0)
    (hm : ∀ u v : ℕ, u + v ≤ d →
      ∑ i ∈ range n, t^((2+u+(q+1)*v)*i) * w i = 0) :
    (d+1)*(d+2) < 2*n := by
  classical
  let P : K[X] := ∑ i ∈ range n, C (w i) * X^i
  have hP : P ≠ 0 := by
    have hev : P.eval 0 = w 0 := by
      unfold P
      rw [eval_finsetSum, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
      · simp
      · intro i _ hi
        simp [zero_pow hi]
    intro h
    rw [h, eval_zero] at hev
    exact hw hev.symm
  have hdeg : P.natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (mem_range.mp hi))
  let A : Finset (Σ _ : ℕ, ℕ) := (range (d+1)).sigma fun k => range (k+1)
  have spec (k u : ℕ) : (⟨k,u⟩ : Σ _ : ℕ, ℕ) ∈ A ↔ k ≤ d ∧ u ≤ k := by
    simp [A]
  let F (p : Σ _ : ℕ, ℕ) := t^(2+p.2+(q+1)*(p.1-p.2))
  have inj : Set.InjOn F A := by
    rintro ⟨k,u⟩ hu ⟨l,v⟩ hv he
    obtain ⟨hk,hu⟩ := (spec k u).mp hu
    obtain ⟨hl,hv⟩ := (spec l v).mp hv
    have bound (a b : ℕ) (h : a+b ≤ q) : a+(q+1)*b < q^2+q+1 := by
      nlinarith [Nat.mul_le_mul_left q (show b ≤ q by omega)]
    simp only [F, add_assoc, pow_add t 2] at he
    have h := ht.pow_inj (bound u (k-u) (by omega)) (bound v (l-v) (by omega))
      (mul_left_cancel₀ (pow_ne_zero 2 (ht.ne_zero (by omega))) he)
    have huv := congrArg (· % (q+1)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show u < q+1 by omega), Nat.mod_eq_of_lt (show v < q+1 by omega)] at huv
    subst v
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (Nat.add_left_cancel h)
    obtain rfl : k = l := by omega
    rfl
  have hcard : (A.image F).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨⟨k,u⟩, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨hk,hu⟩ := (spec k u).mp ha
    rw [mem_roots hP, IsRoot.def]
    simpa only [P, F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      pow_mul, mul_comm (w _)] using hm u (k-u) (by omega)
  rw [card_image_of_injOn inj] at hcard
  simp only [A, card_sigma, card_range, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hcard
  have hs := sum_range_id_mul_two (d+1)
  rw [Nat.add_sub_cancel] at hs
  nlinarith only [hcard, hs, show P.natDegree < n by omega]

end ErdosSwarm.Erdos30
