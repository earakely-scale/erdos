import Mathlib

/-!
# Moment rows on a support with few breaks

Shift a relation between the rows. It can fail only at the breaks B,
where the first |B| moments force its residuals to vanish. Iteration
at one point then separates all the frequencies. This is the linear
algebra used to count long gaps for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset Matrix

variable {K ι α : Type*} [Field K] [Fintype ι]

private theorem moments_separate {f v : ι → K} (hf : Function.Injective f)
    (hm : ∀ r < Fintype.card ι, ∑ i, v i * f i ^ r = 0) : ∀ i, v i = 0 := by
  let e := (Fintype.equivFin ι).symm
  have hv : v ∘ e = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hf.comp e.injective)
    intro j
    exact (e.sum_comp (fun i => v i * f i ^ j.val)).trans (hm _ j.isLt)
  intro i
  simpa [e] using congrFun hv (e.symm i)

variable (U B : Finset α) (hB : B ⊆ U) (w z : α → K)
    (hw : ∀ x ∈ U, w x ≠ 0) (hz : Set.InjOn z B)
    (V : ι → α → K) (f : ι → K) (hf : Function.Injective f)
    (hx : ∃ x ∈ U, ∀ i, V i x ≠ 0)
    (hs : ∀ x ∈ U, x ∉ B → ∃ y ∈ U, ∀ i, V i y = f i * V i x)
    (hm : ∀ i, ∀ r < B.card, ∑ x ∈ U, V i x * w x * z x ^ r = 0)

include hB hw hz hf hx hs hm

/-- Moment cancellation across the breaks forces full row rank. -/
theorem linearIndependent_of_shift_moments :
    LinearIndependent K (fun i (x : U) => V i x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P (n : ℕ) (x : α) := ∑ i, (c i * f i ^ n) * V i x
  have step (n : ℕ) : ∀ x ∈ U, P n x = 0 := by
    induction n with
    | zero =>
      intro x h
      simpa [P, Finset.sum_apply] using congrFun hc (⟨x,h⟩ : U)
    | succ n ih =>
      have off (x) (h : x ∈ U) (hn : x ∉ B) : P (n+1) x = 0 := by
        obtain ⟨y, hy, he⟩ := hs x h hn
        simpa only [P, he, pow_succ, mul_assoc] using ih y hy
      have on : ∀ x : B, P (n+1) x.val * w x.val = 0 := by
        apply moments_separate (f := fun x : B => z x.val)
          (fun x y he => Subtype.ext (hz x.property y.property he))
        intro r hr
        rw [Fintype.card_coe] at hr
        change (∑ x ∈ B.attach, P (n+1) x.val * w x.val * z x.val ^ r) = 0
        rw [sum_attach B (fun x => P (n+1) x * w x * z x ^ r), sum_subset hB]
        · simp only [P, sum_mul]
          rw [sum_comm]
          apply sum_eq_zero
          intro i _
          simpa only [mul_sum, mul_assoc, mul_zero] using
            congrArg (fun b => (c i * f i ^ (n+1)) * b) (hm i r hr)
        · intro x h hn
          rw [off x h hn, zero_mul, zero_mul]
      intro x h
      by_cases hb : x ∈ B
      · exact (mul_eq_zero.mp (on ⟨x,hb⟩)).resolve_right (hw x h)
      exact off x h hb
  obtain ⟨x,h,hn⟩ := hx
  have hv : ∀ i, c i * V i x = 0 := by
    apply moments_separate hf
    intro r _
    simpa only [P, mul_right_comm (c _) (f _ ^ r)] using step r x h
  exact fun i => (mul_eq_zero.mp (hv i)).resolve_right (hn i)

/-- If the same weights annihilate pairwise products, the support
contains at least twice as many points as there are rows. -/
theorem twice_card_le_of_shift_moments
    (hp : ∀ i j, ∑ x ∈ U, V i x * w x * V j x = 0) :
    2 * Fintype.card ι ≤ U.card := by
  classical
  let A : Matrix ι U K := of fun i x => V i x.val
  let D := diagonal fun x : U => w x.val
  have hd : D.det ≠ 0 := by
    rw [show D.det = _ from det_diagonal]
    exact prod_ne_zero_iff.mpr fun x _ => hw x.val x.property
  have ha : LinearIndependent K A.row :=
    linearIndependent_of_shift_moments U B hB w z hw hz V f hf hx hs hm
  have hp' : A * D * Aᵀ = 0 := by
    ext i j
    have h := hp i j
    rw [← sum_attach U] at h
    rw [mul_apply, Matrix.zero_apply]
    convert h using 1
    change (∑ x ∈ U.attach, (A * D) i x * Aᵀ x j) = _
    exact sum_congr rfl fun x _ => by simp only [A, D, mul_diagonal, transpose_apply, of_apply]
  have h := rank_add_rank_le_card_of_mul_eq_zero hp'
  rw [rank_mul_eq_left_of_det_ne_zero D A hd, rank_transpose, ha.rank_matrix,
    Fintype.card_coe, ← two_mul] at h
  exact h

end ErdosSwarm.Erdos30
