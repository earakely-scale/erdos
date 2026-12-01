import FormalConjectures.ErdosProblems.«30»

/-!
# Erdős Problem 30: the smoothed energy of a Sidon set

We formalize the single-kernel energy estimate in Hou and Zhao, Theorem 2.1
(arXiv:2607.01169). In the square of the smoothed indicator, the diagonal contributes
one copy of the squared kernel norm per element of the Sidon set. The off-diagonal terms
inject into the ordered pairs of distinct kernel positions.
-/

namespace ErdosSwarm.Erdos30

open Finset
open scoped Pointwise

private theorem sum_sq_eq_diag_add_offDiag {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ T, w i) ^ 2 =
      (∑ i ∈ T, w i ^ 2) + ∑ p ∈ T.offDiag, w p.1 * w p.2 := by
  rw [pow_two, sum_mul_sum, ← sum_product' T T (fun i j => w i * w j),
    ← diag_union_offDiag, sum_union (disjoint_diag_offDiag T), sum_diag]
  simp only [pow_two]

/-- The energy of a finite Sidon set smoothed by a finitely supported probability kernel,
as in Hou and Zhao (arXiv:2607.01169, Theorem 2.1). -/
theorem smoothed_energy_le (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (S : Finset ℤ) (K : ℤ → ℝ) (hK0 : ∀ s, 0 ≤ K s) (hKS : ∀ s ∉ S, K s = 0)
    (hK1 : ∑ s ∈ S, K s = 1) :
    ∑ x ∈ A.image (fun a : ℕ => (a : ℤ)) + S, (∑ a ∈ A, K (x - a)) ^ 2 ≤
      1 + ((A.card : ℝ) - 1) * ∑ s ∈ S, K s ^ 2 := by
  classical
  let J := A.image (fun a : ℕ => (a : ℤ)) + S
  let F (x : ℤ) := A.filter fun a : ℕ => x - (a : ℤ) ∈ S
  have hfilter (x : ℤ) (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ a ∈ F x, f (K (x - a)) = ∑ a ∈ A, f (K (x - a)) := by
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    have hs : x - (a : ℤ) ∉ S := fun hs => hn (mem_filter.mpr ⟨ha, hs⟩)
    rw [hKS _ hs, hf]
  change ∑ x ∈ J, (∑ a ∈ A, K (x - a)) ^ 2 ≤ _
  have hsplitJ (x : ℤ) :
      (∑ a ∈ A, K (x - a)) ^ 2 =
        (∑ a ∈ A, K (x - a) ^ 2) +
          ∑ p ∈ (F x).offDiag, K (x - p.1) * K (x - p.2) := by
    have hlinear : ∑ a ∈ F x, K (x - a) = ∑ a ∈ A, K (x - a) :=
      hfilter x id rfl
    rw [← hlinear, sum_sq_eq_diag_add_offDiag, hfilter x (fun y => y ^ 2) (by simp)]
  rw [sum_congr rfl (fun x _ => hsplitJ x), sum_add_distrib]
  have hdiag :
      ∑ x ∈ J, ∑ a ∈ A, K (x - a) ^ 2 = (A.card : ℝ) * ∑ s ∈ S, K s ^ 2 := by
    rw [sum_comm]
    calc
      ∑ a ∈ A, ∑ x ∈ J, K (x - a) ^ 2 = ∑ a ∈ A, ∑ s ∈ S, K s ^ 2 := by
        apply sum_congr rfl
        intro a ha
        let shift (s : ℤ) := (a : ℤ) + s
        have hsub : S.image shift ⊆ J := by
          intro x hx
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
          exact mem_add.mpr ⟨(a : ℤ), mem_image_of_mem _ ha, s, hs, rfl⟩
        rw [← sum_subset hsub, sum_image]
        · apply sum_congr rfl
          intro s _
          change K ((a : ℤ) + s - a) ^ 2 = K s ^ 2
          rw [add_sub_cancel_left]
        · intro s _ t _ heq
          exact add_left_cancel heq
        · intro x _ hx
          have hs : x - (a : ℤ) ∉ S := by
            intro hs
            exact hx (mem_image.mpr ⟨_, hs, by dsimp [shift]; omega⟩)
          rw [hKS _ hs, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hoff :
      ∑ x ∈ J, ∑ p ∈ (F x).offDiag, K (x - p.1) * K (x - p.2) ≤
        ∑ p ∈ S.offDiag, K p.1 * K p.2 := by
    rw [sum_sigma']
    let positions (p : Σ _ : ℤ, ℕ × ℕ) : ℤ × ℤ :=
      (p.1 - (p.2.1 : ℤ), p.1 - (p.2.2 : ℤ))
    have hsub : ((J.sigma fun x => (F x).offDiag).image positions) ⊆ S.offDiag := by
      intro p hp
      obtain ⟨⟨x, a, b⟩, hq, rfl⟩ := mem_image.mp hp
      have hab := mem_offDiag.mp (mem_sigma.mp hq).2
      have ha := (mem_filter.mp hab.1).2
      have hb := (mem_filter.mp hab.2.1).2
      exact mem_offDiag.mpr ⟨ha, hb, by
        change x - (a : ℤ) ≠ x - (b : ℤ)
        have habne : a ≠ b := hab.2.2
        omega⟩
    have hinj : Set.InjOn positions ↑(J.sigma fun x => (F x).offDiag) := by
      rintro ⟨x, a, b⟩ hp ⟨y, c, d⟩ hq heq
      have hab := mem_offDiag.mp (mem_sigma.mp hp).2
      have hcd := mem_offDiag.mp (mem_sigma.mp hq).2
      change (x - (a : ℤ), x - (b : ℤ)) = (y - (c : ℤ), y - (d : ℤ)) at heq
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
      have hadd : a + d = c + b := by omega
      rcases hA a (mem_filter.mp hab.1).1 c (mem_filter.mp hcd.1).1
          d (mem_filter.mp hcd.2.1).1 b (mem_filter.mp hab.2.1).1 hadd with
        ⟨rfl, rfl⟩ | ⟨he, _⟩
      · have : x = y := by omega
        subst y
        rfl
      · exact (hab.2.2 he).elim
    calc
      _ = ∑ p ∈ (J.sigma fun x => (F x).offDiag).image positions, K p.1 * K p.2 :=
        (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (hK0 p.1) (hK0 p.2))
  have hmass := sum_sq_eq_diag_add_offDiag S K
  rw [hK1] at hmass
  rw [hdiag]
  linarith

end ErdosSwarm.Erdos30
