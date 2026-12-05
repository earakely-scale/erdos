import ErdosSwarm

/-! # Root-import checks for Sidon multiplicities in projection fibres -/

namespace CheckKernelDifferences

open Finset ErdosSwarm.Erdos530KernelDifferences
open scoped BigOperators Pointwise

section Group

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

example (L : V →+ W) : kernelDifferences ∅ L = ∅ := by simp [kernelDifferences]

example (A : Finset V) : kernelDifferences A (0 : V →+ W) = (A - A).erase 0 := by
  simp [kernelDifferences]

-- The template can depend on the particular projection.
example {A S : Finset V} (hSA : S ⊆ A) (hS : IsSidon (S : Set V)) (L : V →+ W)
    (T : (V →+ W) → Finset W) (hST : S.image L ⊆ T L) :
    2 * S.card ≤ 2 * (A.image L ∩ T L).card +
      (((A - A).erase 0).filter fun d => L d = 0).card :=
  two_mul_card_le_of_image_subset hSA hS L hST

example (A : Finset V) (T : (V →+ W) → Finset W) (L : V →+ W) :
    (A.filter fun x => L x ∈ T L).maxSidonSubsetCard ≤
      (A.image L ∩ T L).card + (((A - A).erase 0).filter fun d => L d = 0).card / 2 :=
  maxSidonSubsetCard_preimage_le A L (T L)

example (F : Type*) [Field F] [Module F V] [Module F W] [Fintype W] [Fintype (V →ₗ[F] W)]
    (A : Finset V) :
    (∑ L : V →ₗ[F] W, ((((A - A).erase 0).filter fun d => L d = 0).card : ℝ)) /
        Fintype.card (V →ₗ[F] W) = (((A - A).erase 0).card : ℝ) / Fintype.card W := by
  change (∑ L : V →ₗ[F] W, ((kernelDifferences A L.toAddMonoidHom).card : ℝ)) / _ = _
  rw [← Fintype.expect_eq_sum_div_card]
  exact expect_card_kernelDifferences F A

end Group

private abbrev K := ZMod 3
private abbrev Plane := K × K
private def triangle : Finset Plane := {(0, 0), (0, 1), (1, 0)}
private def proj : Plane →+ K := AddMonoidHom.fst K K

-- Both directed-difference bounds and the maximum over the whole preimage are attained.
example :
    let k (y : K) := (triangle.filter fun x => proj x = y).card
    let D := kernelDifferences univ proj
    IsSidon (triangle : Set Plane) ∧ k 0 = 2 ∧ k 1 = 1 ∧ D.card = 2 ∧
      (∑ y ∈ triangle.image proj, k y * (k y - 1)) = D.card ∧
      2 * (triangle.card - (triangle.image proj).card) = D.card ∧
      (univ.filter fun x : Plane => proj x ∈ ({0, 1} : Finset K)).maxSidonSubsetCard =
        (triangle.image proj).card + D.card / 2 := by decide +kernel

-- In characteristic two, any two distinct points have equal doubled sums.
example :
    let U : Finset (ZMod 2 × ZMod 2) := univ
    let B : Finset (ZMod 2 × ZMod 2) := {(0, 0), (0, 1)}
    ¬ IsSidon (B : Set (ZMod 2 × ZMod 2)) ∧
      U.maxSidonSubsetCard = 1 ∧ (kernelDifferences U (0 : _ →+ ZMod 2)).card = 3 := by
  decide +kernel

private def byColumns : (Plane × Plane) ≃ (Plane →ₗ[K] Plane) :=
  let e := (LinearMap.ringLmapEquivSelf K K Plane).symm.toEquiv
  (e.prodCongr e).trans (LinearMap.coprodEquiv K).toEquiv

private instance : Fintype (Plane →ₗ[K] Plane) := Fintype.ofEquiv _ byColumns

example (T : (Plane →ₗ[K] Plane) → Finset Plane) :
    (𝔼 L : Plane →ₗ[K] Plane, (((univ.filter fun x => L x ∈ T L).maxSidonSubsetCard -
      (((univ : Finset Plane).image L) ∩ T L).card : ℕ) : ℝ)) ≤ 4 / 9 := by
  refine (expect_excess_preimage_le K (univ : Finset Plane) T).trans_eq ?_
  have hd : (((univ : Finset Plane) - univ).erase 0).card = 8 := by decide +kernel
  rw [hd]
  norm_num [Fintype.card_prod, ZMod.card]

private def killed (ab : Plane × Plane) : ℕ :=
  ((univ.erase (0 : Plane)).filter fun d => d.1 • ab.1 + d.2 • ab.2 = 0).card

-- Direct enumeration by the two columns includes each of the 81 maps exactly once.
example :
    (univ.filter fun ab => killed ab = 0).card = 48 ∧
    (univ.filter fun ab => killed ab = 2).card = 32 ∧
    (univ.filter fun ab => killed ab = 8).card = 1 := by decide +kernel

example : (𝔼 L : Plane →ₗ[K] Plane, ((kernelDifferences univ L.toAddMonoidHom).card : ℝ)) =
    8 / 9 := by
  have hd : (univ : Finset Plane) - univ = univ := by decide +kernel
  have hsum : (∑ ab : Plane × Plane,
      (kernelDifferences univ (byColumns ab).toAddMonoidHom).card) = 72 := by
    simp only [kernelDifferences, hd]
    change (∑ ab : Plane × Plane, killed ab) = 72
    decide +kernel
  rw [Fintype.expect_eq_sum_div_card, ← byColumns.sum_comp, ← Nat.cast_sum, hsum,
    ← Fintype.card_congr byColumns]
  norm_num [Fintype.card_prod, ZMod.card]

#print axioms ErdosSwarm.Erdos530KernelDifferences.sum_fiber_card_mul_pred_le
#print axioms ErdosSwarm.Erdos530KernelDifferences.two_mul_excess_le
#print axioms ErdosSwarm.Erdos530KernelDifferences.two_mul_card_le_of_image_subset
#print axioms ErdosSwarm.Erdos530KernelDifferences.maxSidonSubsetCard_preimage_le
#print axioms ErdosSwarm.Erdos530KernelDifferences.expect_card_kernelDifferences
#print axioms ErdosSwarm.Erdos530KernelDifferences.expect_excess_preimage_le

end CheckKernelDifferences
