import ErdosSwarm

/-! # Root-import checks for weighted projection collisions -/

namespace CheckKernelVariance

open Finset ErdosSwarm.Erdos530KernelVariance ErdosSwarm.Erdos530KernelDifferences
open scoped BigOperators Pointwise

section General

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [DecidableEq V] [DecidableEq W]
  [Fintype W] [Fintype (V →ₗ[F] W)]

example (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) :
    (𝔼 L : V →ₗ[F] W, ∑ d ∈ D.filter (fun d => L d = 0), w d) =
      (∑ d ∈ D, w d) / Fintype.card W := expect_kernelWeight D hD w

open Classical in
example (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) :
    let C (L : V →ₗ[F] W) := ∑ d ∈ D.filter (fun d => L d = 0), w d
    let q := (Fintype.card W : ℝ)
    (𝔼 L, (C L - (𝔼 M, C M)) ^ 2) = (q - 1) / q ^ 2 *
      ∑ d ∈ D, ∑ e ∈ D.filter (fun e => e ∈ Submodule.span F {d}), w d * w e := by
  change (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (𝔼 M : V →ₗ[F] W, kernelWeight D w M)) ^ 2) = _
  rw [expect_kernelWeight D hD w]
  exact variance_kernelWeight D hD w

open Classical in
example (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) {m : ℕ}
    (hm : ∀ d ∈ D, (D.filter fun e => e ∈ Submodule.span F {d}).card ≤ m) :
    let q := (Fintype.card W : ℝ)
    (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (𝔼 M : V →ₗ[F] W, kernelWeight D w M)) ^ 2) ≤
      (q - 1) / q ^ 2 * m * ∑ d ∈ D, w d ^ 2 := by
  dsimp only
  rw [expect_kernelWeight D hD w]
  exact variance_kernelWeight_le D hD w hm

example (w : V → ℝ) : (𝔼 L : V →ₗ[F] W, (kernelWeight ∅ w L) ^ 2) = 0 := by
  simpa using variance_kernelWeight (F := F) (W := W) ∅ (by simp) w

example (D : Finset V) (w : V → ℝ) (hD : 0 ∉ D) [Unique W] :
    (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - ∑ d ∈ D, w d) ^ 2) = 0 := by
  simpa [Fintype.card_unique] using variance_kernelWeight (F := F) (W := W) D hD w

example (A : Finset V) (L : V →ₗ[F] W) :
    kernelWeight ((A - A).erase 0) (fun _ => 1) L = (kernelDifferences A L.toAddMonoidHom).card := by
  rw [kernelWeight, sum_const, nsmul_eq_mul, mul_one, kernelDifferences]
  apply congrArg (fun s : Finset V => (s.card : ℝ))
  exact filter_congr_decidable _ _ _

example (A : Finset V) :
    (𝔼 L : V →ₗ[F] W, ((A.offDiag.filter fun u => L u.1 = L u.2).card : ℝ)) =
      (A.card * (A.card - 1) : ℕ) / (Fintype.card W : ℝ) := expect_orderedCollisions A

end General

private abbrev Pt := ZMod 3 × ZMod 3
private def triangle : Finset Pt := {(0, 0), (0, 1), (1, 0)}
private def dot (a x : Pt) : ZMod 3 := a.1 * x.1 + a.2 * x.2
private def countCollisions {α : Type*} [DecidableEq α] (f : Pt → α) : ℕ :=
  (triangle.offDiag.filter fun u => f u.1 = f u.2).card

-- Direct matrix enumeration gives scalar mean 2 and variance 8/3.
example : (∑ a : Pt, countCollisions (dot a)) = 18 ∧
    (∑ a : Pt, countCollisions (dot a) ^ 2) = 60 := by decide +kernel

-- In the plane the 81 maps give mean 2/3 and variance 32/27.
example : (∑ a : Pt × Pt, countCollisions (fun x => (dot a.1 x, dot a.2 x))) = 54 ∧
    (∑ a : Pt × Pt, countCollisions (fun x => (dot a.1 x, dot a.2 x)) ^ 2) = 132 := by
  decide +kernel

private def signedWeight {α : Type*} [Zero α] [DecidableEq α] (f : Pt → α) : ℤ :=
  (if f (1, 0) = 0 then 2 else 0) - (if f (2, 0) = 0 then 1 else 0) +
  (if f (0, 1) = 0 then 3 else 0) + (if f (0, 2) = 0 then 1 else 0) -
  (if f (1, 1) = 0 then 2 else 0)

-- All nine scalar maps give mean 1 and variance 14/3 with these signed weights.
example : (∑ a : Pt, signedWeight (dot a)) = 9 ∧
    (∑ a : Pt, signedWeight (dot a) ^ 2) = 51 := by decide +kernel

-- All 81 plane maps give mean 1/3 and variance 56/27.
example : (∑ a : Pt × Pt, signedWeight (fun x => (dot a.1 x, dot a.2 x))) = 27 ∧
    (∑ a : Pt × Pt, signedWeight (fun x => (dot a.1 x, dot a.2 x)) ^ 2) = 177 := by
  decide +kernel

#print axioms ErdosSwarm.Erdos530KernelVariance.kernelIndicator_eq_of_mem_span
#print axioms ErdosSwarm.Erdos530KernelVariance.kernelIndicator_covariance
#print axioms ErdosSwarm.Erdos530KernelVariance.expect_kernelWeight
#print axioms ErdosSwarm.Erdos530KernelVariance.variance_kernelWeight
#print axioms ErdosSwarm.Erdos530KernelVariance.variance_kernelWeight_eq_sum_line_sq
#print axioms ErdosSwarm.Erdos530KernelVariance.variance_kernelWeight_le
#print axioms ErdosSwarm.Erdos530KernelVariance.sum_differenceMultiplicity
#print axioms ErdosSwarm.Erdos530KernelVariance.kernelWeight_differenceMultiplicity
#print axioms ErdosSwarm.Erdos530KernelVariance.expect_orderedCollisions
#print axioms ErdosSwarm.Erdos530KernelVariance.variance_orderedCollisions

end CheckKernelVariance
