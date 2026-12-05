import ErdosSwarm.Erdos530ConditionalProjection
import ErdosSwarm.Erdos530ZModCount
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Sidon points in the fibres of a projection for Erdős problem 530

Every ordered pair of distinct points of a Sidon set in one fibre uses a different
nonzero source difference killed by the projection. This bounds the benefit of
keeping several points in a cell of a target template. For a uniform linear map,
each nonzero source difference is killed with probability `1 / |W|`.
-/

namespace ErdosSwarm.Erdos530KernelDifferences

open Finset
open scoped Pointwise BigOperators

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

/-- Nonzero differences of points of `A` killed by `L`, counted without multiplicity. -/
def kernelDifferences (A : Finset V) (L : V →+ W) : Finset V :=
  ((A - A).erase 0).filter fun d => L d = 0

/-- Ordered pairs of distinct Sidon points in the same fibre use distinct kernel differences. -/
theorem sum_fiber_card_mul_pred_le {A S : Finset V} (hSA : S ⊆ A)
    (hS : IsSidon (S : Set V)) (L : V →+ W) :
    (∑ y ∈ S.image L, let k := (S.filter fun x => L x = y).card
                      k * (k - 1)) ≤ (kernelDifferences A L).card := by
  let pairs := S.offDiag.filter fun u => L u.1 = L u.2
  have fiber (y : W) : pairs.filter (fun u => L u.1 = y) =
      (S.filter fun x => L x = y).offDiag := by
    ext u
    simp only [pairs, mem_filter, mem_offDiag]
    grind
  have count := card_eq_sum_card_fiberwise (s := pairs) (t := S.image L)
    (f := fun u => L u.1) (fun u hu =>
      mem_image_of_mem L (mem_offDiag.mp (mem_filter.mp hu).1).1)
  simp_rw [fiber, offDiag_card, ← Nat.mul_sub_one] at count
  rw [← count]
  apply card_le_card_of_injOn (fun u => u.1 - u.2)
  · intro u hu
    obtain ⟨hp, heq⟩ := mem_filter.mp hu
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mpr hab, sub_mem_sub (hSA ha) (hSA hb)⟩,
      (map_sub L _ _).trans (sub_eq_zero.mpr heq)⟩
  · have hinj : (S.offDiag : Set (V × V)).InjOn (fun u => u.1 - u.2) := by
      simpa only [coe_offDiag] using sidon_injOn_sub_offDiag hS
    exact hinj.mono (filter_subset _ _)

/-- Two directed differences are needed for each point in excess of one per occupied fibre. -/
theorem two_mul_excess_le {A S : Finset V} (hSA : S ⊆ A) (hS : IsSidon (S : Set V))
    (L : V →+ W) : 2 * (S.card - (S.image L).card) ≤ (kernelDifferences A L).card := by
  let k (y : W) := (S.filter fun x => L x = y).card
  have step (n : ℕ) : 2 * n ≤ 2 + n * (n - 1) := by
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        simp only [Nat.succ_sub_one]
        nlinarith
  have hcount : 2 * S.card ≤ 2 * (S.image L).card + ∑ y ∈ S.image L, k y * (k y - 1) := calc
    2 * S.card = ∑ y ∈ S.image L, 2 * k y := by
      rw [← mul_sum, card_eq_sum_card_image L S]
    _ ≤ ∑ y ∈ S.image L, (2 + k y * (k y - 1)) := sum_le_sum fun y _ => step (k y)
    _ = _ := by simp [sum_add_distrib, mul_comm]
  have hpairs := sum_fiber_card_mul_pred_le hSA hS L
  change (∑ y ∈ S.image L, k y * (k y - 1)) ≤ _ at hpairs
  omega

/-- The occupied cells of any target template control every Sidon subset above it. -/
theorem two_mul_card_le_of_image_subset {A S : Finset V} (hSA : S ⊆ A)
    (hS : IsSidon (S : Set V)) (L : V →+ W) {T : Finset W} (hST : S.image L ⊆ T) :
    2 * S.card ≤ 2 * (A.image L ∩ T).card + (kernelDifferences A L).card := by
  have hI : S.image L ⊆ A.image L ∩ T :=
    fun _ hy => mem_inter.mpr ⟨image_mono L hSA hy, hST hy⟩
  have himage := card_le_card hI
  have hexcess := two_mul_excess_le hSA hS L
  omega

/-- A target set may be chosen after the map. Its occupied cells and the killed differences
bound the largest Sidon subset of its full preimage in `A`. -/
theorem maxSidonSubsetCard_preimage_le (A : Finset V) (L : V →+ W) (T : Finset W) :
    (A.filter fun x => L x ∈ T).maxSidonSubsetCard ≤
      (A.image L ∩ T).card + (kernelDifferences A L).card / 2 := by
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S hS
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hS
  have hST := mem_powerset.mp hsub
  have hSA := hST.trans (filter_subset _ _)
  have himage : S.image L ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hST hx)).2
  have h := two_mul_card_le_of_image_subset hSA hsid L himage
  omega

/-- Each nonzero difference is killed by a fraction `1 / |W|` of all linear maps. -/
theorem expect_card_kernelDifferences (F : Type*) [Field F] [Module F V] [Module F W]
    [Fintype W] [Fintype (V →ₗ[F] W)] (A : Finset V) :
    (𝔼 L : V →ₗ[F] W, ((kernelDifferences A L.toAddMonoidHom).card : ℝ)) =
      (((A - A).erase 0).card : ℝ) / Fintype.card W := by
  have kill (d : V) (hd : d ≠ 0) :
      (𝔼 L : V →ₗ[F] W, if L d = 0 then (1 : ℝ) else 0) = 1 / Fintype.card W := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole,
      div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, mul_comm]
    exact_mod_cast (by simpa only [map_zero] using
      (Erdos530ConditionalProjection.card_pair_collision (F := F) (W := W) hd) :
        Fintype.card W * (univ.filter fun L : V →ₗ[F] W => L d = 0).card =
          Fintype.card (V →ₗ[F] W))
  have expand (L : V →ₗ[F] W) : ((kernelDifferences A L.toAddMonoidHom).card : ℝ) =
      ∑ d ∈ (A - A).erase 0, if L d = 0 then (1 : ℝ) else 0 := by
    change ((((A - A).erase 0).filter fun d => L d = 0).card : ℝ) = _
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [expand]
  rw [expect_sum_comm]
  calc
    _ = ∑ _d ∈ (A - A).erase 0, (1 : ℝ) / Fintype.card W :=
      sum_congr rfl fun d hd => kill d (mem_erase.mp hd).1
    _ = _ := by simp [div_eq_mul_inv]

/-- Expected excess above the occupied target cells, even for a map-dependent template.
Natural subtraction counts only positive excess. -/
theorem expect_excess_preimage_le (F : Type*) [Field F] [Module F V] [Module F W]
    [Fintype W] [Fintype (V →ₗ[F] W)] (A : Finset V) (T : (V →ₗ[F] W) → Finset W) :
    (𝔼 L : V →ₗ[F] W, (((A.filter fun x => L x ∈ T L).maxSidonSubsetCard -
      (A.image L ∩ T L).card : ℕ) : ℝ)) ≤
      (((A - A).erase 0).card : ℝ) / (2 * Fintype.card W) := by
  let excess (L : V →ₗ[F] W) :=
    (A.filter fun x => L x ∈ T L).maxSidonSubsetCard - (A.image L ∩ T L).card
  have point (L : V →ₗ[F] W) : 2 * excess L ≤ (kernelDifferences A L.toAddMonoidHom).card := by
    have h := maxSidonSubsetCard_preimage_le A L.toAddMonoidHom (T L)
    change (A.filter fun x => L x ∈ T L).maxSidonSubsetCard ≤
      (A.image L ∩ T L).card + _ at h
    dsimp [excess]
    omega
  have havg : 2 * (𝔼 L : V →ₗ[F] W, (excess L : ℝ)) ≤
      (((A - A).erase 0).card : ℝ) / Fintype.card W := by
    rw [mul_expect, ← expect_card_kernelDifferences (W := W) F A]
    exact expect_le_expect fun L _ => by exact_mod_cast point L
  change (𝔼 L : V →ₗ[F] W, (excess L : ℝ)) ≤ _
  rw [mul_comm (2 : ℝ), ← div_div]
  linarith

end ErdosSwarm.Erdos530KernelDifferences
