import ErdosSwarm.Erdos530KernelDifferences
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev

/-!
# Variance of weighted collisions under a uniform linear map

Proposition 7.2 of the October 2026 sidon-palomar report uses the probability
that a random plane map kills a single nonzero difference. Two differences
on distinct source lines are killed independently. Summing their covariances
gives an exact variance for arbitrary real weights, including the ordered
difference multiplicities of a sample.
-/

namespace ErdosSwarm.Erdos530KernelVariance

open Finset Erdos530ConditionalProjection
open scoped BigOperators Pointwise

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [DecidableEq W]

/-- Total weight of the vectors in `D` killed by a given map. -/
noncomputable def kernelWeight (D : Finset V) (w : V → ℝ) (L : V →ₗ[F] W) : ℝ :=
  ∑ d ∈ D.filter (fun d => L d = 0), w d

/-- The zero-one indicator that a map kills a specified vector. -/
def kernelIndicator (L : V →ₗ[F] W) (d : V) : ℝ := if L d = 0 then 1 else 0

/-- Two nonzero scalar multiples have the same indicator for every map. -/
theorem kernelIndicator_eq_of_mem_span {d e : V} (he : e ≠ 0)
    (h : e ∈ Submodule.span F {d}) (L : V →ₗ[F] W) :
    kernelIndicator L e = kernelIndicator L d := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have ha₀ : a ≠ 0 := by rintro rfl; exact he (by simpa using ha.symm)
  simp [kernelIndicator, ← ha, map_smul, ha₀]

private theorem kernelWeight_eq_sum (D : Finset V) (w : V → ℝ) (L : V →ₗ[F] W) :
    kernelWeight D w L = ∑ d ∈ D, w d * kernelIndicator L d := by
  simp [kernelWeight, kernelIndicator, sum_filter, mul_ite]

variable [Fintype W] [Fintype (V →ₗ[F] W)]

private theorem expect_killed {d : V} (hd : d ≠ 0) :
    (𝔼 L : V →ₗ[F] W, kernelIndicator L d) = 1 / Fintype.card W := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [kernelIndicator, sum_boole]
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, mul_comm]
  exact_mod_cast (by simpa only [map_zero] using (card_pair_collision (F := F) (W := W) hd) :
    Fintype.card W * (univ.filter fun L : V →ₗ[F] W => L d = 0).card = Fintype.card (V →ₗ[F] W))

/-- Each nonzero vector contributes its weight divided by the target order. -/
theorem expect_kernelWeight (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) :
    (𝔼 L : V →ₗ[F] W, kernelWeight D w L) = (∑ d ∈ D, w d) / Fintype.card W := by
  simp_rw [kernelWeight_eq_sum, expect_sum_comm, ← mul_expect]
  rw [sum_div]
  exact sum_congr rfl fun d hd => by
    rw [expect_killed (fun h => hD (h ▸ hd))]
    ring

open Classical in
private theorem expect_killed_mul {d e : V} (hd : d ≠ 0) :
    (𝔼 L : V →ₗ[F] W, kernelIndicator L d * kernelIndicator L e) =
      if e ∈ Submodule.span F {d} then 1 / (Fintype.card W : ℝ)
      else 1 / (Fintype.card W : ℝ) ^ 2 := by
  have indicator (L : V →ₗ[F] W) : kernelIndicator L d * kernelIndicator L e =
      if L d = 0 ∧ L e = 0 then (1 : ℝ) else 0 := by
    by_cases hx : L d = 0 <;> simp [kernelIndicator, hx]
  simp_rw [indicator]
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  split_ifs with he
  · have h := card_triple_collision_of_mem (F := F) (W := W) (a := 0) (b := d) (c := e)
      hd.symm (by simpa using he)
    simp only [map_zero, eq_comm (a := (0 : W))] at h
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  · have h := card_triple_collision_of_notMem (F := F) (W := W) (a := 0) (b := d) (c := e)
      hd.symm (by simpa using he)
    simp only [map_zero, eq_comm (a := (0 : W))] at h
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h

open Classical in
/-- Vectors on distinct lines have zero covariance. On a common line the covariance
is the variance of a single zero-one indicator with mean `1 / q`. -/
theorem kernelIndicator_covariance {d e : V} (hd : d ≠ 0) (he : e ≠ 0) :
    let q := (Fintype.card W : ℝ)
    (𝔼 L : V →ₗ[F] W, (kernelIndicator L d - 1 / q) * (kernelIndicator L e - 1 / q)) =
      if e ∈ Submodule.span F {d} then (q - 1) / q ^ 2 else 0 := by
  let q := (Fintype.card W : ℝ)
  have poly (x y : ℝ) : (x - 1 / q) * (y - 1 / q) =
      x * y - (1 / q) * x - (1 / q) * y + (1 / q) ^ 2 := by ring
  change (𝔼 L : V →ₗ[F] W, (kernelIndicator L d - 1 / q) * (kernelIndicator L e - 1 / q)) = _
  simp_rw [poly]
  rw [expect_add_distrib, expect_sub_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect,
    Fintype.expect_const, expect_killed hd, expect_killed he, expect_killed_mul hd]
  dsimp only [q]
  split_ifs <;> field_simp <;> ring

open Classical in
/-- Ordered pairs of source vectors on the same line contribute the entire variance. -/
theorem variance_kernelWeight (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) :
    let q := (Fintype.card W : ℝ)
    (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (∑ d ∈ D, w d) / q) ^ 2) =
      (q - 1) / q ^ 2 * ∑ d ∈ D, ∑ e ∈ D.filter (fun e => e ∈ Submodule.span F {d}), w d * w e := by
  let q := (Fintype.card W : ℝ)
  let c := (q - 1) / q ^ 2
  let Z (L : V →ₗ[F] W) (d : V) := kernelIndicator L d - 1 / q
  have centered (L : V →ₗ[F] W) : kernelWeight D w L - (∑ d ∈ D, w d) / q =
      ∑ d ∈ D, w d * Z L d := by
    rw [kernelWeight_eq_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by dsimp [Z]; ring
  have expand (L : V →ₗ[F] W) : (kernelWeight D w L - (∑ d ∈ D, w d) / q) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, (w d * w e) * (Z L d * Z L e) := by
    rw [centered, sq, sum_mul_sum]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  change (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (∑ d ∈ D, w d) / q) ^ 2) = c * _
  simp_rw [expand, expect_sum_comm, ← mul_expect]
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro e he
  change (w d * w e) * (𝔼 L : V →ₗ[F] W,
    (kernelIndicator L d - 1 / q) * (kernelIndicator L e - 1 / q)) = _
  rw [kernelIndicator_covariance (fun h => hD (h ▸ hd)) (fun h => hD (h ▸ he))]
  split_ifs <;> simp [c, q, mul_comm]

private theorem same_line_iff {d e : V} (he : e ≠ 0) :
    e ∈ Submodule.span F {d} ↔ Submodule.span F {e} = Submodule.span F {d} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have ha₀ : a ≠ 0 := by rintro rfl; exact he (by simpa using ha.symm)
    rw [← ha, Submodule.span_singleton_smul_eq ha₀.isUnit]
  · intro h
    exact h ▸ Submodule.mem_span_singleton_self e

open Classical in
/-- Equivalently, each source line contributes the square of its total weight. -/
theorem variance_kernelWeight_eq_sum_line_sq (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) :
    let q := (Fintype.card W : ℝ)
    let line := fun d : V => Submodule.span F {d}
    (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (∑ d ∈ D, w d) / q) ^ 2) =
      (q - 1) / q ^ 2 * ∑ U ∈ D.image line, (∑ e ∈ D.filter (fun e => line e = U), w e) ^ 2 := by
  let line := fun d : V => Submodule.span F {d}
  let fibre (U : Submodule F V) := D.filter fun e => line e = U
  dsimp only
  rw [variance_kernelWeight (W := W) D hD w]
  congr 1
  have agree (d : V) : D.filter (fun e => e ∈ Submodule.span F {d}) = fibre (line d) :=
    filter_congr fun e he => same_line_iff (fun h => hD (h ▸ he))
  simp_rw [agree, ← mul_sum]
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem line hd)
    (fun d => w d * ∑ e ∈ fibre (line d), w e)]
  apply sum_congr rfl
  intro U _
  change (∑ d ∈ fibre U, w d * ∑ e ∈ fibre (line d), w e) = (∑ e ∈ fibre U, w e) ^ 2
  rw [sq, sum_mul]
  exact sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]

open Classical in
/-- A uniform bound on the number of supported vectors per line gives an energy bound. -/
theorem variance_kernelWeight_le (D : Finset V) (hD : 0 ∉ D) (w : V → ℝ) {m : ℕ}
    (hm : ∀ d ∈ D, (D.filter fun e => e ∈ Submodule.span F {d}).card ≤ m) :
    let q := (Fintype.card W : ℝ)
    (𝔼 L : V →ₗ[F] W, (kernelWeight D w L - (∑ d ∈ D, w d) / q) ^ 2) ≤
      (q - 1) / q ^ 2 * m * ∑ d ∈ D, w d ^ 2 := by
  let line := fun d : V => Submodule.span F {d}
  let fibre (U : Submodule F V) := D.filter fun e => line e = U
  dsimp only
  rw [variance_kernelWeight_eq_sum_line_sq (W := W) D hD w, mul_assoc]
  have hq : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos (α := W)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr hq) (sq_nonneg _))
  calc
    _ ≤ ∑ U ∈ D.image line, (m : ℝ) * ∑ d ∈ fibre U, w d ^ 2 := by
      apply sum_le_sum
      intro U hU
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hU
      have eqf : fibre (line d) = D.filter fun e => e ∈ Submodule.span F {d} :=
        filter_congr fun e he => (same_line_iff (fun h => hD (h ▸ he))).symm
      have hcard : ((fibre (line d)).card : ℝ) ≤ m := by exact_mod_cast eqf ▸ hm d hd
      exact (sq_sum_le_card_mul_sum_sq (s := fibre (line d)) (f := w)).trans
        (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by rw [← mul_sum, sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem line hd)]

section Pairs

variable [DecidableEq V]

/-- The ordered pair multiplicity at a nonzero source difference. -/
def differenceMultiplicity (A : Finset V) (d : V) : ℕ :=
  (A.offDiag.filter fun a => a.1 - a.2 = d).card

/-- All ordered pairs of distinct points occur once when grouped by their difference. -/
theorem sum_differenceMultiplicity (A : Finset V) :
    ∑ d ∈ (A - A).erase 0, differenceMultiplicity A d = A.card * (A.card - 1) := by
  have cover (a : V × V) (ha : a ∈ A.offDiag) : a.1 - a.2 ∈ (A - A).erase 0 := by
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp ha
    exact mem_erase.mpr ⟨sub_ne_zero.mpr hxy, sub_mem_sub hx hy⟩
  calc
    _ = A.offDiag.card := (card_eq_sum_card_fiberwise cover).symm
    _ = _ := by rw [offDiag_card, Nat.mul_sub_one]

omit [Fintype W] [Fintype (V →ₗ[F] W)] in
/-- Weighting killed differences by multiplicity counts exactly the ordered off-diagonal
pairs of sample points with equal images. -/
theorem kernelWeight_differenceMultiplicity (A : Finset V) (L : V →ₗ[F] W) :
    kernelWeight ((A - A).erase 0) (fun d => (differenceMultiplicity A d : ℝ)) L =
      (A.offDiag.filter fun a => L a.1 = L a.2).card := by
  let D := ((A - A).erase 0).filter fun d => L d = 0
  have equiv (u : V × V) (hu : u ∈ A.offDiag) :
      u.1 - u.2 ∈ D ↔ L u.1 = L u.2 := by
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hu
    simp [D, sub_ne_zero.mpr hxy, sub_mem_sub hx hy, map_sub, sub_eq_zero]
  have h := sum_card_fiberwise_eq_card_filter A.offDiag D (fun u => u.1 - u.2)
  rw [filter_congr equiv] at h
  change (∑ d ∈ D, ((A.offDiag.filter fun u => u.1 - u.2 = d).card : ℝ)) = _
  exact_mod_cast h

/-- Mean number of ordered collisions, with the diagonal omitted. -/
theorem expect_orderedCollisions (A : Finset V) :
    (𝔼 L : V →ₗ[F] W, ((A.offDiag.filter fun a => L a.1 = L a.2).card : ℝ)) =
      (A.card * (A.card - 1) : ℕ) / (Fintype.card W : ℝ) := by
  simp_rw [← kernelWeight_differenceMultiplicity]
  rw [expect_kernelWeight _ (notMem_erase 0 _) _, ← Nat.cast_sum, sum_differenceMultiplicity]

open Classical in
/-- The variance of the ordered collision count weights each collinear pair of differences
by the product of its two representation counts. -/
theorem variance_orderedCollisions (A : Finset V) :
    let q := (Fintype.card W : ℝ)
    let D := (A - A).erase 0
    (𝔼 L : V →ₗ[F] W, (((A.offDiag.filter fun a => L a.1 = L a.2).card : ℝ) -
      (A.card * (A.card - 1) : ℕ) / q) ^ 2) = (q - 1) / q ^ 2 *
        ∑ d ∈ D, ∑ e ∈ D.filter (fun e => e ∈ Submodule.span F {d}),
          (differenceMultiplicity A d : ℝ) * differenceMultiplicity A e := by
  simpa only [kernelWeight_differenceMultiplicity, ← Nat.cast_sum, sum_differenceMultiplicity] using
    variance_kernelWeight (F := F) (W := W) ((A - A).erase 0) (notMem_erase 0 _)
      (fun d => (differenceMultiplicity A d : ℝ))

end Pairs
end ErdosSwarm.Erdos530KernelVariance
