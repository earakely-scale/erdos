import ErdosSwarm.Erdos530BinaryCubic
import ErdosSwarm.Erdos530BinaryProjection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The binary restriction bound for Erdős problem 530

Theorems 2 and 3 of `experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`
extract a strict Sidon set from the binary symbols of a restriction. A field of size
`q = 2^a` gives the bound `q * (1 - exp (-h / q²))` for any number `h` of distinct
symbols. Choosing the scale gives `coefficient * √h`, where the coefficient is
`(1 - x) / √(-log x)` at the unique root of `x + x² + x³ = 1` in `(0,1)`.
-/

namespace ErdosSwarm.Erdos530BinaryRestriction

open Finset Erdos530SymbolSpace

/-- Any dyadic scale gives (4) on a source with injective doubling. The scale
`a = 0` uses a singleton when the source is nonempty. -/
theorem exists_sidon_subset_dyadic {α : Type*} [AddCommMonoid α]
    (hdbl : Function.Injective fun x : α => x + x) (B : Finset α)
    (h : ℕ) (hh : h ≤ classCount (ZMod 2) B) (a : ℕ) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      (2 : ℝ) ^ a * (1 - Real.exp (-(h : ℝ) / ((2 : ℝ) ^ a) ^ 2)) ≤ S.card := by
  classical
  by_cases ha : a = 0
  · subst a
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · have : h = 0 := by simpa using hh
      subst h
      exact ⟨∅, by simp, by simp [IsSidon], by simp⟩
    · refine ⟨{b}, singleton_subset_iff.mpr hb, ?_, ?_⟩
      · simp [IsSidon]
      · simp only [pow_zero, one_pow, div_one, one_mul, card_singleton, Nat.cast_one]
        linarith only [Real.exp_pos (-(h : ℝ))]
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have : Finite (SymbolSpace (ZMod 2) B) := Module.finite_of_finite (ZMod 2)
  let : Fintype (SymbolSpace (ZMod 2) B) := Fintype.ofFinite _
  let X := univ.image (symbol (ZMod 2) B)
  have hF : Fintype.card F = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a ha
  obtain ⟨L, hL⟩ := Erdos530BinaryProjection.exists_projection (W := F × F) X
  let g (b : B) := L (symbol (ZMod 2) B b)
  have hg : PreservesSums B g := fun b c d e he => by
    simpa only [g, ← map_add] using congrArg L (symbol_preservesSums (ZMod 2) B b c d e he)
  obtain ⟨S, hSB, hSid, hcard⟩ :=
    Erdos530BinaryCubic.exists_sidon_subset_of_plane_labels hdbl B g hg
  have himage : X.image L = univ.image g := image_image
  rw [himage, Fintype.card_prod, hF] at hL
  push_cast at hL
  rw [hF] at hcard
  have hcard' : ((univ.image g).card : ℝ) ≤ (2 : ℝ) ^ a * S.card := by
    exact_mod_cast hcard
  have hcount : (h : ℝ) ≤ X.card := by exact_mod_cast hh
  have hmono : Real.exp (-(X.card : ℝ) / ((2 : ℝ) ^ a) ^ 2) ≤
      Real.exp (-(h : ℝ) / ((2 : ℝ) ^ a) ^ 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcount) (sq_nonneg _))
  have hq : 0 < (2 : ℝ) ^ a := by positivity
  refine ⟨S, hSB, hSid, (mul_le_mul_iff_right₀ hq).mp ?_⟩
  calc
    _ ≤ ((2 : ℝ) ^ a) ^ 2 * (1 - Real.exp (-(X.card : ℝ) / ((2 : ℝ) ^ a) ^ 2)) := by
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmono 1) (sq_nonneg _)
    _ ≤ ((univ.image g).card : ℝ) := by simpa only [sq] using hL
    _ ≤ _ := hcard'

private theorem exists_cubic_root :
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) (4 / 7), x + x ^ 2 + x ^ 3 = 1 := by
  let p (x : ℝ) := x + x ^ 2 + x ^ 3
  exact intermediate_value_Icc (f := p) (by norm_num) (by fun_prop)
    (by norm_num [p, Set.mem_Icc] : (1 : ℝ) ∈ Set.Icc (p (1 / 2)) (p (4 / 7)))

/-- The root of the dyadic endpoint equation in the unit interval. -/
noncomputable def cubicRoot : ℝ := Classical.choose exists_cubic_root

theorem cubicRoot_mem : cubicRoot ∈ Set.Icc (1 / 2 : ℝ) (4 / 7) :=
  (Classical.choose_spec exists_cubic_root).1

theorem cubicRoot_equation : cubicRoot + cubicRoot ^ 2 + cubicRoot ^ 3 = 1 :=
  (Classical.choose_spec exists_cubic_root).2

/-- The occupancy curve meets its dyadic rescaling at the defining root. -/
theorem cubicRoot_endpoint : 2 * (1 - cubicRoot) = 1 - cubicRoot ^ 4 := by
  linear_combination (cubicRoot - 1) * cubicRoot_equation

/-- The defining equation has only one root in the unit interval. -/
theorem eq_cubicRoot {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (he : x + x ^ 2 + x ^ 3 = 1) : x = cubicRoot := by
  have mono : StrictMonoOn (fun t : ℝ => t + t ^ 2 + t ^ 3) (Set.Ici 0) := by
    intro u hu v hv huv
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le huv
      (pow_le_pow_left₀ hu huv.le 2)) (pow_le_pow_left₀ hu huv.le 3)
  exact mono.injOn hx.1.le (by linarith [cubicRoot_mem.1] : 0 ≤ cubicRoot)
    (he.trans cubicRoot_equation.symm)

/-- The coefficient in the optimized binary restriction bound, about 0.5845445143. -/
noncomputable def coefficient : ℝ := (1 - cubicRoot) / Real.sqrt (-Real.log cubicRoot)

private theorem load_bounds : 1 / 2 ≤ -Real.log cubicRoot ∧ -Real.log cubicRoot ≤ 1 := by
  have hx : 0 < cubicRoot := by linarith [cubicRoot_mem.1]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hx)
  rw [Real.log_mul (by norm_num) hx.ne'] at hlog
  have hlow := (Real.lt_log_iff_exp_lt hx).mpr
    (Real.exp_neg_one_lt_half.trans_le cubicRoot_mem.1)
  constructor <;> linarith [cubicRoot_mem.2, Real.log_two_gt_d9]

/-- In the square-root load variable the occupancy curve is concave between the
two endpoint scales. Both endpoints lie on the line of slope `coefficient`. -/
private theorem coefficient_mul_le {y : ℝ}
    (hy : y ∈ Set.Icc (Real.sqrt (-Real.log cubicRoot)) (2 * Real.sqrt (-Real.log cubicRoot))) :
    coefficient * y ≤ 1 - Real.exp (-(y ^ 2)) := by
  let b := Real.sqrt (-Real.log cubicRoot)
  let g (t : ℝ) := 1 - Real.exp (-(t ^ 2)) - coefficient * t
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [load_bounds.1])
  have hbsq : b ^ 2 = -Real.log cubicRoot := Real.sq_sqrt (by linarith [load_bounds.1])
  have he (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)))
      (Real.exp (-(t ^ 2)) * (-(2 * t))) t := by
    convert (((hasDerivAt_id t).pow 2).neg.exp) using 1 <;> simp
  have hfirst (t : ℝ) : HasDerivAt g (2 * t * Real.exp (-(t ^ 2)) - coefficient) t := by
    apply (((he t).const_sub 1).sub ((hasDerivAt_id t).const_mul coefficient)).congr_deriv
    ring
  have hsecond (t : ℝ) : HasDerivAt
      (fun u : ℝ => 2 * u * Real.exp (-(u ^ 2)) - coefficient)
      ((2 - 4 * t ^ 2) * Real.exp (-(t ^ 2))) t := by
    apply ((((hasDerivAt_id t).const_mul 2).mul (he t)).sub_const coefficient).congr_deriv
    simp only [id_eq]
    ring
  have hc : ConcaveOn ℝ (Set.Icc b (2 * b)) g := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun t _ => (hfirst t).continuousAt.continuousWithinAt)
      (fun t _ => (hfirst t).hasDerivWithinAt) (fun t _ => (hsecond t).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc b (2 * b) := interior_subset ht
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    nlinarith only [hbsq, load_bounds.1, pow_le_pow_left₀ hb.le ht'.1 2]
  have hexp : Real.exp (-(b ^ 2)) = cubicRoot := by
    rw [hbsq, neg_neg, Real.exp_log (by linarith [cubicRoot_mem.1])]
  have hexp' : Real.exp (-((2 * b) ^ 2)) = cubicRoot ^ 4 := by
    rw [show -((2 * b) ^ 2) = (4 : ℕ) * (-(b ^ 2)) by push_cast; ring,
      Real.exp_nat_mul, hexp]
  have hline : coefficient * b = 1 - cubicRoot := div_mul_cancel₀ _ hb.ne'
  have left : g b = 0 := by simp only [g, hexp, hline, sub_self]
  have right : g (2 * b) = 0 := by
    dsimp only [g]
    rw [hexp', ← cubicRoot_endpoint]
    linarith only [hline]
  have hbb : b ≤ 2 * b := by linarith
  have hmin := hc.min_le_of_mem_Icc (Set.left_mem_Icc.mpr hbb) (Set.right_mem_Icc.mpr hbb) hy
  rw [left, right, min_self] at hmin
  exact sub_nonneg.mp hmin

/-- At any real effective load of at least one the coefficient is attained at
a dyadic scale whose target plane has at most twice that load in cells. -/
theorem exists_dyadic_scale_of_one_le {h : ℝ} (hpos : 1 ≤ h) :
    ∃ a : ℕ, ((2 : ℝ) ^ a) ^ 2 ≤ 2 * h ∧ coefficient * Real.sqrt h ≤
      (2 : ℝ) ^ a * (1 - Real.exp (-h / ((2 : ℝ) ^ a) ^ 2)) := by
  let b := Real.sqrt (-Real.log cubicRoot)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [load_bounds.1])
  have hnonneg : 0 ≤ h := by linarith only [hpos]
  have hr : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hpos
  have hb1 : b ≤ 1 := by simpa [b] using Real.sqrt_le_sqrt load_bounds.2
  obtain ⟨a, hlo, hhi⟩ := exists_nat_pow_near
    ((one_le_div hb).mpr (hb1.trans hr)) (by norm_num : (1 : ℝ) < 2)
  let q := (2 : ℝ) ^ a
  have hq : 0 < q := by dsimp [q]; positivity
  have hlo' : q * b ≤ Real.sqrt h := (le_div_iff₀ hb).mp hlo
  have hhi' := (div_lt_iff₀ hb).mp hhi
  rw [pow_succ] at hhi'
  have hy : Real.sqrt h / q ∈ Set.Icc b (2 * b) := by
    constructor
    · exact (le_div_iff₀ hq).mpr (by linarith only [hlo'])
    · apply (div_le_iff₀ hq).mpr
      change Real.sqrt h < q * 2 * b at hhi'
      linarith only [hhi']
  have hbound := mul_le_mul_of_nonneg_left (coefficient_mul_le hy) hq.le
  rw [div_pow, Real.sq_sqrt hnonneg, ← neg_div] at hbound
  have hsize := pow_le_pow_left₀ (mul_nonneg hq.le hb.le) hlo' 2
  rw [mul_pow, Real.sq_sqrt hnonneg] at hsize
  have hbsq : b ^ 2 = -Real.log cubicRoot := Real.sq_sqrt (by linarith only [load_bounds.1])
  rw [hbsq] at hsize
  refine ⟨a, ?_, ?_⟩
  · change q ^ 2 ≤ 2 * h
    linarith only [hsize, mul_le_mul_of_nonneg_left load_bounds.1 (sq_nonneg q)]
  calc
    coefficient * Real.sqrt h = q * (coefficient * (Real.sqrt h / q)) := by field_simp
    _ ≤ _ := hbound

/-- At some dyadic scale the finite extraction bound reaches the exact coefficient
times the square root of the number of symbols. -/
theorem exists_dyadic_scale (h : ℕ) :
    ∃ a : ℕ, coefficient * Real.sqrt h ≤
      (2 : ℝ) ^ a * (1 - Real.exp (-(h : ℝ) / ((2 : ℝ) ^ a) ^ 2)) := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact ⟨0, by simp⟩
  obtain ⟨a, _, ha⟩ := exists_dyadic_scale_of_one_le (show (1 : ℝ) ≤ h by exact_mod_cast hpos)
  exact ⟨a, ha⟩

/-- Every finite restriction in a source with injective doubling contains a strict Sidon
subset of size at least `coefficient * √(d₂(B))`. -/
theorem exists_sidon_subset_of_binary_classes {α : Type*} [AddCommMonoid α]
    (hdbl : Function.Injective fun x : α => x + x) (B : Finset α) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      coefficient * Real.sqrt (classCount (ZMod 2) B) ≤ S.card := by
  obtain ⟨a, hscale⟩ := exists_dyadic_scale (classCount (ZMod 2) B)
  obtain ⟨S, hSB, hSid, hcard⟩ := exists_sidon_subset_dyadic hdbl B _ le_rfl a
  exact ⟨S, hSB, hSid, hscale.trans hcard⟩

/-- Inequality (1) for a finite real set `A`, using the symbols computed on any
restriction `B ⊆ A`. -/
theorem exists_sidon_subset_real_of_binary_classes {A B : Finset ℝ} (hBA : B ⊆ A) :
    ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧
      coefficient * Real.sqrt (classCount (ZMod 2) B) ≤ S.card := by
  have hdbl : Function.Injective fun t : ℝ => t + t := fun _ _ he => by linarith
  obtain ⟨S, hSB, hSid, hcard⟩ := exists_sidon_subset_of_binary_classes hdbl B
  exact ⟨S, hSB.trans hBA, hSid, hcard⟩

end ErdosSwarm.Erdos530BinaryRestriction
