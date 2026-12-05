import ErdosSwarm.Erdos530PrimeField
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# The size of a random parabola slice for Erdős problem 530

For a plane set and any profile `f`, add a uniformly random affine function
to `f` and count how many points lie on the resulting graph. Its mean and
variance depend only on the column sizes. At two distinct abscissas, the
heights are independent and uniform. For the quadratic profile in odd
characteristic, every slice provides Sidon representatives in the source.
-/

namespace ErdosSwarm.Erdos530ParabolaSlice

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [DecidableEq F]

/-- Points of `I` on the graph of `f` plus the affine function with
slope `s.1` and intercept `s.2`. -/
def graphSlice (I : Finset (F × F)) (f : F → F) (s : F × F) : Finset (F × F) :=
  I.filter fun z => z.2 = f z.1 + s.1 * z.1 + s.2

section Moments

variable [Fintype F]

/-- The number of points of the plane set above `x`. -/
def columnSize (I : Finset (F × F)) (x : F) : ℕ :=
  (univ.filter fun y => (x, y) ∈ I).card

private def hit (I : Finset (F × F)) (x y : F) : ℝ :=
  if (x, y) ∈ I then 1 else 0

omit [Field F] in
private theorem sum_columnSize (I : Finset (F × F)) :
    (∑ x, (columnSize I x : ℝ)) = I.card := by
  calc
    _ = ∑ z : F × F, hit I z.1 z.2 := by
      rw [Fintype.sum_prod_type]
      simp [hit, columnSize]
    _ = _ := by simp [hit]

private theorem card_graphSlice_eq_sum (I : Finset (F × F)) (f : F → F) (s : F × F) :
    ((graphSlice I f s).card : ℝ) = ∑ x, hit I x (f x + s.1 * x + s.2) := by
  let h (x : F) := f x + s.1 * x + s.2
  have heq : graphSlice I f s =
      (univ.filter fun x => (x, h x) ∈ I).image fun x => (x, h x) := by
    ext ⟨x, y⟩
    simp only [graphSlice, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨x, hi, rfl, rfl⟩
    · rintro ⟨_, hi, rfl, rfl⟩
      exact ⟨hi, rfl⟩
  rw [heq, card_image_of_injective _ (fun a b e => congrArg Prod.fst e)]
  simp [hit, h]

omit [DecidableEq F] in
private theorem expect_one_height (f : F → F) (x : F) (g : F → ℝ) :
    (𝔼 s : F × F, g (f x + s.1 * x + s.2)) = 𝔼 y, g y := by
  have shift (m : F) : (𝔼 b : F, g (f x + m * x + b)) = 𝔼 y, g y :=
    Fintype.expect_equiv (Equiv.addLeft (f x + m * x)) _ _ (fun _ => rfl)
  rw [← univ_product_univ, expect_product]
  simp only [shift, Fintype.expect_const]

/-- Two heights determine the unique slope and intercept through them. -/
private def heightEquiv (f : F → F) (x y : F) (hxy : x ≠ y) : (F × F) ≃ F × F where
  toFun s := (f x + s.1 * x + s.2, f y + s.1 * y + s.2)
  invFun z :=
    let m := ((z.1 - f x) - (z.2 - f y)) / (x - y)
    (m, z.1 - f x - m * x)
  left_inv := by
    intro s
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hxy] <;> ring
  right_inv := by
    intro z
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hxy] <;> ring

omit [DecidableEq F] in
private theorem expect_two_heights (f : F → F) {x y : F} (hxy : x ≠ y) (g h : F → ℝ) :
    (𝔼 s : F × F, g (f x + s.1 * x + s.2) * h (f y + s.1 * y + s.2)) =
      (𝔼 u, g u) * 𝔼 v, h v := by
  calc
    _ = 𝔼 z : F × F, g z.1 * h z.2 :=
      Fintype.expect_equiv (heightEquiv f x y hxy) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, expect_product, expect_mul_expect]

omit [Field F] in
private theorem expect_hit (I : Finset (F × F)) (x : F) :
    (𝔼 y, hit I x y) = (columnSize I x : ℝ) / Fintype.card F := by
  simp [hit, columnSize, Fintype.expect_eq_sum_div_card]

/-- Mean slice size over all slopes and intercepts, including slope zero. -/
theorem expect_card_graphSlice (I : Finset (F × F)) (f : F → F) :
    (𝔼 s, ((graphSlice I f s).card : ℝ)) = (I.card : ℝ) / Fintype.card F := by
  simp_rw [card_graphSlice_eq_sum, expect_sum_comm, expect_one_height, expect_hit]
  rw [← sum_div, sum_columnSize]

/-- The exact variance is the sum of the Bernoulli variances of the columns. -/
theorem variance_card_graphSlice (I : Finset (F × F)) (f : F → F) :
    (𝔼 s, (((graphSlice I f s).card : ℝ) - (I.card : ℝ) / Fintype.card F) ^ 2) =
      (∑ x, (columnSize I x : ℝ) * (Fintype.card F - (columnSize I x : ℝ))) /
        (Fintype.card F : ℝ) ^ 2 := by
  let q : ℝ := Fintype.card F
  let μ (x : F) := (columnSize I x : ℝ) / q
  let centered (x y : F) := hit I x y - μ x
  let height (s : F × F) (x : F) := f x + s.1 * x + s.2
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero
  have hzero (x : F) : (𝔼 y, centered x y) = 0 := by
    simp [centered, expect_sub_distrib, expect_hit, μ, q]
  have hdiag (x : F) :
      (𝔼 s : F × F, centered x (height s x) * centered x (height s x)) = μ x * (1 - μ x) := by
    rw [expect_one_height f x (fun y => centered x y * centered x y)]
    have hbernoulli (y : F) : centered x y * centered x y =
        (1 - 2 * μ x) * hit I x y + (μ x) ^ 2 := by
      dsimp only [centered, hit]
      split <;> ring
    simp_rw [hbernoulli]
    rw [expect_add_distrib, ← mul_expect, expect_hit, Fintype.expect_const]
    change (1 - 2 * μ x) * μ x + (μ x) ^ 2 = _
    ring
  have hoff (x y : F) (hxy : x ≠ y) :
      (𝔼 s : F × F, centered x (height s x) * centered y (height s y)) = 0 :=
    (expect_two_heights f hxy (centered x) (centered y)).trans (by rw [hzero, zero_mul])
  have hsum (s : F × F) :
      ((graphSlice I f s).card : ℝ) - (I.card : ℝ) / q = ∑ x, centered x (height s x) := by
    simp only [centered, μ, height, sum_sub_distrib, ← sum_div, sum_columnSize,
      card_graphSlice_eq_sum]
  change (𝔼 s, (((graphSlice I f s).card : ℝ) - (I.card : ℝ) / q) ^ 2) = _
  calc
    _ = ∑ x, ∑ y, 𝔼 s : F × F, centered x (height s x) * centered y (height s y) := by
      simp_rw [hsum, sq, sum_mul_sum, expect_sum_comm]
    _ = ∑ x, μ x * (1 - μ x) := by
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ hy => hoff x y hy.symm), hdiag]
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      change (columnSize I x : ℝ) / q * (1 - (columnSize I x : ℝ) / q) =
        (columnSize I x : ℝ) * (q - (columnSize I x : ℝ)) / q ^ 2
      field_simp

/-- Each of the `q` columns contributes at most `1/4` to the variance. -/
theorem variance_card_graphSlice_le (I : Finset (F × F)) (f : F → F) :
    (𝔼 s, (((graphSlice I f s).card : ℝ) - (I.card : ℝ) / Fintype.card F) ^ 2) ≤
      (Fintype.card F : ℝ) / 4 := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [variance_card_graphSlice, sum_div]
  calc
    _ ≤ ∑ _x : F, (1 / 4 : ℝ) := by
      apply sum_le_sum
      intro x _
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg ((Fintype.card F : ℝ) - 2 * columnSize I x)]
    _ = _ := by simp [div_eq_mul_inv]

end Moments

/-- Adding an affine function to the quadratic profile preserves its Sidon property. -/
theorem isSidon_parabolaSlice (h2 : (2 : F) ≠ 0) (I : Finset (F × F)) (s : F × F) :
    IsSidon (graphSlice I (fun x => x ^ 2) s : Set (F × F)) := by
  let T := graphSlice I (fun x => x ^ 2) s
  have hon {z : F × F} (hz : z ∈ T) : z.2 = z.1 ^ 2 + s.1 * z.1 + s.2 :=
    (mem_filter.mp hz).2
  have hext {z w : F × F} (hz : z ∈ T) (hw : w ∈ T) (h : z.1 = w.1) : z = w :=
    Prod.ext h (by rw [hon hz, hon hw, h])
  intro a ha c hc b hb d hd habcd
  have hs : a.1 + b.1 = c.1 + d.1 := congrArg Prod.fst habcd
  have hv : a.2 + b.2 = c.2 + d.2 := congrArg Prod.snd habcd
  rw [hon ha, hon hb, hon hc, hon hd] at hv
  have hsq : a.1 ^ 2 + b.1 ^ 2 = c.1 ^ 2 + d.1 ^ 2 := by linear_combination hv - s.1 * hs
  rcases Erdos530Parabola.parabola_pair h2 hs hsq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hext ha hc h₁, hext hb hd h₂⟩
  · exact Or.inr ⟨hext ha hd h₁, hext hb hc h₂⟩

/-- Choose one source representative for each point of this particular slice. -/
theorem exists_sidon_representatives_parabolaSlice (h2 : (2 : F) ≠ 0)
    {α : Type*} [AddCommMonoid α] (B : Finset α) (g : α → F × F)
    (hg : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → g a + g b = g c + g d)
    (s : F × F) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      S.image g = graphSlice (B.image g) (fun x => x ^ 2) s ∧
      Set.InjOn g (S : Set α) ∧
      S.card = (graphSlice (B.image g) (fun x => x ^ 2) s).card := by
  let T := graphSlice (B.image g) (fun x => x ^ 2) s
  have hT : T ⊆ B.image g := filter_subset _ _
  obtain ⟨R, hRB, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := g) (B : Set α) T
    (fun y hy => by simpa using hT hy)
  have hc : R.card = T.card := (card_image_of_injOn hinj).symm.trans (congrArg card himg)
  obtain ⟨S, hSR, hsid, hcard⟩ := Erdos530PrimeField.exists_sidon_of_image_sidon R g
    (fun a ha b hb c hc d hd => hg a (hRB ha) b (hRB hb) c (hRB hc) d (hRB hd))
    T (by rw [himg]) (isSidon_parabolaSlice h2 _ s)
  obtain rfl := eq_of_subset_of_card_le hSR (hc.trans hcard.symm).le
  exact ⟨S, hRB, hsid, himg, hinj, hcard⟩

end ErdosSwarm.Erdos530ParabolaSlice
