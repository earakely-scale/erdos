import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Graphs of strictly convex functions are Sidon (Erdős Problem 530)

If `f` is strictly convex on `s ⊆ ℝ`, the graph `{(x, f x) | x ∈ s}` is a Sidon set in `ℝ × ℝ`:
when `x < u, v` and `x + y = u + v`, both `u` and `v` lie strictly between `x` and `y` with
swapped weights, so `f u + f v < f x + f y`.
-/

namespace ErdosSwarm

/-- Two points strictly inside `(x, y)` with the same sum have a strictly smaller sum of values. -/
private lemma strictConvexOn_add_lt {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {x y u v : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hsum : x + y = u + v) (hu : x < u) (hv : x < v) :
    f u + f v < f x + f y := by
  have hxy : x < y := by linarith
  have hyx : 0 < y - x := by linarith
  have hne : y - x ≠ 0 := hyx.ne'
  have ht : (y - x)⁻¹ * (y - x) = 1 := inv_mul_cancel₀ hne
  have ha : 0 < (y - u) / (y - x) := div_pos (by linarith) hyx
  have hb : 0 < (u - x) / (y - x) := div_pos (by linarith) hyx
  have hab : (y - u) / (y - x) + (u - x) / (y - x) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination ht
  have hba : (u - x) / (y - x) + (y - u) / (y - x) = 1 := by linarith
  have h1 := hf.2 hx hy hxy.ne ha hb hab
  have h2 := hf.2 hx hy hxy.ne hb ha hba
  have e1 : ((y - u) / (y - x)) • x + ((u - x) / (y - x)) • y = u := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hne]
    ring
  have e2 : ((u - x) / (y - x)) • x + ((y - u) / (y - x)) • y = v := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hne]
    linear_combination (y - x) * hsum
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  have : (y - u) / (y - x) * f x + (u - x) / (y - x) * f y +
      ((u - x) / (y - x) * f x + (y - u) / (y - x) * f y) = f x + f y := by
    linear_combination (f x + f y) * hab
  linarith

/-- The graph of a strictly convex function is a Sidon set in `ℝ × ℝ`. -/
theorem isSidon_graphOn_of_strictConvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) : IsSidon (s.graphOn f) := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨j₁, hj₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ h
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases eq_or_ne i₁ j₁ with e | e
  · subst e
    have : i₂ = j₂ := by linarith
    subst this
    exact Or.inl ⟨rfl, rfl⟩
  rcases eq_or_ne i₁ j₂ with e' | e'
  · subst e'
    have : i₂ = j₁ := by linarith
    subst this
    exact Or.inr ⟨rfl, rfl⟩
  exfalso
  rcases e.lt_or_gt with a | a <;> rcases e'.lt_or_gt with b | b
  · have := strictConvexOn_add_lt hf hi₁ hi₂ h1 a b
    linarith
  · have := strictConvexOn_add_lt hf hj₂ hj₁ (u := i₁) (v := i₂) (by linarith) b (by linarith)
    linarith
  · have := strictConvexOn_add_lt hf hj₁ hj₂ (u := i₁) (v := i₂) (by linarith) a (by linarith)
    linarith
  · have := strictConvexOn_add_lt hf hi₂ hi₁ (u := j₁) (v := j₂) (by linarith) (by linarith)
      (by linarith)
    linarith

end ErdosSwarm
