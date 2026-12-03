import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact integration of products of piecewise quadratics

The five-window certificate only needs products of two functions of degree at most two
on each piece. The evaluator splits at rational cut points and integrates each monomial.
-/

namespace ErdosSwarm.Erdos530Gap.WindowQuadrature

open MeasureTheory Set intervalIntegral

structure Quad where
  c : ℚ
  m : ℚ
  q : ℚ

def Quad.val (p : Quad) (x : ℝ) : ℝ := p.c + p.m * x + p.q * x ^ 2

def Quad.area (p r : Quad) (a b : ℚ) : ℚ :=
  let moment (k : ℕ) := (b ^ k - a ^ k) / k
  p.c * r.c * moment 1 + (p.c * r.m + p.m * r.c) * moment 2 +
    (p.c * r.q + p.m * r.m + p.q * r.c) * moment 3 +
    (p.m * r.q + p.q * r.m) * moment 4 + p.q * r.q * moment 5

theorem Quad.continuous (p : Quad) : Continuous p.val := by unfold val; fun_prop

private lemma integral_monomial (a b d : ℝ) (k : ℕ) :
    (∫ x in a..b, d * x ^ k) = d * ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]

theorem Quad.integral_val (p r : Quad) (a b : ℚ) :
    (∫ x in (a : ℝ)..b, p.val x * r.val x) = (p.area r a b : ℝ) := by
  let c (s : ℚ) : ℝ := s
  have h (x : ℝ) : p.val x * r.val x =
      c (p.c * r.c) * x ^ 0 + c (p.c * r.m + p.m * r.c) * x ^ 1 +
      c (p.c * r.q + p.m * r.m + p.q * r.c) * x ^ 2 +
      c (p.m * r.q + p.q * r.m) * x ^ 3 + c (p.q * r.q) * x ^ 4 := by
    dsimp [val, c]; push_cast; ring
  simp_rw [h]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [integral_monomial]
  norm_num [area, c]

/-- At a cut the left branch can include or exclude the cut point. This convention
lets reflection exchange the branches exactly, even at a cut. -/
inductive Pieces (α : Type) where
  | leaf (v : α)
  | cut (c : ℚ) (strict : Bool) (left right : Pieces α)

namespace Pieces

noncomputable def pick {α} (p : Pieces α) (x : ℝ) : α := match p with
  | .leaf v => v
  | .cut c strict l r => if (if strict then x < c else x ≤ c) then l.pick x else r.pick x

def bind {α β} (f : α → Pieces β) : Pieces α → Pieces β
  | .leaf v => f v
  | .cut c s l r => .cut c s (l.bind f) (r.bind f)

@[simp] theorem pick_bind {α β} (p : Pieces α) (f : α → Pieces β) (x : ℝ) :
    (p.bind f).pick x = (f (p.pick x)).pick x := by
  induction p with
  | leaf => rfl
  | cut c s l r hl hr => simp only [bind, pick]; split_ifs <;> assumption

/-- Discard cuts outside the integration interval before descending the tree. -/
def integrate {α} (value : α → ℚ → ℚ → ℚ) : Pieces α → ℚ → ℚ → ℚ
  | .leaf v, a, b => value v a b
  | .cut c _ l r, a, b =>
      if b ≤ c then l.integrate value a b
      else if c ≤ a then r.integrate value a b
      else l.integrate value a c + r.integrate value c b

theorem intervalIntegrable_ite {f g : ℝ → ℝ} {s : Set ℝ} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (s.piecewise f g) volume a b :=
  intervalIntegrable_iff.mpr (Integrable.piecewise hs hf.def'.integrable.integrableOn
    hg.def'.integrable.integrableOn)

theorem intervalIntegrable_pick {α} (p : Pieces α) (f : α → ℝ → ℝ)
    (hf : ∀ v a b, IntervalIntegrable (f v) volume a b) (a b : ℝ) :
    IntervalIntegrable (fun x => f (p.pick x) x) volume a b := by
  induction p with
  | leaf v => exact hf v a b
  | cut c s l r hl hr =>
    cases s
    · convert intervalIntegrable_ite (s := Iic (c : ℝ)) measurableSet_Iic hl hr using 1
      ext x
      by_cases h : x ≤ c <;> simp [pick, Set.piecewise, h]
    · convert intervalIntegrable_ite (s := Iio (c : ℝ)) measurableSet_Iio hl hr using 1
      ext x
      by_cases h : x < c <;> simp [pick, Set.piecewise, h]

theorem integral_pick {α} (p : Pieces α) (f : α → ℝ → ℝ) (value : α → ℚ → ℚ → ℚ)
    (hf : ∀ v a b, IntervalIntegrable (f v) volume a b)
    (hv : ∀ v (a b : ℚ), a ≤ b → (∫ x in (a : ℝ)..b, f v x) = (value v a b : ℝ))
    (a b : ℚ) (hab : a ≤ b) :
    (∫ x in (a : ℝ)..b, f (p.pick x) x) = (p.integrate value a b : ℝ) := by
  induction p generalizing a b with
  | leaf v => exact hv v a b hab
  | cut c s l r hl hr =>
    let p := cut c s l r
    change (∫ x in (a : ℝ)..b, f (p.pick x) x) = _
    have left (i j : ℚ) (hij : i ≤ j) (hj : j ≤ c) :
        (∫ x in (i : ℝ)..j, f (p.pick x) x) = (l.integrate value i j : ℝ) := by
      rw [← hl _ _ hij]
      apply integral_congr_Ioo_of_le (by exact_mod_cast hij)
      intro x hx
      have hxc : x < c := hx.2.trans_le (by exact_mod_cast hj)
      cases s <;> simp [p, pick, hxc, hxc.le]
    have right (i j : ℚ) (hij : i ≤ j) (hi : c ≤ i) :
        (∫ x in (i : ℝ)..j, f (p.pick x) x) = (r.integrate value i j : ℝ) := by
      rw [← hr _ _ hij]
      apply integral_congr_Ioo_of_le (by exact_mod_cast hij)
      intro x hx
      have hcx : (c : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hi) hx.1
      cases s <;> simp [p, pick, not_lt.mpr hcx.le, not_le.mpr hcx]
    simp only [integrate]
    split_ifs with h₁ h₂
    · exact left _ _ hab h₁
    · exact right _ _ hab h₂
    · push_cast
      rw [← integral_add_adjacent_intervals (p.intervalIntegrable_pick f hf _ _)
        (p.intervalIntegrable_pick f hf _ _), left _ _ (le_of_not_ge h₂) le_rfl,
        right _ _ (le_of_not_ge h₁) le_rfl]

noncomputable def val (p : Pieces Quad) (x : ℝ) : ℝ := (p.pick x).val x

def productArea (p r : Pieces Quad) (a b : ℚ) : ℚ :=
  p.integrate (fun u => r.integrate (fun v => u.area v)) a b

theorem integral_product (p r : Pieces Quad) (a b : ℚ) (hab : a ≤ b) :
    (∫ x in (a : ℝ)..b, p.val x * r.val x) = (productArea p r a b : ℝ) := by
  apply p.integral_pick (fun u x => u.val x * r.val x)
  · intro u i j
    exact r.intervalIntegrable_pick (fun v x => u.val x * v.val x)
      (fun v => (u.continuous.mul v.continuous).intervalIntegrable) i j
  · intro u i j hij
    exact r.integral_pick (fun v x => u.val x * v.val x) _
      (fun v => (u.continuous.mul v.continuous).intervalIntegrable)
      (fun v a b _ => u.integral_val v a b) i j hij
  · exact hab

end Pieces

end ErdosSwarm.Erdos530Gap.WindowQuadrature
