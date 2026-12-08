import ErdosSwarm

/-!
# Check: Erdős #1119, `Erdos1119.erdos_1119.variants.easy_case`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1119/CheckEasyCase.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1119.erdos_1119.variants.easy_case :=
  ErdosSwarm.Results.erdos_1119_variants_easy_case

example : type_of% @_root_.Erdos1119.erdos_1119.variants.easy_case :=
  ErdosSwarm.Erdos1119.easy_case

open Cardinal Order
open scoped Cardinal

namespace Erdos1119

-- The same statement, written out token for token as in FC.
example (m : Cardinal.{0}) (hm : ℵ₀ < m)
    (hsucc : succ m < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) :
    #F ≤ m :=
  ErdosSwarm.Erdos1119.easy_case m hm hsucc F hF hval

end Erdos1119

-- Under `ℵ₂ < 𝔠`, a family of entire functions taking at most `ℵ₁` values at every point has
-- at most `ℵ₁` members (`succ ℵ₁ = ℵ₂`).
example (h : ℵ_ 2 < (𝔠 : Cardinal.{0})) (F : Set (ℂ → ℂ)) (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ ℵ_ 1) : #F ≤ ℵ_ 1 :=
  ErdosSwarm.Erdos1119.easy_case _ aleph0_lt_aleph_one
    (by rwa [Cardinal.succ_aleph, one_add_one_eq_two]) F hF hval

#print axioms ErdosSwarm.Results.erdos_1119_variants_easy_case
#print axioms ErdosSwarm.Erdos1119.easy_case
