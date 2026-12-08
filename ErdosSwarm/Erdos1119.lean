import Mathlib
import ErdosSwarm.Erdos1119Agree
import ErdosSwarm.Erdos1119Cover
import FormalConjectures.ErdosProblems.«1119»

/-!
# Erdős Problem 1119, the easy case `m⁺ < 𝔠`

If `ℵ₀ < m` and `succ m < 𝔠`, a family `F` of entire functions taking at most `m` values at
each point has at most `m` members. Otherwise pick `G ⊆ F` with `#G = succ m`. The ordered
pairs of distinct members of `G` number `#G < 𝔠`, and each pair agrees only on a countable set
(`countable_setOf_eq_of_ne`). These sets cannot cover `ℂ` (`exists_forall_notMem_of_countable`),
so at some `z` the members of `G` take pairwise distinct values. That gives `succ m ≤ m`.
-/

open Cardinal Order
open scoped Cardinal

namespace ErdosSwarm.Erdos1119

/-- Erdős #1119, `variants.easy_case`: if `ℵ₀ < m` and `m⁺ < 𝔠`, then a family of entire
functions taking at most `m` distinct values at each point has cardinality at most `m`. -/
theorem easy_case (m : Cardinal.{0}) (hm : ℵ₀ < m) (hsucc : succ m < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) :
    #F ≤ m := by
  by_contra hFm
  obtain ⟨G, hGF, hG⟩ := Cardinal.le_mk_iff_exists_subset.mp (Order.succ_le_of_lt (not_le.mp hFm))
  have hGinf : ℵ₀ ≤ #G := hG ▸ hm.le.trans (Order.le_succ m)
  have hpairs : #{p : G × G // p.1 ≠ p.2} < 𝔠 :=
    calc #{p : G × G // p.1 ≠ p.2} ≤ #(G × G) := mk_subtype_le _
      _ = #G * #G := by rw [mk_prod, lift_id]
      _ = #G := mul_eq_self hGinf
      _ < 𝔠 := hG ▸ hsucc
  obtain ⟨z, hz⟩ := exists_forall_notMem_of_countable
    (fun p : {p : G × G // p.1 ≠ p.2} => {z : ℂ | (p.1.1 : ℂ → ℂ) z = (p.1.2 : ℂ → ℂ) z})
    (fun p => countable_setOf_eq_of_ne (hF _ (hGF p.1.1.2)) (hF _ (hGF p.1.2.2))
      fun h => p.2 (Subtype.ext h))
    hpairs
  have hinj : #G ≤ #{y : ℂ | ∃ f ∈ F, f z = y} := by
    refine Cardinal.mk_le_of_injective
      (f := fun g : G => (⟨g.1 z, g.1, hGF g.2, rfl⟩ : {y : ℂ | ∃ f ∈ F, f z = y})) ?_
    intro a b hab
    by_contra hne
    exact hz ⟨(a, b), hne⟩ (congrArg Subtype.val hab)
  have hle : succ m ≤ m := hG ▸ hinj.trans (hval z)
  exact (Order.lt_succ m).not_ge hle

end ErdosSwarm.Erdos1119
