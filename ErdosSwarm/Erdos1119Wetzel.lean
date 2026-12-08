import Mathlib
import ErdosSwarm.Erdos1119Agree
import ErdosSwarm.Erdos1119Cover
import FormalConjectures.ErdosProblems.«1119»

/-!
# Erdős Problem 1119: the Erdős–Wetzel theorem under `ℵ₁ < 𝔠`

`card_le_of_succ_lt`: if `succ m < 𝔠`, a family `F` of entire functions taking at most `m`
values at each point has `#F ≤ m`. Unlike `easy_case`, there is no hypothesis `ℵ₀ < m`.
Otherwise pick `G ⊆ F` with `#G = succ m`. Two distinct entire functions agree only on a
countable set (`countable_setOf_eq_of_ne`). There are at most `#G · #G < 𝔠` pairs of distinct
members of `G` (`mul_lt_of_lt`, which needs no infinite cardinal), so some `z` lies outside every
agreement set (`exists_forall_notMem_of_countable`). Then `g ↦ g z` is injective on `G`, so the
values at `z` number at least `succ m > m`, a contradiction.

`erdos_wetzel` (FC `erdos_1119.variants.erdos_wetzel`) is the case `m = ℵ₀`, since
`succ ℵ₀ = ℵ₁`. The FC hypothesis `ℵ_ 1 < 𝔠` lives in an arbitrary universe, and is moved to
`Cardinal.{0}` by `lift_lt`.
-/

open Cardinal Order
open scoped Cardinal

namespace ErdosSwarm.Erdos1119

/-- If `succ m < 𝔠`, a family of entire functions taking at most `m` values at every point has
at most `m` members. Finite and countable `m` are allowed. -/
theorem card_le_of_succ_lt (m : Cardinal.{0}) (hsucc : succ m < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) :
    #F ≤ m := by
  by_contra! hlt
  obtain ⟨G, hGF, hG⟩ := Cardinal.le_mk_iff_exists_subset.1 (Order.succ_le_of_lt hlt)
  -- the agreement sets of pairs of distinct members of `G`
  let ι := {p : G × G // p.1 ≠ p.2}
  let s : ι → Set ℂ := fun p => {z | (p.1.1 : ℂ → ℂ) z = (p.1.2 : ℂ → ℂ) z}
  have hs : ∀ p, (s p).Countable := fun p =>
    countable_setOf_eq_of_ne (hF _ (hGF p.1.1.2)) (hF _ (hGF p.1.2.2))
      (fun h => p.2 (Subtype.ext h))
  have hι : #ι < 𝔠 := by
    calc #ι ≤ #(G × G) := Cardinal.mk_subtype_le _
      _ = #G * #G := (Cardinal.mul_def _ _).symm
      _ < 𝔠 := by
        rw [hG]
        exact Cardinal.mul_lt_of_lt aleph0_le_continuum hsucc hsucc
  obtain ⟨z, hz⟩ := exists_forall_notMem_of_countable s hs hι
  -- `g ↦ g z` is injective on `G`
  let φ : G → {y : ℂ | ∃ f ∈ F, f z = y} := fun g => ⟨(g : ℂ → ℂ) z, g, hGF g.2, rfl⟩
  have hφ : Function.Injective φ := by
    intro g g' h
    by_contra hne
    exact hz ⟨(g, g'), hne⟩ (congrArg Subtype.val h)
  have h1 : succ m ≤ m := by
    rw [← hG]
    exact (Cardinal.mk_le_of_injective hφ).trans (hval z)
  exact (Order.lt_succ m).not_ge h1

/-- FC `erdos_1119.variants.erdos_wetzel` (Erdős–Wetzel): if `ℵ₁ < 𝔠`, a family of entire
functions taking countably many values at each point is countable. -/
theorem erdos_wetzel : type_of% @_root_.Erdos1119.erdos_1119.variants.erdos_wetzel := by
  intro h F hF hval
  -- `h` lives in an arbitrary universe; transfer it to `Cardinal.{0}`
  have h0 : (ℵ_ 1 : Cardinal.{0}) < 𝔠 := by
    rw [← Cardinal.lift_lt, lift_aleph, Ordinal.lift_one, lift_continuum]
    exact h
  rw [← Cardinal.le_aleph0_iff_set_countable]
  refine card_le_of_succ_lt ℵ₀ (by rwa [succ_aleph0]) F hF fun z₀ => ?_
  exact Cardinal.le_aleph0_iff_set_countable.2 (hval z₀)

end ErdosSwarm.Erdos1119
