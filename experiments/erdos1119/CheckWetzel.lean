import ErdosSwarm

/-! # Checking the Erdős–Wetzel export of Erdős Problem 1119 -/

open Cardinal Order
open scoped Cardinal

/-- The exported theorem, by `type_of%`. -/
example : type_of% @_root_.Erdos1119.erdos_1119.variants.erdos_wetzel :=
  ErdosSwarm.Results.erdos_1119_variants_erdos_wetzel

/-- The same statement written out, at a universe other than `0` for the hypothesis. -/
example (h : (ℵ_ 1 : Cardinal.{1}) < 𝔠) (F : Set (ℂ → ℂ)) (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) : F.Countable :=
  ErdosSwarm.Results.erdos_1119_variants_erdos_wetzel h F hF hval

/-- `card_le_of_succ_lt` with a finite `m`: `succ 1 = 2 < 𝔠`, so a family of entire functions
taking at most one value at each point has at most one member. -/
example (F : Set (ℂ → ℂ)) (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ 1) : #F ≤ 1 := by
  have h2 : succ (1 : Cardinal.{0}) < 𝔠 := by
    rw [← Nat.cast_one, Cardinal.succ_natCast]
    exact_mod_cast Cardinal.nat_lt_continuum 2
  exact ErdosSwarm.Erdos1119.card_le_of_succ_lt 1 h2 F hF hval

/-- `card_le_of_succ_lt` with `m = 3`: at most three values at each point gives at most three
members. -/
example (F : Set (ℂ → ℂ)) (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ 3) : #F ≤ 3 :=
  ErdosSwarm.Erdos1119.card_le_of_succ_lt 3
    (by rw [← Nat.cast_ofNat, Cardinal.succ_natCast]; exact_mod_cast Cardinal.nat_lt_continuum 4)
    F hF hval

/-- `easy_case` is still available beside it. -/
example : type_of% @_root_.Erdos1119.erdos_1119.variants.easy_case :=
  ErdosSwarm.Results.erdos_1119_variants_easy_case

#print axioms ErdosSwarm.Results.erdos_1119_variants_erdos_wetzel
#print axioms ErdosSwarm.Erdos1119.card_le_of_succ_lt
#print axioms ErdosSwarm.Erdos1119.erdos_wetzel
