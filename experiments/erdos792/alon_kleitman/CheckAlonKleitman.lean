import ErdosSwarm

/-!
Root-only fixture for Erdős #792 `variants.alon_kleitman` (`ErdosSwarm/Erdos792AlonKleitman.lean`).

* The FC statement (FC 792.lean:123-125), restated token for token and proved from the
  `Results` export; both `type_of%` forms.
* The hypothesis `3 ≤ A.card` is only needed upstream to match Bourgain: the module proves the
  bound for every nonempty set (`alon_kleitman_of_pos`), e.g. for `{1, 2}`.
* At `{1, 2}` the bound is tight: no sum-free `B ⊆ {1, 2}` has `2 + 2 ≤ 3 |B|`.
* The middle third of `ZMod 5` (`k = 1`) is `{2, 3}`, and its sumset `{4, 0, 1}` misses it.
-/

open Finset

namespace Erdos792

/-- FC 792.lean:123-125, token for token, from the `Results` export. -/
theorem check_alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card :=
  ErdosSwarm.Results.erdos_792_variants_alon_kleitman A h_positive h_card

end Erdos792

example : type_of% @_root_.Erdos792.erdos_792.variants.alon_kleitman :=
  ErdosSwarm.Results.erdos_792_variants_alon_kleitman

example : type_of% @_root_.Erdos792.erdos_792.variants.alon_kleitman :=
  ErdosSwarm.Erdos792.alon_kleitman

/-- At `A = {1, 2, 3}` the bound asks for a sum-free pair, e.g. `{1, 3}`. -/
example : ∃ B ⊆ ({1, 2, 3} : Finset ℤ), IsSumFree (B : Set ℤ) ∧ 3 + 1 ≤ 3 * B.card := by
  have := Erdos792.check_alon_kleitman {1, 2, 3} (by decide) (by decide)
  rwa [show ({1, 2, 3} : Finset ℤ).card = 3 by decide] at this

/-- Below the upstream size bound: the two-element set `{1, 2}`. -/
example : ∃ B ⊆ ({1, 2} : Finset ℤ), IsSumFree (B : Set ℤ) ∧ 2 + 1 ≤ 3 * B.card := by
  have := ErdosSwarm.Erdos792.alon_kleitman_of_pos {1, 2} (by decide) (by decide)
  rwa [show ({1, 2} : Finset ℤ).card = 2 by decide] at this

/-- `(N + 1)/3` cannot be raised to `(N + 2)/3` at `N = 2`. -/
example : ¬ ∃ B ⊆ ({1, 2} : Finset ℤ), IsSumFree (B : Set ℤ) ∧ 2 + 2 ≤ 3 * B.card := by
  rintro ⟨B, hB, hfree, hcard⟩
  have hB2 : B = {1, 2} :=
    eq_of_subset_of_card_le hB (by rw [show ({1, 2} : Finset ℤ).card = 2 by decide]; omega)
  subst hB2
  exact Erdos792.not_isSumFree_one_two (by simpa using hfree)

/-- The middle third of `ZMod 5`. -/
example : ErdosSwarm.Erdos792.middleThird 1 = {2, 3} := by decide

example : (ErdosSwarm.Erdos792.middleThird 1).card = 2 :=
  ErdosSwarm.Erdos792.card_middleThird 1

example : ∀ r ∈ ErdosSwarm.Erdos792.middleThird 1, ∀ s ∈ ErdosSwarm.Erdos792.middleThird 1,
    r + s ∉ ErdosSwarm.Erdos792.middleThird 1 := by decide

/--
info: 'ErdosSwarm.Erdos792.alon_kleitman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos792.alon_kleitman

/--
info: 'ErdosSwarm.Results.erdos_792_variants_alon_kleitman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_792_variants_alon_kleitman

/--
info: 'ErdosSwarm.Erdos792.exists_sumFree_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos792.exists_sumFree_of_isUnit

/--
info: 'ErdosSwarm.Erdos792.alon_kleitman_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos792.alon_kleitman_of_pos
