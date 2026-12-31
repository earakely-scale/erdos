import ErdosSwarm.Erdos28

/-!
# Erdős Problem 28: eventually constant representation counts

`sumRep A n` is odd exactly when `n = 2 * a` with `a ∈ A` (`sumRep_odd_iff`). So for each `a ∈ A`
the counts at `2 * a` and `2 * a + 1` differ, and `sumRep A` is eventually constant only when `A`
is finite.

This is a direct consequence of `sumRep_odd_iff`. It does not decide Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter

/-- If `A` is infinite, then `sumRep A` takes different values at `2 * a` and `2 * a + 1` for
arbitrarily large `a`. -/
theorem frequently_sumRep_two_mul_ne (A : Set ℕ) (hA : A.Infinite) :
    ∃ᶠ a in atTop, sumRep A (2 * a) ≠ sumRep A (2 * a + 1) := by
  refine (Nat.frequently_atTop_iff_infinite.2 hA).mono fun a ha h => ?_
  have h1 : Odd (sumRep A (2 * a)) :=
    (sumRep_odd_iff A _).2 ⟨even_two_mul a, by rwa [Nat.mul_div_cancel_left a two_pos]⟩
  rw [h] at h1
  exact Nat.not_even_two_mul_add_one a ((sumRep_odd_iff A _).1 h1).1

/-- `sumRep A` is eventually constant if and only if `A` is finite. -/
theorem exists_eventually_sumRep_eq_iff (A : Set ℕ) :
    (∃ c, ∀ᶠ n in atTop, sumRep A n = c) ↔ A.Finite := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    by_contra hA
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    obtain ⟨a, ha, hne⟩ := frequently_atTop.1 (frequently_sumRep_two_mul_ne A hA) N
    exact hne ((hN _ (by omega)).trans (hN _ (by omega)).symm)
  · intro hA
    obtain ⟨B, hB⟩ := hA.bddAbove
    refine ⟨0, eventually_atTop.2 ⟨2 * B + 1, fun n hn => ?_⟩⟩
    rw [sumRep_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp ⟨hx, hy⟩
    have h1 := hB hx
    have h2 := hB hy
    have h3 := Finset.mem_antidiagonal.1 hp
    simp only at h1 h2 h3
    omega

end ErdosSwarm.Erdos28
