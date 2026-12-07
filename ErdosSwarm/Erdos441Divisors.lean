import FormalConjectures.ErdosProblems.«441»

/-!
# Erdős #441: Erdős' construction is not optimal (the divisors of `N` beat it at `N = 12`)

`g N` is the largest size of an `A ⊆ {1, …, N}` with `lcm(a, b) ≤ N` for all `a, b ∈ A`. FC
`erdos_441` asks whether `g N` always equals the size of Erdős' construction (all `a` with
`2a² ≤ N`, together with the even `a` with `a² ≤ 2N`). It does not.

The divisors of `N` always qualify, since the lcm of two divisors of `N` divides `N`. So
`d(N) ≤ g N` (`card_divisors_le_g`). At `N = 12` the six divisors `1, 2, 3, 4, 6, 12` beat the
construction `{1, 2, 4}` (`erdos_441`). A search (`experiments/erdos441/divisors/g441.py`) shows the
construction is strictly smaller than `g N` at every `N` from `4` to `60` and at `N = 1`.
-/

namespace ErdosSwarm.Erdos441

open _root_.Erdos441

/-- Every admissible size is at most `N`: an admissible `A` lies in `{1, …, N}`. -/
theorem le_of_mem {N k : ℕ} (hk : k ∈ {k | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}) : k ≤ N := by
  obtain ⟨A, hA, -, rfl⟩ := hk
  simpa using Finset.card_le_card hA

/-- An admissible `A` has at most `g N` elements. -/
theorem card_le_g {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hl : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) : A.card ≤ g N :=
  le_csSup ⟨N, fun _ hk => le_of_mem hk⟩ ⟨A, hA, hl, rfl⟩

/-- `g N ≤ N`. -/
theorem g_le (N : ℕ) : g N ≤ N :=
  csSup_le ⟨0, ∅, by simp⟩ fun _ hk => le_of_mem hk

/-- The divisors of `N` are admissible: the lcm of two divisors of `N` divides `N`. -/
theorem card_divisors_le_g (N : ℕ) : N.divisors.card ≤ g N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  refine card_le_g (fun d hd => ?_) fun a ha b hb => ?_
  · rw [Nat.mem_divisors] at hd
    exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hd.1 hN, Nat.le_of_dvd hN hd.1⟩
  · exact Nat.le_of_dvd hN (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))

/-- Erdős' construction at `N = 12` is `{1, 2, 4}`. -/
theorem erdosConstruction_twelve : erdosConstruction 12 = {1, 2, 4} := by decide

/-- `6 ≤ g 12`, from the six divisors of `12`. -/
theorem six_le_g_twelve : 6 ≤ g 12 :=
  (show (12 : ℕ).divisors.card = 6 by decide) ▸ card_divisors_le_g 12

/-- FC `erdos_441`: `g N` is not always the size of Erdős' construction (`N = 12`). -/
theorem erdos_441 : ¬ ∀ N : ℕ, 1 ≤ N → g N = (erdosConstruction N).card := by
  intro h
  have h12 := h 12 (by norm_num)
  rw [erdosConstruction_twelve] at h12
  have := six_le_g_twelve
  simp at h12
  omega

end ErdosSwarm.Erdos441
