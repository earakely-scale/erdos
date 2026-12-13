import ErdosSwarm.Erdos792AlonKleitman

/-!
# Erdős #792: Alon–Kleitman for nonzero integers, and `n ≤ 3 f(n)` for FC's `f`

FC's `Erdos792.f n` ranges over all `n`-element sets of integers, including `0` and negative
numbers, so `alon_kleitman_of_pos` gives no bound on it directly.

* `alon_kleitman_of_ne_zero`: the counting step `exists_sumFree_of_isUnit` only needs every
  `a ∈ A` to be a unit modulo `3k + 2`. With `P = ∏_{a ∈ A} |a|` and `k = P - 1` we get
  `3k + 2 = 3P - 1`, and `|a| · 3(P / |a|) = 3P ≡ 1`, so every nonzero `a` (of either sign) is a
  unit. Hence every nonempty `A ⊆ ℤ ∖ {0}` has a sum-free `B ⊆ A` with `|A| + 1 ≤ 3 |B|`.
* `le_three_mul_f`: for `n ≥ 2`, apply this to `A ∖ {0}`, which has at least `n - 1 ≥ 1`
  elements, so `n ≤ 3 |B|` and `⌈n / 3⌉ ≤ f n`. (Zero may cost one point.)
* `f_three`: `{0, 1, 2}` has no sum-free subset with two elements (`0 + 0 = 0`, `1 + 1 = 2`),
  so `f 3 = 1` and the bound `n ≤ 3 f n` is tight at `n = 3`.
-/

namespace ErdosSwarm.Erdos792

open Finset

/-- Alon–Kleitman for nonzero integers: every nonempty set `A` of nonzero integers has a
sum-free subset `B` with `|A| + 1 ≤ 3 |B|`. -/
theorem alon_kleitman_of_ne_zero (A : Finset ℤ) (h_ne_zero : ∀ a ∈ A, a ≠ 0)
    (h_ne : A.Nonempty) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  set P : ℕ := ∏ a ∈ A, a.natAbs
  have hP : 0 < P := prod_pos fun a ha => Int.natAbs_pos.2 (h_ne_zero a ha)
  set k := P - 1
  have hunit : ∀ a ∈ A, IsUnit (a : ZMod (3 * k + 2)) := by
    intro a ha
    have hdvd : a.natAbs ∣ P := dvd_prod_of_mem _ ha
    have habs : IsUnit ((a.natAbs : ℕ) : ZMod (3 * k + 2)) := by
      refine isUnit_iff_exists_inv.2 ⟨((3 * (P / a.natAbs) : ℕ) : ZMod (3 * k + 2)), ?_⟩
      rw [← Nat.cast_mul]
      have h3 : a.natAbs * (3 * (P / a.natAbs)) = (3 * k + 2) + 1 := by
        rw [Nat.mul_left_comm, Nat.mul_div_cancel' hdvd]
        omega
      rw [h3, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rcases Int.natAbs_eq a with h | h
    · rw [h, Int.cast_natCast]
      exact habs
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact habs.neg
  obtain ⟨B, hB, hfree, hle⟩ := exists_sumFree_of_isUnit A k hunit
  refine ⟨B, hB, hfree, ?_⟩
  have hN : 0 < A.card := card_pos.2 h_ne
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

/-- No guarantee in FC's `f n` exceeds `n`: test it on the `n`-set `{0, …, n - 1}`. -/
theorem bddAbove_f_set (n : ℕ) :
    BddAbove {m : ℕ | ∀ A : Finset ℤ, A.card = n →
      ∃ B : Finset ℤ, B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card} := by
  refine ⟨n, fun m hm => ?_⟩
  have hcard : ((range n).map Nat.castEmbedding : Finset ℤ).card = n := by
    rw [card_map, card_range]
  obtain ⟨B, hB, -, hm⟩ := hm _ hcard
  exact hm.trans ((card_le_card hB).trans hcard.le)

/-- `n ≤ 3 f(n)` for FC's `f` and every `n ≥ 2`: drop `0` and apply
`alon_kleitman_of_ne_zero` to the rest. -/
theorem le_three_mul_f {n : ℕ} (hn : 2 ≤ n) : n ≤ 3 * _root_.Erdos792.f n := by
  have hmem : (n + 2) / 3 ∈ {m : ℕ | ∀ A : Finset ℤ, A.card = n →
      ∃ B : Finset ℤ, B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card} := by
    intro A hA
    have herase : n - 1 ≤ (A.erase 0).card := by
      have := pred_card_le_card_erase (s := A) (a := 0)
      omega
    have hne : (A.erase 0).Nonempty := card_pos.1 (by omega)
    obtain ⟨B, hB, hfree, hle⟩ :=
      alon_kleitman_of_ne_zero (A.erase 0) (fun a ha => ne_of_mem_erase ha) hne
    exact ⟨B, hB.trans (erase_subset _ _), hfree, by omega⟩
  have hle : (n + 2) / 3 ≤ _root_.Erdos792.f n := le_csSup (bddAbove_f_set n) hmem
  omega

/-- A sum-free subset of `{0, 1, 2}` has at most one element. -/
theorem card_le_one_of_subset_zero_one_two {B : Finset ℤ} (hB : B ⊆ {0, 1, 2})
    (hfree : IsSumFree (B : Set ℤ)) : B.card ≤ 1 := by
  rw [isSumFree_iff] at hfree
  have h0 : (0 : ℤ) ∉ B := fun h => hfree 0 (mem_coe.2 h) 0 (mem_coe.2 h) (by simpa using h)
  by_cases h1 : (1 : ℤ) ∈ B
  · have h2 : (2 : ℤ) ∉ B := fun h => hfree 1 (mem_coe.2 h1) 1 (mem_coe.2 h1) (by simpa using h)
    have hsub : B ⊆ {1} := by
      intro x hx
      have := hB hx
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact absurd hx h0
      · rfl
      · exact absurd hx h2
    simpa using card_le_card hsub
  · have hsub : B ⊆ {2} := by
      intro x hx
      have := hB hx
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
      · rfl
    simpa using card_le_card hsub

/-- `f 3 = 1`: the bound `n ≤ 3 f n` is attained at `n = 3`, by `{0, 1, 2}`. -/
theorem f_three : _root_.Erdos792.f 3 = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, fun A _ => ⟨∅, empty_subset A, by simp [IsSumFree], by simp⟩⟩
    · intro m hm
      obtain ⟨B, hB, hfree, hle⟩ := hm {0, 1, 2} (by decide)
      exact hle.trans (card_le_one_of_subset_zero_one_two hB hfree)
  · have := le_three_mul_f (n := 3) (by norm_num)
    omega

end ErdosSwarm.Erdos792
