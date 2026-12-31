import ErdosSwarm.Erdos30CyclicGap

/-!
# Cyclic gap bounds from a potential under doubling

For Erdős #30, compare the gaps of a cyclic Sidon set with those of its double. Every even
gap in the latter charges a distinct gap of half the size in the former. To account for
successive halvings, assign each gap a debt, iterating the rule below four times.

Minimizing the sum of the debts lets us bound the modulus using only the residual costs of
the possible gap lengths. This is the finite transfer step of the argument in entry 99252.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- At depth one this is the summand in `gapLoss (26 * r)`. At larger depths an even
gap also inherits debt from its half. All subtractions are truncated in ℕ. -/
def gapDebt (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, b => 26 * r + (if 2 ∣ b then gapDebt r n (b / 2) else 0) - b

/-- The cost left after allowing `26 * r` and the full inherited debt for a gap. -/
def gapResidual (r b : ℕ) : ℕ :=
  b + gapDebt r 4 b - (26 * r + if 2 ∣ b then gapDebt r 4 (b / 2) else 0)

/-- Each even gap of a double charges a different gap of the original set. -/
theorem sum_even_gap_halves_le {m : ℕ} [NeZero m] (hm : Odd m) (S : Finset (ZMod m))
    (f : ℕ → ℕ) :
    (∑ b ∈ cyclicGaps (doubleSet S), if 2 ∣ b then f (b / 2) else 0) ≤
      ∑ a ∈ cyclicGaps S, f a := by
  rw [← sum_filter, ← sum_image (g := (· / 2)) (f := f)]
  · refine sum_le_sum_of_subset fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    apply mem_cyclicGaps_of_double hm
    rwa [Nat.mul_div_cancel' he]
  · intro a ha b hb hab
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (2 * ·) hab).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))

/-- Either some cyclic Sidon set of the same size has a gap exceeding `64 * r`, or the
modulus is bounded by the baseline plus the sum of the residual costs. -/
theorem exists_large_gap_or_le_sum_gapResidual {m k : ℕ} (hm : Odd m) (hk : 2 ≤ k)
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) (hcard : S.card = k) (r : ℕ) :
    (∃ T : Finset (ZMod m), IsSidon (T : Set (ZMod m)) ∧ T.card = k ∧
      ∃ b ∈ cyclicGaps T, 64 * r < b) ∨
    m ≤ 26 * r * k + ∑ b ∈ range (64 * r + 1), gapResidual r b := by
  classical
  have : NeZero m := ⟨by obtain ⟨i, hi⟩ := hm; omega⟩
  let C := univ.filter fun A : Finset (ZMod m) => IsSidon (A : Set (ZMod m)) ∧ A.card = k
  have hmem (A : Finset (ZMod m)) : A ∈ C ↔ IsSidon (A : Set (ZMod m)) ∧ A.card = k := by
    simp only [C, mem_filter, mem_univ, true_and]
  obtain ⟨A, hA, hmin⟩ := C.exists_min_image (fun A => ∑ a ∈ cyclicGaps A, gapDebt r 4 a)
    ⟨S, (hmem S).mpr ⟨hS, hcard⟩⟩
  obtain ⟨hAs, hAk⟩ := (hmem A).mp hA
  have hBs := isSidon_doubleSet hm hAs
  have hBk := (card_doubleSet hm A).trans hAk
  let B := cyclicGaps (doubleSet A)
  by_cases hlarge : ∃ b ∈ B, 64 * r < b
  · exact Or.inl ⟨_, hBs, hBk, hlarge⟩
  right
  have hsub : B ⊆ range (64 * r + 1) := fun b hb =>
    mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h => hlarge ⟨b, hb, h⟩))
  have hcharge := (sum_even_gap_halves_le hm A (gapDebt r 4)).trans
    (hmin _ ((hmem _).mpr ⟨hBs, hBk⟩))
  obtain ⟨hc, hs⟩ := card_sum_cyclicGaps _ hBs (hBk.symm ▸ hk : 2 ≤ (doubleSet A).card)
  have hcost : ∑ b ∈ B, (b + gapDebt r 4 b) ≤
      ∑ b ∈ B, (26 * r + (if 2 ∣ b then gapDebt r 4 (b / 2) else 0) + gapResidual r b) := by
    apply sum_le_sum
    intro b _
    unfold gapResidual
    omega
  have hbase : ∑ _b ∈ B, 26 * r = 26 * r * k := by
    rw [sum_const_nat (fun _ _ => rfl), hc, hBk, Nat.mul_comm]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hbase, hs] at hcost
  have hres := sum_le_sum_of_subset (f := gapResidual r) hsub
  dsimp only [B] at hcost hres
  omega

end ErdosSwarm.Erdos30
