import ErdosSwarm.Erdos28BaseFiveIntervalCounts

/-!
# Factorization at a base-five reset digit for Erdős #28

Let `R(n)` count ordered representations by two numbers with base-five digits in
`{0, 1, 3}`. When a target digit is `3` or `4`, the carry pair for the low
block becomes `(R(low), 0)`. Reading the high digits then multiplies their
ordinary representation count by `R(low)`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

private theorem foldl_from_reset (w : List ℕ) (c : ℕ) :
    (w.foldl (fun p r => baseFiveStep r p) (c, 0)).1 =
      c * (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1 := by
  let scale (p : ℕ × ℕ) := (c * p.1, c * p.2)
  have step (p : ℕ × ℕ) (r : ℕ) : baseFiveStep r (scale p) = scale (baseFiveStep r p) := by
    unfold baseFiveStep
    split <;> simp [scale, Nat.mul_add, Nat.mul_left_comm]
  have h := List.foldl_hom scale (g₁ := fun p r => baseFiveStep r p)
    (g₂ := fun p r => baseFiveStep r p) (l := w) (init := (1, 0)) step
  simpa [scale] using congrArg Prod.fst h

/-- A digit of three or four separates the ordered representation counts of the
low block (including that digit) and the arbitrary high part `m`. -/
theorem sumRep_baseFive_mul_of_reset {k n r : ℕ} (hn : n < 5 ^ k)
    (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (n + 5 ^ k * r + 5 ^ (k + 1) * m) =
      sumRep (digitFamily 5 {0, 1, 3}) (n + 5 ^ k * r) *
        sumRep (digitFamily 5 {0, 1, 3}) m := by
  let low := n + 5 ^ k * r
  have hr' : r = 3 ∨ r = 4 := by simpa using hr
  have hlow : low < 5 ^ (k + 1) := by
    dsimp only [low]
    rw [pow_succ]
    rcases hr' with rfl | rfl <;> omega
  have hreset : baseFivePair (k + 1) low = (sumRep (digitFamily 5 {0, 1, 3}) low, 0) :=
    Prod.ext (sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hlow).symm
      (baseFivePair_succ_snd_eq_zero hn hr')
  have htarget : low + 5 ^ (k + 1) * m < 5 ^ (k + 1 + (Nat.digits 5 m).length) := by
    calc
      low + 5 ^ (k + 1) * m < 5 ^ (k + 1) * (m + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 5 ^ (k + 1) * 5 ^ (Nat.digits 5 m).length :=
        Nat.mul_le_mul_left _ (Nat.lt_base_pow_length_digits (by decide : 1 < 5))
      _ = _ := (pow_add _ _ _).symm
  have hword := baseFivePair_append_word (Nat.digits 5 m)
    (fun _ hd => Nat.digits_lt_base (by decide) hd) hlow
  rw [Nat.ofDigits_digits, hreset] at hword
  calc
    _ = (baseFivePair (k + 1 + (Nat.digits 5 m).length) (low + 5 ^ (k + 1) * m)).1 :=
      sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) htarget
    _ = _ := by rw [hword, foldl_from_reset, Erdos28BaseFiveIntervals.sumRep_baseFive_eq_foldl m]

end ErdosSwarm.Erdos28Windows
