import ErdosSwarm.Erdos530Gap75.Alloc32
import ErdosSwarm.Erdos530Gap75.GridWitness

/-!
# The bridge for the 74/75 grid certificate (brief A3b-3)

`PlacementCert l i` is the specification of the checker for one overlap `l` and one outsider
node `i` in the overlap numbering: it is the list of comparisons that `verify.py` of
`experiments/erdos530/grid-certificate-75/` makes for a block containing `(i, l)`, all of
them between natural numbers (the kernel `gridK`, the broad potential `conv`, and the
numerators `alloc32Num` of the published table).

`gridLower_alloc32_of_cert` proves `GridLower alloc32` from a certificate for every
`0 ≤ i ≤ l ≤ 512`. No real number occurs in the hypotheses; the real side is
`GridWitness.lean`.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset

/-- `2H` times the share in the overlap numbering (`share_num` of `verify.py`), `H = 16384`:
`2H` outside the overlap, and `H + p_l(i, j − i) − p_l(l − j, j − i)` inside. -/
def alloc32ShareNum (l : ℕ) (i j : ℤ) : ℕ :=
  if (l : ℤ) < j then 32768
  else 16384 + alloc32Num l i (j - i) - alloc32Num l ((l : ℤ) - j) (j - i)

theorem cast_alloc32ShareNum (l : ℕ) (i j : ℤ) :
    (alloc32ShareNum l i j : ℝ) = 32768 * shareNum alloc32 l i j := by
  unfold alloc32ShareNum shareNum
  split_ifs
  · norm_num
  · have hle : alloc32Num l ((l : ℤ) - j) (j - i) ≤ 16384 + alloc32Num l i (j - i) :=
      (alloc32Num_le _ _ _).trans (Nat.le_add_right _ _)
    rw [Nat.cast_sub hle, Int.toNat_natCast, alloc32_height, alloc32_height]
    push_cast
    ring

/-- **The specification of the checker for one placement.** `offsets` are the offsets
`t` kept by the block (with `i + t` in the host), `b` the masses of the witness in units of
`1/4096`, `L` its level in units of `1/65536`, `Q` and `X` its rounded cost and positive
parts, `Y ≤ X` at the offsets, `m` lower bounds for the numerators of the shares, `z` the
rounded linear terms, and the last comparison is the final test of `verify.py`
(`32002/1000` against the certified numerator). -/
def PlacementCert (l : ℕ) (i : ℤ) : Prop :=
  ∃ (offsets : Finset ℤ) (b : ℤ → ℕ) (L Q : ℕ) (X Y z m : ℤ → ℕ),
    (∀ t ∈ offsets, i + t ∈ Icc (0 : ℤ) 512) ∧
    1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j ≤ Q * 282240000 ∧
    (∀ j ∈ Icc (0 : ℤ) 512, L * 282240000 ≤ 16 * conv b j + X j * 282240000) ∧
    (∀ t ∈ offsets, Y t ≤ X (i + t)) ∧
    (∀ t ∈ offsets, m t ≤ alloc32ShareNum l i (i + t)) ∧
    (∀ t ∈ offsets, z t * (1000 * 282240000) ≤ 2 * 6997 * gridK t * m t) ∧
    32002 * (400 * 65536 ^ 2) +
        100000 * (Q + (∑ j ∈ Icc (0 : ℤ) 512, X j ^ 2) + ∑ t ∈ offsets, (Y t - z t) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2

/-- A certified placement satisfies the grid inequality in the overlap numbering. -/
theorem numberedLower_of_placementCert {l : ℕ} {i : ℤ} (h : PlacementCert l i) :
    NumberedLower alloc32 l i := by
  obtain ⟨offsets, b, L, Q, X, Y, z, m, hmem, hQ, hX, hY, hm, hz, htest⟩ := h
  refine numberedLower_of_int_test offsets hmem b L Q X Y z m hQ hX hY (fun t ht => ?_) hz htest
  rw [← cast_alloc32ShareNum]
  exact_mod_cast hm t ht

/-- **Brief A3b-3.** The grid inequality (6) for the published table, from a certificate for
every overlap `l ≤ 512` and every node `0 ≤ i ≤ l` of the overlap. At `l = 512` the same
family serves both numberings (the reflected placement of `i` is the placement of
`512 − i`). -/
theorem gridLower_alloc32_of_cert
    (h : ∀ l : ℕ, l ≤ 512 → ∀ i : ℤ, 0 ≤ i → i ≤ l → PlacementCert l i) :
    GridLower alloc32 := by
  refine gridLower_of_numbered fun l hl i hi => ?_
  rw [mem_Icc] at hl hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
  exact numberedLower_of_placementCert (h n (by exact_mod_cast hl.2) i hi.1 hi.2)

end ErdosSwarm.Erdos530Gap75
