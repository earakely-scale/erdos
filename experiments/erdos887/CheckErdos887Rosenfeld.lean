import ErdosSwarm

/-!
# Fixture for Erdős #887 `variants.rosenfeld_infinite`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks the
`C = 16` witness at `n = 362880 = 2 · 3 ⋯ 9` (the #886 construction at `m = 2`):
`⌊√362880⌋₊ = 602` (`602² = 362404 ≤ 362880 < 363609 = 603²`), the divisor `840` lies in
`Ioo ⌊√n⌋₊ ⌈√n + 16 n^(1/4)⌉₊`, and the window holds at least four divisors of `362880`.
The left end `602 = ⌊√n⌋₊` itself is excluded, and it does not divide `362880` anyway.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos887.erdos_887.variants.rosenfeld_infinite :=
  ErdosSwarm.Results.erdos_887_variants_rosenfeld_infinite

-- The literal FC statement (FC 887.lean:58-59, `open Filter Finset Real`, `namespace Erdos887`).

open Filter Finset Real

namespace Erdos887

example : ∃ C > (0 : ℝ),
    Infinite {n : ℕ | 4 ≤ #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n }} :=
  ErdosSwarm.Erdos887.rosenfeld_infinite

example : ∃ C > (0 : ℝ),
    Infinite {n : ℕ | 4 ≤ #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n }} :=
  ErdosSwarm.Results.erdos_887_variants_rosenfeld_infinite

end Erdos887

namespace ErdosSwarm.Erdos887

-- The witness `C = 16` at `n = 362880`.

/-- `⌊√362880⌋₊ = 602`. -/
example : ⌊√((362880 : ℕ) : ℝ)⌋₊ = 602 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- `840 = (18+10)(18+12)` lies in the `C = 16` window for `n = 362880`. -/
example : 840 ∈ {d ∈ Ioo ⌊√((362880 : ℕ) : ℝ)⌋₊
    ⌈√((362880 : ℕ) : ℝ) + 16 * ((362880 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌉₊ | d ∣ 362880} :=
  subset_divisorsIoo 362880
    (ErdosSwarm.Erdos886.mem_divisors_of (c := 432) (s := 18) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- At `n = 362880` the `C = 16` window holds at least four divisors. -/
example : 4 ≤ #{d ∈ Ioo ⌊√((362880 : ℕ) : ℝ)⌋₊
    ⌈√((362880 : ℕ) : ℝ) + 16 * ((362880 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌉₊ | d ∣ 362880} := by
  have h := ErdosSwarm.Erdos886.four_le_card 2 le_rfl
  rw [show ErdosSwarm.Erdos886.prod8 2 = 362880 by decide] at h
  exact le_trans h (Finset.card_le_card (subset_divisorsIoo 362880))

end ErdosSwarm.Erdos887

/-- info: 'ErdosSwarm.Erdos887.subset_divisorsIoo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos887.subset_divisorsIoo

/-- info: 'ErdosSwarm.Erdos887.rosenfeld_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos887.rosenfeld_infinite

/-- info: 'ErdosSwarm.Results.erdos_887_variants_rosenfeld_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_887_variants_rosenfeld_infinite
