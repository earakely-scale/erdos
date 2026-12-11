import ErdosSwarm

/-!
# Fixture for Erdős #886 `variants.rosenfeld_infinite`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks the
construction at `m = 2`: `prod8 2 = 2 · 3 ⋯ 9 = 362880`, `s = 2 · 9 = 18`, and the four divisors
`(s+10)(s+12) = 840`, `(s+6)(s+12) = 720`, `(s+6)(s+10) = 672` and `3 · 4 · 6 · 9 = 648`, with
cofactors `432`, `504`, `540` and `560`, all lie in the window `(√362880, √362880 + 16 · 362880^(1/4))
≈ (602.4, 995.1)`. The divisor `576` (cofactor `630`) is below `√362880`, since `576² < 362880`,
so it is not in the window.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos886.erdos_886.variants.rosenfeld_infinite :=
  ErdosSwarm.Results.erdos_886_variants_rosenfeld_infinite

-- The literal FC statement (FC 886.lean:60-61, `open Nat Filter`, `namespace Erdos886`).

open Nat Filter

namespace Erdos886

example :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1/4) 16).card} :=
  ErdosSwarm.Erdos886.rosenfeld_infinite

example :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1/4) 16).card} :=
  ErdosSwarm.Results.erdos_886_variants_rosenfeld_infinite

end Erdos886

namespace ErdosSwarm.Erdos886

open _root_.Erdos886

-- The construction at `m = 2`.
example : prod8 2 = 362880 := by decide
example : prod8 2 = 2 * 3 * 4 * 5 * 6 * 7 * 8 * 9 := prod8_eq 2
example : 2 * (2 + 7) = 18 := rfl

example : 840 ∈ Erdos886Divisors 362880 (1/4) 16 :=
  mem_divisors_of (c := 432) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
example : 720 ∈ Erdos886Divisors 362880 (1/4) 16 :=
  mem_divisors_of (c := 504) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
example : 672 ∈ Erdos886Divisors 362880 (1/4) 16 :=
  mem_divisors_of (c := 540) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
example : 648 ∈ Erdos886Divisors 362880 (1/4) 16 :=
  mem_divisors_of (c := 560) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : 4 ≤ (Erdos886Divisors 362880 (1/4) 16).card := by
  have h := four_le_card 2 le_rfl
  rwa [show prod8 2 = 362880 by decide] at h

/-- `576 ∣ 362880` but `576 < √362880`, so `576` is not in the window. -/
example : 576 ∣ 362880 ∧ 576 ∉ Erdos886Divisors 362880 (1/4) 16 := by
  refine ⟨⟨630, by norm_num⟩, fun h => ?_⟩
  unfold Erdos886Divisors at h
  rw [Finset.mem_filter] at h
  have h1 := h.2.1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)] at h1
  norm_num at h1

end ErdosSwarm.Erdos886

/-- info: 'ErdosSwarm.Erdos886.mem_divisors_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.mem_divisors_of

/-- info: 'ErdosSwarm.Erdos886.four_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.four_le_card

/-- info: 'ErdosSwarm.Erdos886.rosenfeld_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.rosenfeld_infinite

/-- info: 'ErdosSwarm.Results.erdos_886_variants_rosenfeld_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_886_variants_rosenfeld_infinite
