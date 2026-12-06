import ErdosSwarm

/-! Root-import checks for periodic aliquot inputs of arbitrary period. -/

namespace CheckPeriodicOddAbundant

open ErdosSwarm.Erdos955
open Erdos955 (s)

-- A positive return time may depend on the input.
private abbrev P : Set ℕ := {n | ∃ k > 0, s^[k] n = n}
private abbrev O : Set ℕ := {n | Odd n ∧ n < s n}

example : P ⊆ ⋂ k : ℕ, Set.range (s^[k]) := periodicPts_subset_persistentAliquotRange
example : (P \ O).HasDensity 0 := hasDensity_zero_periodicPts_sdiff_oddAbundant
example : P.upperDensity = (P ∩ O).upperDensity := upperDensity_periodicPts_eq_inter_oddAbundant
example : P.lowerDensity = (P ∩ O).lowerDensity := lowerDensity_periodicPts_eq_inter_oddAbundant

-- Equality alone excludes every fixed point from strict abundance, irrespective of parity.
private theorem fixed_exception {n : ℕ} (h : s n = n) : n ∈ P \ O ∧ ¬ n < s n :=
  ⟨⟨⟨1, Nat.one_pos, h⟩, fun hn => h.le.not_gt hn.2⟩, h.le.not_gt⟩

example : 0 ∈ P \ O ∧ ¬ 0 < s 0 := fixed_exception (by decide)
example : 6 ∈ P \ O ∧ ¬ 6 < s 6 := fixed_exception Erdos955.s_six

private theorem amicable : s 220 = 284 ∧ s 284 = 220 := by decide +kernel

private theorem two_cycle_mem {m n : ℕ} (hm : s m = n) (hn : s n = m) : m ∈ P := by
  refine ⟨2, by decide, ?_⟩
  change s (s m) = m
  rw [hm, hn]

-- The increasing step from 220 is excluded by parity. The step from 284 is decreasing.
example : 220 ∈ P \ O ∧ 220 < s 220 := by
  refine ⟨⟨two_cycle_mem amicable.1 amicable.2, fun hn => (by decide : ¬ Odd 220) hn.1⟩, ?_⟩
  rw [amicable.1]
  decide

example : 284 ∈ P \ O ∧ s 284 < 284 := by
  have hlt : s 284 < 284 := by rw [amicable.2]; decide
  exact ⟨⟨two_cycle_mem amicable.2 amicable.1, fun hn => hlt.le.not_gt hn.2⟩, hlt⟩

-- On an odd two-cycle, strict abundance distinguishes the two members.
example : 12285 ∈ P ∩ O ∧ 14595 ∈ P \ O := by
  obtain ⟨hm, hn⟩ : s 12285 = 14595 ∧ s 14595 = 12285 := by decide +kernel
  refine ⟨⟨two_cycle_mem hm hn, by decide, ?_⟩, two_cycle_mem hn hm, ?_⟩
  · rw [hm]
    decide
  · rintro ⟨_, hlt⟩
    exact (by decide : ¬ 14595 < 12285) (hn ▸ hlt)

#print axioms periodicPts_subset_persistentAliquotRange
#print axioms hasDensity_zero_periodicPts_sdiff_oddAbundant
#print axioms upperDensity_periodicPts_eq_inter_oddAbundant
#print axioms lowerDensity_periodicPts_eq_inter_oddAbundant

end CheckPeriodicOddAbundant
