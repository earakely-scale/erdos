import ErdosSwarm

/-!
# Dependent subsets from the root import

The digits 0, 1, 2 and 3 in one coordinate give four distinct collinear
triples over the field of order 53. This checks that the rank count includes
all four triples, and exercises the finite bound and the uniform threshold.
-/

namespace CheckDigitRank

open Finset Filter ErdosSwarm.Erdos530DigitTuple ErdosSwarm.Erdos530DigitRank
  ErdosSwarm.Erdos530RankMoments

example {j d : ℕ} (hd : d + 1 < j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime], max 49 j < p →
      ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ (49 * r + 1) * X.card →
        (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) < ε * (X.card : ℝ) ^ (d + 1) :=
  eventually_atTop.mp (eventually_rankCount_lt j d hd hε)

private abbrev K := ZMod 53
private instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private def digits : Finset (Fin 1 → Fin 8) := {fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3}
private def sample := digits.image (modRow 53)

private theorem sample_card : sample.card = 4 := by decide

example : rankCount K sample 3 1 ≤ (exceptionalTuples 2 digits).card * 8 := by
  simpa [sample] using rankCount_le_exceptionalTuples (p := 53) digits
    (by decide : max 49 3 < 53) (by decide : 1 + 1 < 3)

private theorem rank_one_of_triple {T : Finset (Fin 1 → K)} (hT : T.card = 3) :
    affineRank K T = 1 := by
  have hle : affineRank K T ≤ 1 := calc
    affineRank K T ≤ Module.finrank K (Fin 1 → K) :=
      Submodule.finrank_le (vectorSpan K (T : Set (Fin 1 → K)))
    _ = 1 := Module.finrank_fin_fun K
  have hne : affineRank K T ≠ 0 := by simp [affineRank_eq_zero_iff, hT]
  omega

example : rankCount K sample 3 1 = 4 ∧ rankCount K sample 3 0 = 0 := by
  classical
  refine ⟨?_, rankCount_zero_of_one_lt K sample (by decide)⟩
  unfold rankCount
  rw [filter_eq_self.mpr (fun T hT => rank_one_of_triple (mem_powersetCard.mp hT).2),
    card_powersetCard, sample_card]
  decide

example (d : ℕ) : rankCount K sample 5 d = 0 := by
  have hsmall : sample.card < 5 := by rw [sample_card]; decide
  simp [rankCount, powersetCard_eq_empty.mpr hsmall]

end CheckDigitRank
