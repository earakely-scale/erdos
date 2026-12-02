import ErdosSwarm.Erdos30Lower
import ErdosSwarm.Singer

/-!
# Interval lower bounds from Singer's cyclic Sidon sets

Singer's construction gives `q + 1` points modulo `q² + q + 1` for every prime power `q`.
Bailleul and Riblet use these sets in their Singer covering lemma (arXiv:2605.03181).
Here we average over translates of an interval and round its intersection size.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- For a prime power `q`, either `[1, N]` contains `q + 1` Sidon points or its length is
at most `q * h N`. -/
theorem succ_le_h_or_le_mul_h_of_isPrimePow (q N : ℕ) (hq : IsPrimePow q) :
    q + 1 ≤ h N ∨ N ≤ q * h N := by
  by_cases hlarge : q + 1 ≤ h N
  · exact Or.inl hlarge
  right
  have hsmall : h N ≤ q := by omega
  obtain ⟨S, hcard, hSidon⟩ := exists_singer_sidon q hq
  have havg := min_mul_card_le_mul_h_of_isSidon N S hSidon
  rw [hcard] at havg
  by_contra! hN
  -- Both the interval and the modulus would contain at least `q * h N + 1` residues.
  have hcut : q * h N + 1 ≤ min N (q ^ 2 + q + 1) := by
    apply le_min (Nat.succ_le_of_lt hN)
    nlinarith only [Nat.mul_le_mul_left q hsmall, Nat.zero_le q]
  have hround := (Nat.mul_le_mul_right (q + 1) hcut).trans havg
  nlinarith only [hround, hsmall]

end ErdosSwarm.Erdos30
