import FormalConjectures.ErdosProblems.«11»

/-!
# A finite range for Erdős Problem 11

For each odd `1 < n < 4096`, one of the exponents from 0 through 5 leaves a
squarefree remainder. The kernel checks the candidates in 64 blocks of 64.
-/

namespace ErdosSwarm.Erdos11.SmallRange

/-- Mathlib decides squarefreeness by searching for a prime square divisor. -/
def sqfreeB (k : ℕ) : Bool := decide (Squarefree k)

theorem squarefree_of_sqfreeB {k : ℕ} (h : sqfreeB k = true) : Squarefree k :=
  of_decide_eq_true h

private theorem checked_blocks : ∀ i j : Fin 64,
    let n := 64 * (i : ℕ) + (j : ℕ)
    1 < n → n % 2 = 1 →
      ∃ l : Fin 6, 2 ^ (l : ℕ) ≤ n ∧ sqfreeB (n - 2 ^ (l : ℕ)) = true := by
  decide +kernel

/-- Every odd integer strictly between 1 and 4096 is squarefree plus a power of two. -/
theorem finite_bound_4096 (n : ℕ) (hn : Odd n) (h : n < 4096) (hn' : 1 < n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have block := checked_blocks ⟨n / 64, by omega⟩ ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  dsimp only at block
  rw [Nat.div_add_mod] at block
  obtain ⟨l, hpow, hk⟩ := block hn' (Nat.odd_iff.mp hn)
  exact ⟨n - 2 ^ (l : ℕ), l, squarefree_of_sqfreeB hk, (Nat.sub_add_cancel hpow).symm⟩

end ErdosSwarm.Erdos11.SmallRange
