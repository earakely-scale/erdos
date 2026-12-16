import ErdosSwarm

/-!
# Check: Erdős #775, `erdos_775.variants.moon_moser`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos775/CheckMoonMoser.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos775.erdos_775.variants.moon_moser :=
  ErdosSwarm.Results.erdos_775_variants_moon_moser

-- The same statement, written out token for token as in FC 775.lean.
section Literal

open Filter

namespace Erdos775

example :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C :=
  ErdosSwarm.Results.erdos_775_variants_moon_moser

end Erdos775

end Literal

section Steps

-- The constant is `3`.
example : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + 3 := by
  intro n G
  have h := ErdosSwarm.Erdos775.card_cliqueSizes_le_log G
  have hcast : ((SimpleGraph.cliqueSizes G).ncard : ℝ) + (Nat.log 2 n : ℝ) ≤ (n : ℝ) + 2 := by
    exact_mod_cast h
  have hlog : Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
        rw [show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      exact ((Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast hn)).2 hlt).le
  linarith

-- The integer form: `#cliqueSizes G + ⌊log₂ n⌋ ≤ n + 2`.
example (n : ℕ) (G : SimpleGraph (Fin n)) :
    (SimpleGraph.cliqueSizes G).ncard + Nat.log 2 n ≤ n + 2 :=
  ErdosSwarm.Erdos775.card_cliqueSizes_le_log G

-- The Moon–Moser step: `#cliqueSizes G ≤ min (ω + 1) (2 ^ (n - ω))` for some `ω ≤ n`.
example (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ ω ≤ n, (SimpleGraph.cliqueSizes G).ncard ≤ ω + 1 ∧
      (SimpleGraph.cliqueSizes G).ncard ≤ 2 ^ (n - ω) :=
  ErdosSwarm.Erdos775.card_cliqueSizes_le_min G

end Steps

/--
info: 'ErdosSwarm.Results.erdos_775_variants_moon_moser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_775_variants_moon_moser
