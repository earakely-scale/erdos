import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos1135Small`

FC `Wikipedia/CollatzConjecture.lean`, line 53 (`collatz_conjecture`, which FC `1135.lean`
line 47 takes as `erdos_1135` by `type_of%`), restated token for token, except that the
hypothesis `(hn : n > 0)` is written as `n > 0 →`. The restated body is checked against the
`type_of%` of `Erdos1135.erdos_1135` by `rfl`, then proved with `n ≤ 1000000` added; the axioms
are pinned.
-/

namespace Erdos1135

open CollatzConjecture ErdosSwarm.Erdos1135Small

example : (type_of% Erdos1135.erdos_1135) =
    ∀ (n : ℕ), n > 0 → ∃ m, collatzStep^[m] n = 1 := rfl

example : ∀ (n : ℕ), n > 0 → n ≤ 1000000 → ∃ m, collatzStep^[m] n = 1 :=
  collatz_le_1000000

-- An instance, and FC's own step function reaching 1 from 27 in 111 steps.
example : ∃ m, collatzStep^[m] 27 = 1 := collatz_le_1000000 27 (by norm_num) (by norm_num)
example : collatzStep^[111] 27 = 1 := by decide +kernel

-- `step` agrees with `collatzStep` on an odd and an even number.
example : step 27 = 82 ∧ step 82 = 41 := by decide +kernel

-- The fuel 300 is enough: `626331` has the largest stopping time below 10⁶, 287 steps.
example : drops 626331 287 626331 = false := by decide +kernel
example : drops 626331 288 626331 = true := by decide +kernel

/--
info: 'ErdosSwarm.Erdos1135Small.collatz_le_1000000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1135Small.collatz_le_1000000

end Erdos1135
