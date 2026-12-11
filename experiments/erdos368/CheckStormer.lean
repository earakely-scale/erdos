import ErdosSwarm

/-!
# Check: Erdős #368, `erdos_368.variants.tendsto` (Pólya) via Størmer's lemma

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos368/CheckStormer.lean`
-/

open Pell

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos368.erdos_368.variants.tendsto :=
  ErdosSwarm.Results.erdos_368_variants_tendsto

-- The same statement, written out as in FC 368.lean.
section Literal

namespace Erdos368
open Filter

example : Tendsto F atTop atTop := ErdosSwarm.Erdos368Stormer.tendsto_F

end Erdos368

end Literal

-- Størmer's lemma, restated.
example {d : ℤ} {a₁ : Solution₁ d} (h : IsFundamental a₁) {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y)
    (hrad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a.y → (p : ℤ) ∣ d) : a = a₁ :=
  ErdosSwarm.Erdos368Stormer.stormer h hax hay hrad

-- Instance: `(3, 2)` solves `x² − 2y² = 1` and every prime of `y = 2` divides `d = 2`,
-- so it is the fundamental solution for `d = 2`.
example (a₁ : Solution₁ 2) (h : IsFundamental a₁) :
    a₁ = Solution₁.mk 3 2 (by norm_num) :=
  (ErdosSwarm.Erdos368Stormer.stormer h (by simp) (by simp)
    fun _ _ hp => by simpa using hp).symm

/--
info: 'ErdosSwarm.Erdos368Stormer.tendsto_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos368Stormer.tendsto_F

/--
info: 'ErdosSwarm.Erdos368Stormer.stormer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos368Stormer.stormer

/--
info: 'ErdosSwarm.Results.erdos_368_variants_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_368_variants_tendsto
