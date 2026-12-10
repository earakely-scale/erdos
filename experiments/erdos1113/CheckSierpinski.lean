import ErdosSwarm

/-!
# Check: Erdős #1113, `erdos_1113.variants.infinitely_many_sierpinski` (Sierpiński 1960)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1113/CheckSierpinski.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1113.erdos_1113.variants.infinitely_many_sierpinski :=
  ErdosSwarm.Results.erdos_1113_variants_infinitely_many_sierpinski

-- The same statement, written out token for token as in FC 1113.lean.
section Literal

namespace Erdos1113

example :
    Set.Infinite {k : ℕ | k.IsSierpinskiNumber} :=
  ErdosSwarm.Results.erdos_1113_variants_infinitely_many_sierpinski

end Erdos1113

end Literal

section Cases

open ErdosSwarm.Erdos1113

-- The step of the progression and the covering set.
example : step = 140100870 := by decide
example : coverSet = [3, 5, 7, 13, 19, 37, 73] := rfl

-- Each covering prime is prime, and `2 ^ 36 ≡ 1` modulo it.
example : ∀ p ∈ coverSet, p.Prime := by unfold coverSet; decide
example : ∀ p ∈ coverSet, 2 ^ 36 % p = 1 := by unfold coverSet; decide

-- `j = 0` is Selfridge's `78557`; `j = 1` gives `140179427`.
example : (78557 : ℕ).IsSierpinskiNumber := by simpa using isSierpinskiNumber_add_mul 0
example : (140179427 : ℕ).IsSierpinskiNumber := by
  simpa [step] using isSierpinskiNumber_add_mul 1

-- Sample factors for `n = 0, 1, 2`.
example : 78557 * 2 ^ 0 + 1 = 3 * 26186 := by norm_num
example : 78557 * 2 ^ 1 + 1 = 5 * 31423 := by norm_num
example : 78557 * 2 ^ 2 + 1 = 3 * 104743 := by norm_num

-- Every prime of the set is needed: the residues `r = 3, 27, 15, 11` are covered only by
-- `73, 37, 19, 13` respectively.
example : ∀ p ∈ coverSet, p ∣ 78557 * 2 ^ 3 + 1 ↔ p = 73 := by unfold coverSet; decide
example : ∀ p ∈ coverSet, p ∣ 78557 * 2 ^ 27 + 1 ↔ p = 37 := by unfold coverSet; decide
example : ∀ p ∈ coverSet, p ∣ 78557 * 2 ^ 15 + 1 ↔ p = 19 := by unfold coverSet; decide
example : ∀ p ∈ coverSet, p ∣ 78557 * 2 ^ 11 + 1 ↔ p = 13 := by unfold coverSet; decide

-- Periodicity in action at `n = 39 = 36 + 3`: `73` divides again.
example : 73 ∣ 140179427 * 2 ^ 39 + 1 := by decide

-- Not every odd number is Sierpiński: `k = 1` is odd but `1 · 2 ^ 1 + 1 = 3` is prime.
example : ¬ (1 : ℕ).IsSierpinskiNumber := fun h => (h.2 1).2 (by norm_num)

-- Even numbers are excluded by definition.
example : ¬ (2 : ℕ).IsSierpinskiNumber := fun h => h.1 (by norm_num)

end Cases

/--
info: 'ErdosSwarm.Results.erdos_1113_variants_infinitely_many_sierpinski' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1113_variants_infinitely_many_sierpinski

/--
info: 'ErdosSwarm.Erdos1113.isSierpinskiNumber_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1113.isSierpinskiNumber_add_mul
