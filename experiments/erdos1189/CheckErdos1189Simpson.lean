import ErdosSwarm

/-!
# Fixture for Erdős #1189 `variants.simpson`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It evaluates the
key lemma `uncovered_card` on the system `0 (mod 2)`, `1 (mod 4)`, where the bound `L / 2^j` is
attained (one uncovered residue out of `4`), shows that the hypothesis "some integer is missed"
is needed (`0 (mod 2)`, `1 (mod 2)` miss nothing), and applies Simpson's bound to Sun's
irreducible covering set `{2, 3, 4, 6, 12}` (the divisors `> 1` of `12`): `12 ≤ 2 ^ 4`.
-/

open Finset

/-- The Results entry. -/
example : type_of% @_root_.Erdos1189.erdos_1189.variants.simpson :=
  ErdosSwarm.Results.erdos_1189_variants_simpson

-- The literal FC statement (FC 1189.lean:172-173, `namespace Erdos1189`).

namespace Erdos1189

example (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) :=
  ErdosSwarm.Erdos1189.simpson M hM

example (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) :=
  ErdosSwarm.Results.erdos_1189_variants_simpson M hM

end Erdos1189

/-- The bound of `uncovered_card` is attained: `0 (mod 2)` and `1 (mod 4)` miss `3`, and they
miss exactly one residue in `[0, 4)`, so `4 = 2 ^ 2 · 1`. -/
example :
    4 ≤ 2 ^ (univ : Finset (Fin 2)).card * ((range 4).filter
      (fun x : ℕ => ∀ i ∈ (univ : Finset (Fin 2)), ¬ (x : ℤ) ≡ ![0, 1] i [ZMOD (![2, 4] i)])).card ∧
    ((range 4).filter
      (fun x : ℕ => ∀ i ∈ (univ : Finset (Fin 2)), ¬ (x : ℤ) ≡ ![0, 1] i [ZMOD (![2, 4] i)])).card
      = 1 :=
  ⟨ErdosSwarm.Erdos1189.uncovered_card 4 (by norm_num) univ ![2, 4] ![0, 1] (by decide)
    (by decide) 3 (by decide), by decide⟩

/-- The hypothesis that some integer is missed is needed: `0 (mod 2)` and `1 (mod 2)` miss
nothing, so the count is `0` and `2 ≤ 2 ^ 2 · 0` fails. -/
example :
    ((range 2).filter
      (fun x : ℕ => ∀ i ∈ (univ : Finset (Fin 2)), ¬ (x : ℤ) ≡ ![0, 1] i [ZMOD (![2, 2] i)])).card
      = 0 := by
  decide

/-- Sun's set for `p = 3` is `{2, 3, 4, 6, 12}`, the divisors `> 1` of `12`. -/
example : (2 ^ (3 - 1) * 3 : ℕ).divisors.filter (1 < ·) = {2, 3, 4, 6, 12} := by
  decide

/-- Simpson's bound on Sun's irreducible covering set for `p = 3`: its largest modulus `12` is at
most `2 ^ (5 - 1) = 16`. -/
example : (12 : ℕ) ≤ 2 ^ (((2 ^ (3 - 1) * 3 : ℕ).divisors.filter (1 < ·)).card - 1) :=
  ErdosSwarm.Erdos1189.simpson _ (ErdosSwarm.Erdos1189.sun 3 Nat.prime_three ⟨1, rfl⟩) 12
    (by decide)

/-- The same instance, evaluated: `5` moduli, and `12 ≤ 16`. -/
example : ((2 ^ (3 - 1) * 3 : ℕ).divisors.filter (1 < ·)).card = 5 ∧ (12 : ℕ) ≤ 2 ^ (5 - 1) := by
  decide

/-- info: 'ErdosSwarm.Erdos1189.uncovered_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.uncovered_card

/-- info: 'ErdosSwarm.Erdos1189.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.fiber_bound

/-- info: 'ErdosSwarm.Erdos1189.simpson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.simpson

/-- info: 'ErdosSwarm.Results.erdos_1189_variants_simpson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_1189_variants_simpson
