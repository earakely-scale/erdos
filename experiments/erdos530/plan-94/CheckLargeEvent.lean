import ErdosSwarm

/-! Root-import checks for brief T4, the union bound over the outer cover and the
final leaves. -/

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (leaves)
open scoped Classical

-- The moved definition is unchanged from Plan.lean.
example : FiniteWidth ↔
    ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
      ∀ P ∈ leaves C (lastLevel M), (kappa - recFrac M) * m M ≤ alpha P →
        (alpha P : ℝ) + (delta : ℝ) * ((P.live.card : ℝ) - alpha P) < (1 + eta) * m M :=
  Iff.rfl

-- T1, moved unchanged from Plan.lean.
example {M : ℕ} (hm : LargeHost M) :
    outerCost M + finalCost M + Real.log ((M : ℝ) + 1) < rate * m M :=
  count_rate hm

-- The exact Plan.lean statement of T4.
example (_ho : OuterCover) (_hw : FiniteWidth) (_ht : LeafTail)
    (_hc : type_of% @count_rate) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) :=
  large_event _ho _hw _ht _hc _hm

-- The per-container final leaf count and record bound, at the cutoff host size.
example {C I : Finset ℕ} (hC : (C.card : ℝ) ≤ 4 * m (2 ^ 448)) (hI : I ⊆ C)
    (hs : IsSidon (I : Set ℕ)) :
    ((leaves C (lastLevel (2 ^ 448))).card : ℝ) ≤ Real.exp (finalCost (2 ^ 448)) ∧
      ((Refinement.follow C (lastLevel (2 ^ 448)) I).1.fixed.card : ℝ) ≤
        recFrac (2 ^ 448) * m (2 ^ 448) := by
  have hm : LargeHost (2 ^ 448) := by
    unfold LargeHost m
    rw [Nat.cast_pow, Nat.cast_ofNat, show (448 : ℕ) = 224 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  exact ⟨final_leaf_count hm hC, final_fixed_card hm hC hI hs⟩

/-- info: 'ErdosSwarm.Erdos530Gap94.large_event' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms large_event

/-- info: 'ErdosSwarm.Erdos530Gap94.count_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_rate
