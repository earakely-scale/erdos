import ErdosSwarm

/-! Root-import checks for the packed score upper bound W2 and the partner maps P1. -/

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (leaves)

-- The binders of the Plan.lean `PackedUpper`, written out.
example : PackedUpper ↔
    ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
      ∀ P ∈ leaves C (lastLevel M), ∀ S ⊆ P.live, P.graph.IsIndepSet (S : Set ℕ) →
      (S.card : ℝ) ≤ 2 * m M → ∀ B ⊆ P.live \ S, ∀ R ∈ Set.Icc 1 maxRadius,
      (B.card : ℝ) ≤ 2 * m M / R →
        ∃ g : ℕ → Bool × ℤ, totalScore M R S B g ≤ R + incidenceError (w M) R :=
  Iff.rfl

-- The exact `incidenceError`, with all three powers of R.
example (w R : ℝ) : incidenceError w R =
    W 0 * (1536 / w ^ 4 + 8 * R * (1 / w ^ 14 + 3600 / w ^ 10 + 8 / w ^ 2) +
      R ^ 2 * (7680 / w ^ 7 + 6656 / w ^ 10 + 2 / w ^ 16)) := rfl

-- The Plan.lean statement, unchanged.
example (_hc : Census) (_hr : LocalReps) (_hp : MappedPacking) (_hb : TransferBudget) :
    PackedUpper := packed_upper _hc _hr _hp _hb

-- With the accepted inputs, as in `visible_gap_94`.
theorem packedUpper_closed : PackedUpper :=
  packed_upper terminal_census local_reps mapped_packing transfer_budget

theorem one_le_maxRadius : (1 : ℝ) ≤ maxRadius := by
  norm_num [maxRadius, delta, eta, rho]

-- The endpoint R = 1 with an empty outsider set.
example {M : ℕ} (hm : LargeHost M) {C : Finset ℕ} (hC : C ⊆ host M)
    (hcard : (C.card : ℝ) ≤ 4 * m M) (P : ErdosSwarm.Erdos530Gap.Leaf)
    (hP : P ∈ leaves C (lastLevel M)) (S : Finset ℕ) (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) (hs : (S.card : ℝ) ≤ 2 * m M) :
    ∃ g : ℕ → Bool × ℤ, totalScore M 1 S ∅ g ≤ 1 + incidenceError (w M) 1 :=
  packedUpper_closed hm hC hcard P hP S hS hind hs ∅ (empty_subset _) 1
    ⟨le_rfl, one_le_maxRadius⟩ (by rw [card_empty, Nat.cast_zero]; positivity)

-- The endpoint R = maxRadius, where `|B| ≤ 2m / maxRadius`.
example {M : ℕ} (hm : LargeHost M) {C : Finset ℕ} (hC : C ⊆ host M)
    (hcard : (C.card : ℝ) ≤ 4 * m M) (P : ErdosSwarm.Erdos530Gap.Leaf)
    (hP : P ∈ leaves C (lastLevel M)) (S : Finset ℕ) (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) (hs : (S.card : ℝ) ≤ 2 * m M)
    (B : Finset ℕ) (hB : B ⊆ P.live \ S) (hb : (B.card : ℝ) ≤ 2 * m M / maxRadius) :
    ∃ g : ℕ → Bool × ℤ, totalScore M maxRadius S B g ≤ maxRadius + incidenceError (w M) maxRadius :=
  packedUpper_closed hm hC hcard P hP S hS hind hs B hB maxRadius
    ⟨one_le_maxRadius, le_rfl⟩ hb

-- The endpoint R = maxRadius with an empty outsider set.
example {M : ℕ} (hm : LargeHost M) {C : Finset ℕ} (hC : C ⊆ host M)
    (hcard : (C.card : ℝ) ≤ 4 * m M) (P : ErdosSwarm.Erdos530Gap.Leaf)
    (hP : P ∈ leaves C (lastLevel M)) (S : Finset ℕ) (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) (hs : (S.card : ℝ) ≤ 2 * m M) :
    ∃ g : ℕ → Bool × ℤ, totalScore M maxRadius S ∅ g ≤ maxRadius + incidenceError (w M) maxRadius :=
  packedUpper_closed hm hC hcard P hP S hS hind hs ∅ (empty_subset _) maxRadius
    ⟨one_le_maxRadius, le_rfl⟩ (by
      rw [card_empty, Nat.cast_zero]
      exact div_nonneg (by positivity) (zero_le_one.trans one_le_maxRadius))

/--
info: 'ErdosSwarm.Erdos530Gap94.packed_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.packed_upper

/--
info: 'ErdosSwarm.Erdos530Gap94.mapped_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.mapped_packing

/-- info: 'packedUpper_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packedUpper_closed
