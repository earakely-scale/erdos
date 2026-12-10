import ErdosSwarm

/-! Root-import checks for brief C1, the narrow first-level leaves that follow a large
Sidon target in a first container. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

-- The two definitions moved to Data.lean are unchanged from Plan.lean.
example (B S : Finset ℕ) (L : ℕ) (J H P Q : ℝ) : loss B S L J H P Q =
    8 * (B.card : ℝ) ^ 2 * J * S.card / H ^ 2 +
      B.card * (L : ℝ) * (1 + 300 * J + 8 * H) + 48 * P + 100 * Q := rfl

example : MappedPacking ↔
    ∀ {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {J H : ℝ},
      S ⊆ U → G.IsIndepSet (S : Set ℕ) → B ⊆ U \ S → RepBound S J →
      (∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) → 1 ≤ H → 2 * (B.card : ℝ) * J ≤ H ^ 2 →
      ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
        (((B ×ˢ S) \ A).card : ℝ) ≤
          loss B S L J H (progCount U) (edgeFreeQuadruples G U).card := Iff.rfl

-- The exact Plan.lean statement.
example (_hc : Census) (_hp : MappedPacking) : OuterLeafSize :=
  outer_leaf_size _hc _hp

-- With the accepted census, only the packing interface remains as a hypothesis.
example (hp : MappedPacking) : OuterLeafSize := outer_leaf_size terminal_census hp

-- The conclusion written out.
example (hp : MappedPacking) {M : ℕ} (hm : LargeHost M) {C I : Finset ℕ}
    (hC : C ⊆ host M) (hCcard : (C.card : ℝ) ≤ 6 * w M ^ 18) (hIC : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) (hI : outerSize M ≤ I.card) :
    (((follow C (firstLevel M) I).1.leaf.fixed ∪
      (follow C (firstLevel M) I).1.leaf.live).card : ℝ) < 4 * m M :=
  outer_leaf_size terminal_census hp hm hC hCcard hIC hsid hI

-- The two helper lemmas: a Sidon seed has `J = 2`, and matched incidences use each of
-- the `M - 1` positive distances at most twice.
example {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) : RepBound S 2 := repBound_two_of_sidon hs

example {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hBS : Disjoint B S) (hm : Matched S B A g) :
    A.card ≤ 2 * (M - 1) := card_matched_le hS hB hBS hm

/-- info: 'ErdosSwarm.Erdos530Gap94.outer_leaf_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outer_leaf_size

/-- info: 'ErdosSwarm.Erdos530Gap94.repBound_two_of_sidon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repBound_two_of_sidon

/-- info: 'ErdosSwarm.Erdos530Gap94.card_matched_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_matched_le
