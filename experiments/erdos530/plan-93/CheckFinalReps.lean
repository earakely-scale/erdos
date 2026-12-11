import ErdosSwarm

/-!
# Root-import checks for the final representation bounds in Erdős #530

The matching bound uses the two pair thresholds independently. The examples below
check the bound on an empty seed and on individual difference and sum counts,
including a sum with a diagonal representation.
-/

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap94 (AdditiveMatchingBound RepBound matching_bound_of_pair_degrees)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount)
open scoped Classical

example {s : State} {T A : ℕ}
    (he : Uniform s.edges s.live 2) (ht : Uniform s.triples s.live 3)
    (hdeg : ∀ p ⊆ s.live, p.card = 2 →
      (incident s.triples p).card < T ∧ (incident (active s) p).card < A)
    {S X : Finset ℕ} (hS : S ⊆ s.live) (hind : s.leaf.graph.IsIndepSet (S : Set ℕ))
    (p : ℕ → Finset ℕ) (hp : ∀ x ∈ X, p x ⊆ S ∧ (p x).card = 2)
    (hdis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (p x) (p y))
    (hq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → p x ∪ p y ∈ quads S) :
    X.card ≤ A + 2 * T - 2 :=
  matching_bound_of_pair_degrees he ht hdeg hS hind p hp hdis hq

example {s : State} {th : Thresholds} (hs : StoredFaces s)
    (stop : queryT s th = none) {S : Finset ℕ} (hS : S ⊆ s.live)
    (hind : s.leaf.graph.IsIndepSet (S : Set ℕ)) :
    AdditiveMatchingBound S (th.pairActive + 2 * th.pairTriples - 2) :=
  matching_bound_of_queryT_eq_none hs stop hS hind

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {S : Finset ℕ} (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) :
    RepBound S (32 * (L : ℝ) ^ 2 + 8 * L) :=
  final_reps hL hP hS hind

example (R : FinalRules) : FinalRules := { R with reps := final_reps }

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) :
    RepBound ∅ (32 * (L : ℝ) ^ 2 + 8 * L) :=
  final_reps hL hP (empty_subset _) (by simp)

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {S : Finset ℕ} (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) :
    (diffCount S 2 : ℝ) ≤ 32 * (L : ℝ) ^ 2 + 8 * L ∧
    (sumCount S 6 : ℝ) ≤ 32 * (L : ℝ) ^ 2 + 8 * L := by
  obtain ⟨hd, hj⟩ := final_reps hL hP hS hind
  exact ⟨hd 2 (by decide), hj 6⟩

example : diffCount (range 7) 2 = 5 ∧ sumCount (range 7) 6 = 7 := by decide

/--
info: 'ErdosSwarm.Erdos530Gap94.matching_bound_of_pair_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matching_bound_of_pair_degrees

/--
info: 'ErdosSwarm.Erdos530Gap93.matching_bound_of_queryT_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matching_bound_of_queryT_eq_none

/--
info: 'ErdosSwarm.Erdos530Gap93.final_reps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_reps
