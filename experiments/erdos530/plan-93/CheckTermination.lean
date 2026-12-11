import ErdosSwarm

/-!
# Termination and all five terminal degrees in the 93/100 plan

These checks import the library root. They cover arbitrary answer functions, the empty
container, and both the ordinary and final thresholds. They also allow all three vertex
thresholds to vanish at once.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap.Refinement.Accounting (Bounded Uniform Avoids)
open scoped Classical

example (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) :
    queryT (runT C th answer (C.card + C.card.choose 2)).1 th = none :=
  runT_terminates C th answer ht ha

example (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) :
    let s := (runT C th answer (steps C)).1
    Bounded s.edges 1 th.vertexEdges ∧ Bounded s.triples 2 th.pairTriples ∧
      Bounded s.triples 1 th.vertexTriples ∧ Bounded (active s) 2 th.pairActive ∧
      Bounded (active s) 1 th.vertexActive :=
  runT_terminal_bounds C th answer ht ha

example (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) (i : ℕ) :
    let s := (runT C th answer i).1
    Uniform s.edges s.live 2 ∧ Uniform s.triples s.live 3 ∧ Avoids s.triples s.edges := by
  obtain ⟨he, ht, hav⟩ := runT_storedFaces C th answer ht ha i
  exact ⟨he, ht, hav⟩

example (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) :
    queryT (runT ∅ th answer 0).1 th = none := by
  simpa [steps] using runT_terminates ∅ th answer ht ha

example (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) :
    let th : Thresholds := ⟨0, 1, 0, 1, 0⟩
    queryT (runT C th answer (steps C)).1 th = none :=
  runT_terminates C _ answer (by decide) (by decide)

example (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) {l : ℕ} (hl : 0 < l) :
    query (run C l answer (steps C)).1 l = none := by
  have stop := runT_terminates C (Thresholds.ordinary l) answer hl (pow_pos hl 2)
  simpa only [runT_ordinary, queryT_ordinary] using stop

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) :
    ∀ v ∈ P.live, (P.live.filter (P.graph.Adj v)).card ≤ L :=
  final_degree hL hP

example (R : FinalRules) : FinalRules := { R with degree := final_degree }

/--
info: 'ErdosSwarm.Erdos530Gap93.runT_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms runT_terminates

/--
info: 'ErdosSwarm.Erdos530Gap93.runT_terminal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms runT_terminal_bounds

/--
info: 'ErdosSwarm.Erdos530Gap93.final_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_degree
