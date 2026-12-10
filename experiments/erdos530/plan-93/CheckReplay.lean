import ErdosSwarm

/-!
# Erdős #530, 93/100 plan R1: deterministic replay of the generalized refinement

Imports only the library root. Restates the prefix replay, the fixed-set replay and the
injectivity on leaves for an arbitrary threshold tuple, plugs the last into the `replay`
field of `FinalRules` at the final thresholds, and checks the empty prefix and the
ordinary thresholds, where it recovers Gap103's `follow_fixed`.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap.Refinement (follow steps)

-- Prefix replay: every threshold tuple, container, target and number of steps.
example (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) (i : ℕ) :
    (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ⊆ I ∧
      ∀ F : Finset ℕ, (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ⊆ F → F ⊆ I →
        runT C th (fun _ f => decide (f ⊆ F)) i = runT C th (fun _ f => decide (f ⊆ I)) i :=
  runT_replay_prefix C th I i

-- The identical prefix includes the yes indices (the second component).
example (C : Finset ℕ) (th : Thresholds) (I F : Finset ℕ) (i : ℕ)
    (hF : (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ⊆ F) (hFI : F ⊆ I) :
    (runT C th (fun _ f => decide (f ⊆ F)) i).2 = (runT C th (fun _ f => decide (f ⊆ I)) i).2 :=
  congrArg Prod.snd ((runT_replay_prefix C th I i).2 F hF hFI)

-- Fixed-set replay.
example (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) :
    followT C th (followT C th I).1.fixed = followT C th I :=
  followT_fixed C th I

example (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) : (followT C th I).1.fixed ⊆ I :=
  followT_fixed_subset C th I

-- Injectivity on leaves, for every threshold tuple.
example {C : Finset ℕ} {th : Thresholds} {P Q : Leaf} (hP : P ∈ leavesT C th)
    (hQ : Q ∈ leavesT C th) (h : P.fixed = Q.fixed) : P = Q :=
  leavesT_eq_of_fixed_eq hP hQ h

-- The `replay` field of `FinalRules`, at the final thresholds `(L, 2L, 8L², 16L², 1024L³)`.
example {C : Finset ℕ} {L : ℕ} {P Q : Leaf} (hP : P ∈ leavesT C (Thresholds.final L))
    (hQ : Q ∈ leavesT C (Thresholds.final L)) (h : P.fixed = Q.fixed) : P = Q :=
  final_replay hP hQ h

-- It has exactly the type of the field: it can replace the field of any `FinalRules`.
example (R : FinalRules) : FinalRules := { R with replay := final_replay }

example {C : Finset ℕ} {L : ℕ} {P Q : Leaf} (hP : P ∈ leavesT C (Thresholds.final L))
    (hQ : Q ∈ leavesT C (Thresholds.final L)) (h : P.fixed = Q.fixed) : P = Q :=
  leavesT_eq_of_fixed_eq (th := ⟨L, 2 * L, 8 * L ^ 2, 16 * L ^ 2, 1024 * L ^ 3⟩) hP hQ h

-- The empty prefix: nothing is recorded, and every subset of the target gives the start state.
example (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) :
    (runT C th (fun _ f => decide (f ⊆ I)) 0).1.fixed = ∅ := rfl

example (C : Finset ℕ) (th : Thresholds) (I F : Finset ℕ) (hFI : F ⊆ I) :
    runT C th (fun _ f => decide (f ⊆ F)) 0 = runT C th (fun _ f => decide (f ⊆ I)) 0 :=
  (runT_replay_prefix C th I 0).2 F (empty_subset _) hFI

-- The empty target records nothing, so its replay is itself.
example (C : Finset ℕ) (th : Thresholds) : (followT C th ∅).1.fixed = ∅ :=
  subset_empty.mp (followT_fixed_subset C th ∅)

-- Ordinary thresholds: R0 turns R1 into Gap103's `follow_fixed` for the accepted run.
example (C I : Finset ℕ) (l : ℕ) : follow C l (follow C l I).1.fixed = follow C l I := by
  simpa only [followT_ordinary] using followT_fixed C (Thresholds.ordinary l) I

example (C I : Finset ℕ) (l : ℕ) :
    followT C (Thresholds.ordinary l) (follow C l I).1.fixed = follow C l I := by
  rw [← followT_ordinary]
  exact followT_fixed C _ I

-- Ordinary thresholds: two leaves of Gap103's `leaves C l` with the same recorded set are equal.
example {C : Finset ℕ} {l : ℕ} {P Q : Leaf} (hP : P ∈ ErdosSwarm.Erdos530Gap103.leaves C l)
    (hQ : Q ∈ ErdosSwarm.Erdos530Gap103.leaves C l) (h : P.fixed = Q.fixed) : P = Q := by
  rw [← leavesT_ordinary] at hP hQ
  exact leavesT_eq_of_fixed_eq hP hQ h

/--
info: 'ErdosSwarm.Erdos530Gap93.runT_replay_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms runT_replay_prefix

/--
info: 'ErdosSwarm.Erdos530Gap93.followT_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms followT_fixed

/--
info: 'ErdosSwarm.Erdos530Gap93.leavesT_eq_of_fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leavesT_eq_of_fixed_eq

/--
info: 'ErdosSwarm.Erdos530Gap93.final_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_replay
