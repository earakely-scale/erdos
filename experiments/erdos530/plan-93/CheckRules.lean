import ErdosSwarm

/-!
# Erdős #530, 93/100 plan R0: ordinary thresholds give the accepted run

Imports only the library root. Restates `followT_ordinary` and checks that `runT` agrees with
the accepted `run` for every answer function and every number of steps, including `0`.
-/

open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

-- R0, exactly as stated in `Plan.lean`.
example (C I : Finset ℕ) (l : ℕ) :
    followT C (Thresholds.ordinary l) I = Refinement.follow C l I :=
  followT_ordinary C I l

-- The runs agree for an arbitrary answer function after any number of steps.
example (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool) (n : ℕ) :
    runT C (Thresholds.ordinary l) answer n = Refinement.run C l answer n :=
  runT_ordinary C l answer n

-- Time zero: both runs start from the same state with no recorded answers.
example (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool) :
    runT C (Thresholds.ordinary l) answer 0 = Refinement.run C l answer 0 :=
  runT_ordinary C l answer 0

example (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool) :
    runT C th answer 0 = (⟨∅, C, ∅, ∅⟩, ∅) := rfl

-- Before termination: one step of each run, for any answer function and time.
example (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool) (i : ℕ) :
    runT C (Thresholds.ordinary l) answer (i + 1) = Refinement.run C l answer (i + 1) :=
  runT_ordinary C l answer (i + 1)

-- The answer function need not come from a Sidon set: constant answers also agree.
example (C : Finset ℕ) (l n : ℕ) (b : Bool) :
    runT C (Thresholds.ordinary l) (fun _ _ => b) n = Refinement.run C l (fun _ _ => b) n :=
  runT_ordinary C l _ n

example (s : Refinement.State) (l : ℕ) :
    queryT s (Thresholds.ordinary l) = Refinement.query s l :=
  queryT_ordinary s l

example (C : Finset ℕ) (l : ℕ) :
    leavesT C (Thresholds.ordinary l) = ErdosSwarm.Erdos530Gap103.leaves C l :=
  leavesT_ordinary C l

-- The final thresholds of threshold Lemma 5.
example (L : ℕ) : Thresholds.final L = ⟨L, 2 * L, 8 * L ^ 2, 16 * L ^ 2, 1024 * L ^ 3⟩ := rfl
example (l : ℕ) : Thresholds.ordinary l = ⟨l, l, l ^ 2, l ^ 2, l ^ 3⟩ := rfl

/--
info: 'ErdosSwarm.Erdos530Gap93.queryT_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms queryT_ordinary

/--
info: 'ErdosSwarm.Erdos530Gap93.runT_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms runT_ordinary

/--
info: 'ErdosSwarm.Erdos530Gap93.followT_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms followT_ordinary

/--
info: 'ErdosSwarm.Erdos530Gap93.leavesT_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leavesT_ordinary
