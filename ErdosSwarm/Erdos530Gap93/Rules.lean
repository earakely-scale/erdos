import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap103.Data

/-!
# Erdős #530, 93/100 plan R0: the refinement run with general thresholds

The 93/100 plan (`ErdosSwarm/Erdos530Gap93/Plan.lean`) runs the five-rule graph refinement of
`Erdos530Gap/Queries.lean` with five separate minimum degrees, one per rule, so that the final
refinement can use the thresholds `(L, 2L, 8L², 16L², 1024L³)` of threshold Lemma 5. The
definitions `Thresholds`, `Thresholds.ordinary`, `Thresholds.final`, `queryT`, `runT`, `followT`
and `leavesT` are in the root-imported `Data.lean`. This module proves R0: with the ordinary
thresholds `(l, l, l², l², l³)` the generalized run is the accepted one.

* `queryT_ordinary`: `queryT s (Thresholds.ordinary l) = query s l`.
* `runT_ordinary`: the runs agree for every answer function and every number of steps,
  including `0` and the steps before termination.
* `followT_ordinary`: R0, `followT C (Thresholds.ordinary l) I = follow C l I`.
* `leavesT_ordinary`: the leaves agree with Gap103's `leaves C l`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open scoped Classical

noncomputable section

/- ## R0: the ordinary thresholds give the accepted run -/

/-- With the ordinary thresholds the five queries are those of the accepted refinement. -/
theorem queryT_ordinary (s : State) (l : ℕ) :
    queryT s (Thresholds.ordinary l) = Refinement.query s l := rfl

/-- With the ordinary thresholds the generalized run agrees with the accepted run for every
answer function after every number of steps. -/
theorem runT_ordinary (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool) (n : ℕ) :
    runT C (Thresholds.ordinary l) answer n = Refinement.run C l answer n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [runT, Refinement.run, ih]
    rfl

/-- R0. The generalized run agrees with the accepted one on the ordinary thresholds. -/
theorem followT_ordinary (C I : Finset ℕ) (l : ℕ) :
    followT C (Thresholds.ordinary l) I = follow C l I :=
  runT_ordinary C l _ (steps C)

/-- The terminal leaves of the ordinary thresholds are those of the accepted run. -/
theorem leavesT_ordinary (C : Finset ℕ) (l : ℕ) :
    leavesT C (Thresholds.ordinary l) = Erdos530Gap103.leaves C l := by
  simp only [leavesT, Erdos530Gap103.leaves, followT_ordinary]

end

end ErdosSwarm.Erdos530Gap93
