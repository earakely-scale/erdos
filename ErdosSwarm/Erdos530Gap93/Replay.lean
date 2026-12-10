import ErdosSwarm.Erdos530Gap93.Data

/-!
# Erdős #530, 93/100 plan R1: deterministic replay of the generalized refinement

The generalized run `runT C th answer` of `Data.lean` records every queried face that is
answered yes in `fixed`. Answering "is the face contained in `I`?" therefore gives the same
answers as "is the face contained in `F`?" for every `F` between the recorded set and `I`.
This is Gap103's `follow_fixed` (`Erdos530Gap103/Recorded.lean`) for an arbitrary threshold
tuple `th`. No size condition on the thresholds and no Sidon hypothesis is needed.

* `runT_replay_prefix`: after every number `i` of steps, the recorded set `F_i` of the run
  answered by `I` lies in `I`, and every `F` with `F_i ⊆ F ⊆ I` gives the identical prefix,
  state and yes indices.
* `followT_fixed`: `followT C th (followT C th I).1.fixed = followT C th I`.
* `leavesT_eq_of_fixed_eq`: two leaves of `leavesT C th` with the same recorded set are equal.
  At `th = Thresholds.final L` this is the `replay` field of `FinalRules`
  (`final_replay`).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State advance steps)
open scoped Classical

/-- R1, prefix form. After `i` steps of the run answered by containment in `I`, the recorded
set lies in `I`, and answering by containment in any `F` between the recorded set and `I`
gives exactly the same state and the same yes indices. -/
theorem runT_replay_prefix (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) (i : ℕ) :
    let r := runT C th (fun _ f => decide (f ⊆ I)) i
    r.1.fixed ⊆ I ∧ ∀ F : Finset ℕ, r.1.fixed ⊆ F → F ⊆ I →
      runT C th (fun _ f => decide (f ⊆ F)) i = r := by
  induction i with
  | zero => exact ⟨empty_subset _, fun _ _ _ => rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rcases hr : runT C th (fun _ f => decide (f ⊆ I)) i with ⟨s, Y⟩
    rw [hr] at ih
    cases hq : queryT s th with
    | none =>
      simp only [runT, hr, hq]
      exact ⟨ih.1, fun F hs hFI => by rw [ih.2 F hs hFI, hq]⟩
    | some q =>
      by_cases hy : q.face ⊆ I
      · simp only [runT, hr, hq, decide_eq_true hy, ↓reduceIte]
        change s.fixed ∪ q.face ⊆ I ∧ _
        refine ⟨union_subset ih.1 hy, fun F hs hFI => ?_⟩
        change s.fixed ∪ q.face ⊆ F at hs
        rw [ih.2 F (subset_union_left.trans hs) hFI, hq]
        simp [decide_eq_true (subset_union_right.trans hs : q.face ⊆ F)]
      · simp only [runT, hr, hq, decide_eq_false hy, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih.1, fun F hs hFI => ?_⟩
        rw [ih.2 F hs hFI, hq]
        simp [show ¬ q.face ⊆ F from fun h => hy (h.trans hFI)]

/-- The recorded set of a generalized run lies in its target. -/
theorem followT_fixed_subset (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) :
    (followT C th I).1.fixed ⊆ I :=
  (runT_replay_prefix C th I (steps C)).1

/-- R1. Replaying the generalized run with its recorded set recovers the whole terminal
state and the yes indices. -/
theorem followT_fixed (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) :
    followT C th (followT C th I).1.fixed = followT C th I := by
  obtain ⟨hsub, hreplay⟩ := runT_replay_prefix C th I (steps C)
  exact hreplay _ Subset.rfl hsub

/-- R1, injectivity. Two leaves of the generalized run with the same recorded set are equal,
for every threshold tuple. -/
theorem leavesT_eq_of_fixed_eq {C : Finset ℕ} {th : Thresholds} {P Q : Leaf}
    (hP : P ∈ leavesT C th) (hQ : Q ∈ leavesT C th) (h : P.fixed = Q.fixed) : P = Q := by
  obtain ⟨I, -, rfl⟩ := mem_image.mp hP
  obtain ⟨J, -, rfl⟩ := mem_image.mp hQ
  change (followT C th I).1.fixed = (followT C th J).1.fixed at h
  rw [← followT_fixed C th I, ← followT_fixed C th J, h]

/-- The `replay` field of `FinalRules`, at the final thresholds `(L, 2L, 8L², 16L², 1024L³)`. -/
theorem final_replay {C : Finset ℕ} {L : ℕ} {P Q : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (hQ : Q ∈ leavesT C (Thresholds.final L))
    (h : P.fixed = Q.fixed) : P = Q :=
  leavesT_eq_of_fixed_eq hP hQ h

end ErdosSwarm.Erdos530Gap93
