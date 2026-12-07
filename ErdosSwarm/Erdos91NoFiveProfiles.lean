import ErdosSwarm.Erdos91Replay.Coverage
import ErdosSwarm.Erdos91Replay.Erdos91EightData30
import ErdosSwarm.Erdos91Replay.Erdos91EightData31

/-!
# Five profiles cannot satisfy the planar three-distance equations

The two tables reproduce the three-label cases of
`experiments/erdos91/eight-three-distances/certificate.json`. Each arithmetic trace
is checked in the kernel. The coverage calculation then rules out a five-element set
in either base case.
-/

namespace ErdosSwarm.Erdos91.ThreeDistance
open Cert Replay

private theorem all_of_take_drop {α : Type} {p : α → Bool} {l : List α} (n : ℕ)
    (ha : (l.take n).all p = true) (hb : (l.drop n).all p = true) : l.all p = true := by
  simpa only [← List.all_append, List.take_append_drop] using Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

-- Each generated chunk contains at most 40 records. Check eight at a time so the kernel
-- can release the intermediate polynomials between batches.
set_option Elab.async false

local macro "check_traces" : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals
     as_aux_lemma =>
       iterate 4 (refine all_of_take_drop 8 ?_ ?_; · as_aux_lemma => decide +kernel)
       decide +kernel))

set_option maxHeartbeats 2000000 in
private theorem checks_one : refs0.all (checkRef 0) = true := by
  simp only [refs0, List.all_append, Bool.and_eq_true]
  check_traces

set_option maxHeartbeats 2000000 in
private theorem checks_x : refs1.all (checkRef 1) = true := by
  simp only [refs1, List.all_append, Bool.and_eq_true]
  check_traces

private theorem covers_one : survivors (refs0.map Ref.P) 5 = [] := by decide +kernel

private theorem covers_x : survivors (refs1.map Ref.P) 5 = [] := by decide +kernel

/-- Five distinct profiles are impossible with three distinct nonzero distance labels when
the squared base is either `1` or the non-antipodal label `x`. -/
theorem no_five_profiles {x y s : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) (hs : s = 1 ∨ (s = x ∧ x ≠ 4))
    {S : Finset (Fin 27)} (hS : 5 ≤ S.card) (h : Equations x y s S) : False := by
  rcases hs with rfl | ⟨rfl, hx4⟩
  · exact not_equations_of_empty (base := 0) ⟨hx0, hx1, hy0, hy1, hxy, by simp⟩
      checks_one covers_one hS h
  · exact not_equations_of_empty (base := 1) ⟨hx0, hx1, hy0, hy1, hxy, fun _ => hx4⟩
      checks_x covers_x hS h

end ErdosSwarm.Erdos91.ThreeDistance
