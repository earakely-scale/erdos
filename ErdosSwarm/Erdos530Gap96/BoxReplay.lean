import ErdosSwarm.Erdos530Gap96.BoxSound
import ErdosSwarm.Erdos530Gap96.BoxReplay.R00
import ErdosSwarm.Erdos530Gap96.BoxReplay.R01
import ErdosSwarm.Erdos530Gap96.BoxReplay.R02
import ErdosSwarm.Erdos530Gap96.BoxReplay.R03
import ErdosSwarm.Erdos530Gap96.BoxReplay.R04
import ErdosSwarm.Erdos530Gap96.BoxReplay.R05
import ErdosSwarm.Erdos530Gap96.BoxReplay.R06
import ErdosSwarm.Erdos530Gap96.BoxReplay.R07
import ErdosSwarm.Erdos530Gap96.BoxReplay.R08
import ErdosSwarm.Erdos530Gap96.BoxReplay.R09
import ErdosSwarm.Erdos530Gap96.BoxReplay.R10
import ErdosSwarm.Erdos530Gap96.BoxReplay.R11

/-!
# W5d: the kernel replay of the 4,833 box-witness cases of grid-certificate-96

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.

* `box_replay`: every case `(a, b)` of `InCases` (NOTES §4, `verify.cases`) satisfies (B),
  `boxLHS (witness n a) n a ≤ boxRHS n` with `n = a + b`.
* `box_right_cut`: the `144` stretching bases `(a, T + K_a)`, `a ≤ T`, have the right cut of
  Lemma S at `p = 72`; `box_left_cut`: the base `(T, T)` also has the left cut there.

The cases are run by `chunkOK` in the modules `BoxReplay/R00 … R11`, by
kernel evaluation (`decide +kernel`, nothing compiled is trusted).  The passage from (B) to the grid
inequality (Lemma A), Lemma S itself, the reflection and the induction on the arms are
brief W5e.
-/

namespace ErdosSwarm.Erdos530Gap96.Box

open Finset

theorem boxK_eq (a : ℕ) : boxK a = if a = 0 then 72 else if a = 1 then 6 else 0 := by
  match a with
  | 0 => rfl
  | 1 => rfl
  | a + 2 => simp [boxK]

/-- Every case `(a + b, a)` with `a ≤ T` and `boxLo a ≤ b ≤ boxHi a` passes the checker. -/
theorem caseOK_cover {a b : ℕ} (ha : a ≤ 143) (hlo : boxLo a ≤ b) (hhi : b ≤ boxHi a) :
    boxLHS (witness (a + b) a) (a + b) a ≤ boxRHS (a + b) := by
  by_cases h0 : a < 36
  · exact chunkOK_spec chunk00 (by omega) h0 hlo hhi
  by_cases h1 : a < 49
  · exact chunkOK_spec chunk01 (by omega) h1 hlo hhi
  by_cases h2 : a < 59
  · exact chunkOK_spec chunk02 (by omega) h2 hlo hhi
  by_cases h3 : a < 67
  · exact chunkOK_spec chunk03 (by omega) h3 hlo hhi
  by_cases h4 : a < 74
  · exact chunkOK_spec chunk04 (by omega) h4 hlo hhi
  by_cases h5 : a < 80
  · exact chunkOK_spec chunk05 (by omega) h5 hlo hhi
  by_cases h6 : a < 86
  · exact chunkOK_spec chunk06 (by omega) h6 hlo hhi
  by_cases h7 : a < 93
  · exact chunkOK_spec chunk07 (by omega) h7 hlo hhi
  by_cases h8 : a < 101
  · exact chunkOK_spec chunk08 (by omega) h8 hlo hhi
  by_cases h9 : a < 110
  · exact chunkOK_spec chunk09 (by omega) h9 hlo hhi
  by_cases h10 : a < 121
  · exact chunkOK_spec chunk10 (by omega) h10 hlo hhi
  exact chunkOK_spec chunk11 (by omega) (by omega) hlo hhi

theorem inCases_bounds {a b : ℕ} (h : InCases a b) : a ≤ 143 ∧ boxLo a ≤ b ∧ b ≤ boxHi a := by
  simp only [InCases, boxLo, boxHi, boxT, boxK_eq] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- **The W5d replay.** Every finite case of NOTES §4 satisfies the box inequality (B). -/
theorem box_replay {a b : ℕ} (h : InCases a b) :
    boxLHS (witness (a + b) a) (a + b) a ≤ boxRHS (a + b) := by
  obtain ⟨ha, hlo, hhi⟩ := inCases_bounds h
  exact caseOK_cover ha hlo hhi

theorem cuts_right_check :
    allR (fun a => cutOK (a + boxHi a) a (a + boxHi a - 71)) 144 = true := by
  decide +kernel

theorem cut_left_check : cutOK (boxT + boxT) boxT 72 = true := by
  decide +kernel

/-- The stretching bases `(a, T + K_a)`, `a ≤ T`, have the right cut of Lemma S at `p = 72`. -/
theorem box_right_cut {a : ℕ} (ha : a ≤ boxT) :
    rightCut (witness (a + (boxT + boxK a)) a) (a + (boxT + boxK a)) a 72 := by
  have h := allR_spec cuts_right_check a (by rw [boxT] at ha; omega)
  exact rightCut_of_cutOK (by rw [boxT]; omega) (by rw [boxT]; omega) h

/-- The base `(T, T)` also has the left cut of Lemma S at `p = 72`. -/
theorem box_left_cut : leftCut (witness (boxT + boxT) boxT) boxT 72 :=
  leftCut_of_cutOK (by rw [boxT]; omega) (by rw [boxT]) cut_left_check

end ErdosSwarm.Erdos530Gap96.Box
