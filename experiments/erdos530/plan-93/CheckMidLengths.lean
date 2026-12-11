import ErdosSwarm

/-!
# Edge rows at the lengths 696 through 1016 for Erdős #530

The range theorem is specialized to 696, 768 and 1016. At (768, 0) the right arm is 768, so the
rows there must carry the shoulder at 384. The center and interval counts of the three lengths
match `mid-ends.txt`.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.EdgeCenters

example {n : ℕ} (h₀ : 696 ≤ n) (h₁ : n ≤ 1016) (h₈ : 8 ∣ n) : LengthRows n :=
  LengthsMid.lengthRows h₀ h₁ h₈

example : LengthRows 696 := LengthsMid.lengthRows (by norm_num) (by norm_num) (by norm_num)
example : LengthRows 768 := LengthsMid.lengthRows (by norm_num) (by norm_num) (by norm_num)
example : LengthRows 1016 := LengthsMid.lengthRows (by norm_num) (by norm_num) (by norm_num)

-- The capped center 0 of length 768 gets real rows with the shoulder at 0 + 384.
example (s : ℕ) (hs : s ≤ 768) (hedge : s ≤ 327 ∨ 768 < s + 327) :
    ∃ c : Nodes 768 → ℝ, RowOK 768 0 s c ∧ Shoulder 0 384 c := by
  have h768 : LengthRows 768 := LengthsMid.lengthRows (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hrow, hcut, -⟩ := h768 0 (mem_centers.2 ⟨by norm_num, by decide⟩) s hs hedge
  exact ⟨c, hrow, hcut rfl⟩

-- The capped centers of 696 and 1016: none below 768, and 1016 - 768 = 248 at 1016.
example : centers 696 = List.range' 0 349 := by decide +kernel
example : (centers 1016).head? = some 248 ∧ (centers 1016).length = 261 := by decide +kernel

-- Center and interval counts of the three specialized lengths.
example : Mid.L696.endpoints.length = 349 ∧
    (Mid.L696.endpoints.map List.length).sum = 4480 := by decide +kernel
example : Mid.L768.endpoints.length = 385 ∧
    (Mid.L768.endpoints.map List.length).sum = 4695 := by decide +kernel
example : Mid.L1016.endpoints.length = 261 ∧
    (Mid.L1016.endpoints.map List.length).sum = 2610 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.LengthsMid.lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.LengthsMid.lengthRows

/-- info: 'ErdosSwarm.Erdos530Gap93.Mid.L768.lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.Mid.L768.lengthRows
