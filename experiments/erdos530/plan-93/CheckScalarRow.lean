import ErdosSwarm

/-! Five individual floors, saturated shortfalls, and a boundary row of the 93/100 certificate. -/

open ErdosSwarm.Erdos530Gap93

example {n : ℕ} (c : Nodes n → ℕ) (j : Nodes n) :
    (scalarPotential c j : ℝ) ≤ ∑ k, broad (Nat.dist j.val k.val) * c k ∧
    (∑ k, broad (Nat.dist j.val k.val) * c k) < (scalarPotential c j : ℝ) + 5 :=
  scalarPotential_bounds c j

example {n i s : ℕ} (hn : 288 ≤ n) (c loc : Nodes n → ℕ)
    (hloc : ∀ j, (loc j : ℝ) / 4096 ≤ localRow n i s j)
    (hcost : (∑ j : Nodes n, (287 * c j * (scalarPotential c j + 5) +
        1024 * (65536 - 8 * loc j - scalarPotential c j) ^ 2)) ≤
      (1000 * n - 240 * 271) * 287 * 65536 ^ 2 / 1000) :
    RowOK n i s (fun j => (c j : ℝ) / 65536) :=
  rowOK_of_scalarRowCost hn c loc hloc hcost

example : scalarPotential (n := 0) (fun _ => 0) 0 = 0 ∧
    scalarRowCost (n := 0) (fun _ => 0) (fun _ => 0) = 4398046511104 ∧
    scalarRowCost (n := 0) (fun _ => 0) (fun _ => 8192) = 0 := by decide +kernel

-- All five roundings matter even on one node.
example : scalarPotential (n := 0) (fun _ => 11896) 0 = 64 ∧
    (64 + 4 : ℝ) < broad 0 * 11896 := by
  exact ⟨by decide +kernel, by norm_num [broad, tents]⟩

-- The two potentials have different fractional losses. The shortfalls are 64979 and 0.
example :
    let c : Nodes 1 → ℕ := fun j => if j = 0 then 65536 else 32768
    let loc : Nodes 1 → ℕ := fun j => if j = 0 then 0 else 9000
    scalarPotential c 0 = 557 ∧ scalarPotential c 1 = 556 ∧
      scalarRowCost c loc = 4339451372544 := by decide +kernel

namespace ScalarRowFixture

-- At (n,i,s) = (288,0,288), place a charge of 5·65536 on every fourth node from 96 to 288.
private def endpointSupport : Finset (Nodes 288) :=
  Finset.univ.filter fun j => 96 ≤ j.val ∧ j.val % 4 = 0

private def endpointCharge (j : Nodes 288) : ℕ := if j ∈ endpointSupport then 327680 else 0

-- For j > 0 the image 288+j lies outside the interval, giving weight 480·K(j).
-- The broad part gives a lower entry at scale 480·4096 = 1966080, also valid at j = 0.
private def endpointLocal (j : Nodes 288) : ℕ :=
  (tents.map fun t => t.2 * ((t.1 - j.val) * 1966080) / (1024 * t.1 ^ 2)).sum

private theorem endpointLocal_le (j : Nodes 288) :
    (endpointLocal j : ℝ) / 4096 ≤ localRow 288 0 288 j := by
  have h := (scalarPotential_bounds (fun k : Nodes 288 => if k = 0 then 1966080 else 0) j).1
  simp [scalarPotential, mul_ite, Nat.cast_ite, Nat.dist] at h
  have hentry : (endpointLocal j : ℝ) / 4096 ≤ 480 * broad j.val := by
    rw [endpointLocal, Nat.cast_list_sum, List.map_map]
    linarith only [h]
  apply hentry.trans
  by_cases hj : j.val = 0
  · simp [localRow, hj, depthAt, Nat.dist]
    norm_num [K, broad, tents]
  · simp [localRow, K, Nat.dist, hj]
    linarith only

private theorem endpoint_cost : scalarRowCost endpointCharge endpointLocal = 273641737736192 := by
  simp only [scalarRowCost, scalarPotential, endpointCharge, mul_ite, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]
  decide +kernel

example : RowOK 288 0 288 (fun j => (endpointCharge j : ℝ) / 65536) := by
  apply rowOK_of_scalarRowCost (by decide) endpointCharge endpointLocal endpointLocal_le
  rw [endpoint_cost]
  decide +kernel

end ScalarRowFixture

/-- info: 'ErdosSwarm.Erdos530Gap93.scalarPotential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.scalarPotential_bounds

/-- info: 'ErdosSwarm.Erdos530Gap93.rowOK_of_scalarRowCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.rowOK_of_scalarRowCost
