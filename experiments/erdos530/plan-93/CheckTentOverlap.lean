import ErdosSwarm

/-!
# Erdős #530, 93/100 plan G1b′: the packed tent overlap before reciprocal division

Imports only the library root. Restates the exported lane equality, zero extension and uniform
bound for every `1 ≤ k ≤ 192`, every `n` (including `n = 0`) and all charges of at most
`5 * 65536` per lane. It then tests them on boundary impulses at both ends, on an interior row
attaining the bound for constant charges (and the row just outside the interior, which misses
it by one unit of tent mass), on exterior lanes, at `n = 0` and at `k = 1`. Each concrete lane
is computed twice: through the theorems and directly by the kernel. It pins the axioms.
-/

open Finset ErdosSwarm.Erdos530Gap94.GridCheck ErdosSwarm.Erdos530Gap94.GridSound
  ErdosSwarm.Erdos530Gap93.TentOverlap
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (tentTable)

-- The exact lane equality, as stated in the task.
example (k w n c : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) (hj : j ≤ n) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j =
      ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v :=
  lane_overlap w hk1 hk hc hcl hj

-- Zero extension past node `n`.
example (k w n c : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) (hj : n < j) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j = 0 :=
  lane_overlap_eq_zero w hk1 hk hc hcl hj

-- The uniform bound, on the sum and on every lane.
example (k n c : ℕ) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v ≤ 5 * 65536 * k ^ 2 :=
  overlap_sum_le hcl j

example (k w n c : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) (j : ℕ) :
    lane (dropLanes ((tentTable k w).1 * c) 191 &&& low (n + 1)) j ≤ 5 * 65536 * k ^ 2 :=
  lane_overlap_le w hk1 hk hc hcl j

-- Sharpness: constant charges attain the bound at every interior row.
example (k n c j : ℕ) (hk1 : 1 ≤ k) (hcl : ∀ v ≤ n, lane c v = 5 * 65536)
    (hj : k - 1 ≤ j) (hjn : j + k ≤ n + 1) :
    ∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v = 5 * 65536 * k ^ 2 :=
  overlap_sum_const hk1 hcl hj hjn

-- The kernel of `tentTable` is the tent `k - dist t 191`.
example (k w t : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 192) :
    lane (tentTable k w).1 t = k - Nat.dist t 191 :=
  lane_tentKernel w hk1 hk t

-- ## Boundary impulses

-- A unit charge at node `0` of `n = 5`, tent `k = 3`: lanes `3, 2, 1, 0` at `j = 0, 1, 2, 3`.
theorem impulse0_lt : (1 : ℕ) < 2 ^ (96 * (5 + 1)) := by norm_num
theorem impulse0_le : ∀ v ≤ 5, lane 1 v ≤ 5 * 65536 := fun v _ =>
  le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (by norm_num))

example : lane (dropLanes ((tentTable 3 7).1 * 1) 191 &&& low 6) 0 = 3 := by
  rw [lane_overlap 7 (by norm_num) (by norm_num) impulse0_lt impulse0_le (by norm_num)]
  decide +kernel
example : lane (dropLanes ((tentTable 3 7).1 * 1) 191 &&& low 6) 2 = 1 := by
  rw [lane_overlap 7 (by norm_num) (by norm_num) impulse0_lt impulse0_le (by norm_num)]
  decide +kernel
example : lane (dropLanes ((tentTable 3 7).1 * 1) 191 &&& low 6) 3 = 0 := by
  rw [lane_overlap 7 (by norm_num) (by norm_num) impulse0_lt impulse0_le (by norm_num)]
  decide +kernel
example : (List.range 7).map (lane (dropLanes ((tentTable 3 7).1 * 1) 191 &&& low 6)) =
    [3, 2, 1, 0, 0, 0, 0] := by decide +kernel

-- A unit charge at the last node `n = 5`, tent `k = 3`: lanes `1, 2, 3` at `j = 3, 4, 5`,
-- and lane `6` (exterior) vanishes although the full tent would reach it.
theorem impulse5_lt : place 1 5 < 2 ^ (96 * (5 + 1)) := by decide +kernel
theorem impulse5_le : ∀ v ≤ 5, lane (place 1 5) v ≤ 5 * 65536 := fun v _ => by
  rw [lane_place]; split_ifs
  · exact le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (by norm_num))
  · norm_num

example : lane (dropLanes ((tentTable 3 7).1 * place 1 5) 191 &&& low 6) 5 = 3 := by
  rw [lane_overlap 7 (by norm_num) (by norm_num) impulse5_lt impulse5_le (by norm_num)]
  decide +kernel
example : lane (dropLanes ((tentTable 3 7).1 * place 1 5) 191 &&& low 6) 6 = 0 :=
  lane_overlap_eq_zero 7 (by norm_num) (by norm_num) impulse5_lt impulse5_le (by norm_num)
example : (List.range 8).map (lane (dropLanes ((tentTable 3 7).1 * place 1 5) 191 &&& low 6)) =
    [0, 0, 0, 1, 2, 3, 0, 0] := by decide +kernel

-- ## Constant charges at the largest tent

/-- Constant charges `5 * 65536` on the `401` nodes of `n = 400`. -/
def full : ℕ := 5 * 65536 * ones (400 + 1)

theorem full_mul : full < 2 ^ (96 * (400 + 1)) ∧
    ∀ v, lane full v = 5 * 65536 * lane (ones (400 + 1)) v :=
  lane_mul_const (5 * 65536) (ones_lt (400 + 1)) fun k hk => by
    rw [lane_ones, if_pos hk]; norm_num

theorem full_lane (v : ℕ) (hv : v ≤ 400) : lane full v = 5 * 65536 := by
  rw [full_mul.2, lane_ones, if_pos (by omega), mul_one]

theorem full_lt : full < 2 ^ (96 * (400 + 1)) := full_mul.1

theorem full_le : ∀ v ≤ 400, lane full v ≤ 5 * 65536 := fun v hv => (full_lane v hv).le

-- Interior row `j = 200` of the widest tent `k = 192` attains `5 * 65536 * 192 ^ 2`.
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 200 =
    5 * 65536 * 192 ^ 2 := by
  rw [lane_overlap 163 (by norm_num) (by norm_num) full_lt full_le (by norm_num)]
  exact overlap_sum_const (by norm_num) full_lane (by norm_num) (by norm_num)
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 200 =
    12079595520 := by decide +kernel

-- The interior ends at `j = 191` and `j = 209` (`j + k = n + 1`); both attain the bound.
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 191 =
    5 * 65536 * 192 ^ 2 := by
  rw [lane_overlap 163 (by norm_num) (by norm_num) full_lt full_le (by norm_num)]
  exact overlap_sum_const (by norm_num) full_lane (by norm_num) (by norm_num)
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 209 =
    5 * 65536 * 192 ^ 2 := by
  rw [lane_overlap 163 (by norm_num) (by norm_num) full_lt full_le (by norm_num)]
  exact overlap_sum_const (by norm_num) full_lane (by norm_num) (by norm_num)

-- One row outside, `j = 190`, the tent loses its weight-1 end: `5 * 65536 * (192 ^ 2 - 1)`.
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 190 =
    5 * 65536 * (192 ^ 2 - 1) := by decide +kernel

-- Every lane of this overlap is at most the bound, and the exterior lane `401` vanishes.
example (j : ℕ) : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) j ≤
    5 * 65536 * 192 ^ 2 :=
  lane_overlap_le 163 (by norm_num) (by norm_num) full_lt full_le j
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 401 = 0 :=
  lane_overlap_eq_zero 163 (by norm_num) (by norm_num) full_lt full_le (by norm_num)
example : lane (dropLanes ((tentTable 192 163).1 * full) 191 &&& low 401) 401 = 0 := by
  decide +kernel

-- ## `n = 0` and `k = 1`

-- One node carrying `5 * 65536`: lane `0` is `192 * 5 * 65536`, lane `1` vanishes.
example : lane (dropLanes ((tentTable 192 163).1 * (5 * 65536)) 191 &&& low 1) 0 =
    192 * (5 * 65536) := by
  rw [lane_overlap 163 (by norm_num) (by norm_num) (by norm_num)
    (fun v hv => by rw [show v = 0 by omega]; decide) (by norm_num)]
  decide
example : lane (dropLanes ((tentTable 192 163).1 * (5 * 65536)) 191 &&& low 1) 1 = 0 :=
  lane_overlap_eq_zero 163 (by norm_num) (by norm_num) (by norm_num)
    (fun v hv => by rw [show v = 0 by omega]; decide) (by norm_num)
example : lane (dropLanes ((tentTable 192 163).1 * (5 * 65536)) 191 &&& low 1) 0 =
    62914560 := by decide +kernel

-- `k = 1` copies the charges: the tent is the single lane `191`.
example : (List.range 7).map (lane (dropLanes ((tentTable 1 7).1 * (place 9 2 + place 4 5))
    191 &&& low 6)) = [0, 0, 9, 0, 0, 4, 0] := by decide +kernel

-- ## Axioms

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.lane_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_overlap

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.lane_overlap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_overlap_eq_zero

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.lane_overlap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_overlap_le

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.overlap_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overlap_sum_le

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.overlap_sum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overlap_sum_const

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.overlap_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overlap_lt

/--
info: 'ErdosSwarm.Erdos530Gap93.TentOverlap.lane_tentKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_tentKernel
