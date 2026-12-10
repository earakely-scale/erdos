import ErdosSwarm

/-!
# Charge and shoulder checks for the 93/100 grid

The examples use the public decoder with arbitrary tables. A concrete packed
vector checks the endpoints, the overlapping region, and adjacent untouched lanes.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap94.GridCheck (unit low ones place)
open ErdosSwarm.Erdos530Gap94.GridSound (lane)

example (tb : Tables) (n loc8 : ℕ) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) loc8 []
    c < 2 ^ (96 * (n + 1)) ∧ ∀ j, lane c j < 2 ^ 39 :=
  small_decode tb n _ loc8 [] (by simp)

-- At n = 384 the smallest fitting cut touches the two endpoints of the row.
example (tb : Tables) (loc8 : ℕ) (j : Nodes 384) :
    (lane (decode tb (low 385) (ones 385) loc8 [192]) j.val : ℝ) / 65536 = 1 := by
  apply normalized_charge_at_cut (cut := 192)
  · simp
  · simp
  · have hj := j.isLt
    simp only [Nat.dist]
    omega

-- The two intervals intersect. Resetting the first cut again preserves their union.
example :
    let c := place 7 191 + place 9 769
    let v := [384, 576, 384].foldl resetCut c
    [191, 192, 384, 480, 576, 768, 769].map (lane v) =
      [7, 65536, 65536, 65536, 65536, 65536, 9] := by
  decide +kernel

-- Both prescribed shoulders of the (1536, 768) center use the same decoded vector.
example (tb : Tables) (loc8 : ℕ) :
    let c := decode tb (low 1537) (ones 1537) loc8 [1152, 384]
    let z := fun j : Nodes 1536 => (lane c j.val : ℝ) / unit
    Shoulder 768 1152 z ∧ Shoulder 768 384 z := by
  constructor <;> apply shoulder_decode
  all_goals decide

-- The five-unit bound holds for an arbitrary node index, including exterior lanes.
example (tb : Tables) {n : ℕ} (hn : n ≤ 1536) (loc8 : ℕ) (cuts : List ℕ)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) loc8 cuts
    integerCost tb (low (n + 1)) (ones (n + 1)) loc8 c ≤ limit n →
      ∀ j, lane c j ≤ 5 * 65536 :=
  fun h => decode_charges_le_of_integerCost hn tb _ loc8 cuts hcuts h

-- A one-node row whose charge is one above the cap takes the failing branch.
example (tb : Tables) : integerCost tb (low 1) (ones 1) 0 (5 * unit + 1) = 2 ^ 200 := by
  rw [integerCost, if_neg (by decide +kernel)]

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_resetCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_resetCut

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_foldl_resetCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lane_foldl_resetCut

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.small_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms small_decode

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.normalized_charge_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalized_charge_at_cut

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.shoulder_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shoulder_decode

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.charges_le_of_integerCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charges_le_of_integerCost

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.decode_charges_le_of_integerCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decode_charges_le_of_integerCost
