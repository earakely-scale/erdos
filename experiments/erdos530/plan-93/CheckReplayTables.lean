import ErdosSwarm

/-!
# Kernel checks for the shared 93/100 replay tables

The endpoint examples exercise both clipping directions, including a shift that
falls between the two physical endpoints. The recorded integer cost uses both
segments and the cut at 384.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap93.ReplayTables
open ErdosSwarm.Erdos530Gap94.GridSound (lane)

example (n i : ℕ) (segs : List (ℕ × ℕ)) :
    row n i segs = FastLookup.fastRow n i segs := row_eq n i segs

example : decoder = tableSpec := decoder_eq

example (n i : ℕ) (segs : List (ℕ × ℕ)) (cuts : List ℕ) :
    cost decoder n i (row n i segs) cuts =
      cost tableSpec n i (FastLookup.fastRow n i segs) cuts := cost_eq n i segs cuts

example : (lane heightWord 191, lane (centerWord 134) 191, centerWord 135,
    leftWord 326, rightWord 326) = (281139, 13, 0, 0, 0) := by decide +kernel

example : (lane (leftWord 0) 0, lane (rightWord 0) 382,
    lane (leftWord 0) 192, lane (rightWord 0) 192) = (4, 4, 2489, 2492) := by decide +kernel

example : lane (placedRow 288 100 (row 288 100 [(0, 36)])) 65 = 688 := by decide +kernel

example : lane (placedRow 768 0 (row 768 0 [(647, 649)])) 120 = 835 := by decide +kernel

example :
    let value := cost decoder 768 0 (row 768 0 [(0, 327), (442, 544)]) [384]
    value = 866492616785992 ∧ value ≤ limit 768 := by decide +kernel

/--
info: 'ErdosSwarm.Erdos530Gap93.ReplayTables.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms row_eq

/--
info: 'ErdosSwarm.Erdos530Gap93.ReplayTables.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms cost_eq

/--
info: 'ErdosSwarm.Erdos530Gap93.ReplayTables.decoder_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms decoder_eq
