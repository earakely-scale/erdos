import ErdosSwarm

/-!
# Individual tent floors and the five-window fold for Erdős #530

The examples use the decoder's actual fold, a full tent at the shortest row that
contains it, and two adjacent charges with different rounding losses across the
five tents.
-/

open Finset ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones place)
open ErdosSwarm.Erdos530Gap94.GridSound (lane lane_eq_zero)

example {n c k w : ℕ} (ht : (k, w) ∈ (146, 737) :: tents)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536)
    {j : ℕ} (hj : j ≤ n) :
    lane (window (low (n + 1)) (ones (n + 1)) c (tentTable k w)) j =
      w * (∑ v ∈ range (n + 1), (k - Nat.dist j v) * lane c v) / (1024 * k ^ 2) := by
  rw [lane_window ht hc hcl, if_pos hj]

example {n c k w : ℕ} (ht : (k, w) ∈ (146, 737) :: tents)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536)
    {j : ℕ} (hj : n < j) :
    lane (window (low (n + 1)) (ones (n + 1)) c (tentTable k w)) j = 0 := by
  rw [lane_window ht hc hcl, if_neg (by omega)]

example {n c : ℕ} (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ v ≤ n, lane c v ≤ 5 * 65536) :
    let p := tableSpec.finalTents.foldl
      (fun acc t => acc + window (low (n + 1)) (ones (n + 1)) c t) 0
    (∀ j : Nodes n, lane p j.val = scalarPotential (fun v : Nodes n => lane c v.val) j) ∧
      (∀ j, lane p j ≤ 235840) ∧ ∀ j > n, lane p j = 0 :=
  ⟨lane_finalWindows hc hcl, lane_finalWindows_le hc hcl,
    fun _ hj => lane_eq_zero (finalWindows_lt hc hcl) (by omega)⟩

-- A single charge at the endpoint tests every window, including the trial tent.
example : (((146, 737) :: tents).map fun (k, w) =>
    lane (window (low 1) (ones 1) 327680 (tentTable k w)) 0) =
      [1615, 411, 293, 215, 681, 271] := by decide +kernel

example : (lane (finalWindows 0 327680) 0, lane (finalWindows 0 327680) 1) =
    (1871, 0) := by decide +kernel

-- Every width fits at node 191. One step either way clips the widest tent.
example :
    let p := finalWindows 382 (327680 * ones 383)
    (lane p 190, lane p 191, lane p 192) = (235838, 235840, 235838) := by decide +kernel

-- Adjacent charges 65536 and 131072 produce different digits. Flooring only
-- after adding the rational potentials gives 1115 and 1119.
example :
    let p := finalWindows 1 (65536 + place 131072 1)
    (lane p 0, lane p 1) = (1112, 1117) := by decide +kernel

example : ⌊broad 0 * 65536 + broad 1 * 131072⌋₊ = 1115 ∧
    ⌊broad 1 * 65536 + broad 0 * 131072⌋₊ = 1119 := by
  norm_num [broad, tents]

/-- info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_window

/-- info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.finalWindows_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.CombinedDecoder.finalWindows_lt

/-- info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_finalWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_finalWindows

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_finalWindows_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.CombinedDecoder.lane_finalWindows_le
