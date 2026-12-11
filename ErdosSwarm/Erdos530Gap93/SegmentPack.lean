import ErdosSwarm.Erdos530Gap93.SegmentRow
import ErdosSwarm.Erdos530Gap93.CombinedDecoder
import ErdosSwarm.Erdos530Gap93.CostSound
import ErdosSwarm.Erdos530Gap94.GridSound

/-!
# The reference packed local row of the 93/100 certificate, and the node read by `cost`

A computable reference for the local-row input of `CombinedDecoder.cost` (Erdős #530, plan
G1b′). For a center `i`, a length `n` and a list `segs` of inclusive shift segments,
`packedRow n i segs` packs the scalar entries of `SegmentRow.entry` into `383` lanes of
`96` bits: source lane `k` holds `entry n i segs (i + k - 191)` when `191 ≤ i + k`, and
`0` for the negative nodes.

`cost` places that row at the center and masks it to the host,
`(if i ≥ 191 then place row (i-191) else dropLanes row (191-i)) &&& low (n+1)` (`placed`,
the same expression as the `loc` of `cost`).

* `lane_placed`: lane `j` of the placed reference row is `entry n i segs j` for `j ≤ n`
  and `0` after. Nodes at distance `≥ 192` from the center are not in the window; there
  the height and the entry vanish (`height_eq_zero`, `entry_eq_zero`).
* `lane_placed_le`, `small_placed`: every lane is at most `2^20 - 1`, since
  `entry ≤ 2 · height 0 = 562278`.
* `lane_placed_le_localRow`: for every shift `s` of a listed segment and every node `j`,
  `lane / 4096 ≤ localRow n i s j` (from `SegmentRow.entry_le_localRow`).

* `placed_eq_placedRow`, `rowOK_and_shoulders_of_cost_packedRow`: `placed` is
  `CombinedDecoder.placedRow`, so the reference row discharges the bit and local-row
  hypotheses of the packed-cost soundness theorem `rowOK_and_shoulders_of_cost` for every
  shift of a listed segment.

A future table lookup that reproduces `packedRow` lane by lane inherits these facts.
-/

namespace ErdosSwarm.Erdos530Gap93.SegmentPack

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones place dropLanes)
open ErdosSwarm.Erdos530Gap94.GridSound (lane pack96 lane_pack lane_and lane_low lane_place
  lane_drop lane_lt Small)

/- ## Far nodes -/

/-- No tent reaches distance `192`: the height vanishes there. -/
theorem height_eq_zero {r : ℕ} (hr : 192 ≤ r) : height r = 0 := by
  have h1 : (42 : ℕ) - r = 0 := by omega
  have h2 : (108 : ℕ) - r = 0 := by omega
  have h3 : (132 : ℕ) - r = 0 := by omega
  have h4 : (156 : ℕ) - r = 0 := by omega
  have h5 : (192 : ℕ) - r = 0 := by omega
  simp [height, payCap, tents, h1, h2, h3, h4, h5, show r ≠ 0 by omega]

theorem entry_eq_zero {n i j : ℕ} (segs : List (ℕ × ℕ)) (hr : 192 ≤ Nat.dist j i) :
    entry n i segs j = 0 := by
  have := entry_le_two_height n i segs j
  rw [height_eq_zero hr] at this
  omega

/- ## The 20-bit bound -/

theorem payCap_le_zero (r : ℕ) : payCap r ≤ payCap 0 := by
  unfold payCap
  apply Nat.floor_le_floor
  simp only [tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  gcongr <;> omega

theorem height_le_zero (r : ℕ) : height r ≤ height 0 := by
  have := payCap_le_zero r
  unfold height
  split_ifs <;> omega

theorem height_zero : height 0 = 281139 := by decide +kernel

theorem entry_le (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) : entry n i segs j ≤ 562278 := by
  have h1 := entry_le_two_height n i segs j
  have h2 := height_le_zero (Nat.dist j i)
  rw [height_zero] at h2
  omega

/- ## The placement inside `cost` -/

/-- The placement of a packed row used by `CombinedDecoder.cost`. -/
def placed (n i row : ℕ) : ℕ :=
  (if i ≥ 191 then place row (i - 191) else dropLanes row (191 - i)) &&& low (n + 1)

/- ## The reference packing -/

/-- Source lane `k` of the reference row: node `i + k - 191`, or `0` for a negative node. -/
def sourceLane (n i : ℕ) (segs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if 191 ≤ i + k then entry n i segs (i + k - 191) else 0

/-- The reference packed local row: `383` lanes centered at lane `191`. -/
def packedRow (n i : ℕ) (segs : List (ℕ × ℕ)) : ℕ := pack96 (sourceLane n i segs) 383

theorem sourceLane_le (n i : ℕ) (segs : List (ℕ × ℕ)) (k : ℕ) : sourceLane n i segs k ≤ 562278 := by
  unfold sourceLane
  split_ifs
  · exact entry_le n i segs _
  · exact Nat.zero_le _

theorem packedRow_lt (n i : ℕ) (segs : List (ℕ × ℕ)) : packedRow n i segs < 2 ^ (96 * 383) :=
  (lane_pack fun k _ => (sourceLane_le n i segs k).trans_lt (by norm_num)).1

theorem lane_packedRow (n i : ℕ) (segs : List (ℕ × ℕ)) (k : ℕ) :
    lane (packedRow n i segs) k = if k < 383 then sourceLane n i segs k else 0 :=
  (lane_pack fun k _ => (sourceLane_le n i segs k).trans_lt (by norm_num)).2 k

/-- Lane `k` of the reference row read at node `j`, when `j + 191 = i + k`. -/
private theorem lane_packedRow_at {n i j k : ℕ} (segs : List (ℕ × ℕ)) (hk : j + 191 = i + k) :
    lane (packedRow n i segs) k = entry n i segs j := by
  rw [lane_packedRow]
  split_ifs with h
  · rw [sourceLane, if_pos (by omega), show i + k - 191 = j by omega]
  · rw [entry_eq_zero segs (by unfold Nat.dist; omega)]

/-- Before the host mask, the centered reference row holds `entry n i segs j` at every node,
including the nodes at distance `≥ 192` outside the window, where both sides vanish. -/
theorem lane_centered (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    lane (if i ≥ 191 then place (packedRow n i segs) (i - 191)
      else dropLanes (packedRow n i segs) (191 - i)) j = entry n i segs j := by
  by_cases hi : i ≥ 191
  · rw [if_pos hi, lane_place]
    by_cases hij : i - 191 ≤ j
    · rw [if_pos hij, lane_packedRow_at (j := j) segs (by omega)]
    · rw [if_neg hij, entry_eq_zero segs (by unfold Nat.dist; omega)]
  · rw [if_neg hi, lane_drop, lane_packedRow_at (j := j) segs (by omega)]

/-- The lane identity: the placed reference row holds `entry n i segs j` at every node
`j ≤ n` of the host, and `0` after it. -/
theorem lane_placed (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    lane (placed n i (packedRow n i segs)) j = if j ≤ n then entry n i segs j else 0 := by
  rw [placed, lane_and, lane_low, lane_centered]
  by_cases hj : j ≤ n
  · rw [if_pos (by omega), if_pos hj, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ((entry_le n i segs j).trans_lt (by norm_num))]
  · rw [if_neg (by omega), if_neg hj, Nat.and_zero]

/-- Every lane of the placed reference row is a 20-bit number. -/
theorem lane_placed_le (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    lane (placed n i (packedRow n i segs)) j ≤ 2 ^ 20 - 1 := by
  rw [lane_placed]
  split_ifs
  · exact (entry_le n i segs j).trans (by norm_num)
  · exact Nat.zero_le _

theorem placed_lt (n i row : ℕ) : placed n i row < 2 ^ (96 * (n + 1)) := by
  unfold placed
  refine lt_of_le_of_lt Nat.and_le_right ?_
  rw [ErdosSwarm.Erdos530Gap94.GridSound.low_eq]
  exact Nat.sub_lt (Nat.two_pow_pos _) one_pos

/-- The placed reference row is a packed vector of `n + 1` lanes of `20` bits. -/
theorem small_placed (n i : ℕ) (segs : List (ℕ × ℕ)) :
    Small n 20 (placed n i (packedRow n i segs)) :=
  ⟨placed_lt n i _, fun j => (lane_placed_le n i segs j).trans_lt (by norm_num)⟩

/-- The shift specialization: for every image center `s` in a listed segment, each lane of
the placed reference row, in units `1/4096`, is a lower bound on the real local row. -/
theorem lane_placed_le_localRow {n i s : ℕ} {segs : List (ℕ × ℕ)} {a b : ℕ}
    (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b) (j : Nodes n) :
    (lane (placed n i (packedRow n i segs)) j.val : ℝ) / 4096 ≤ localRow n i s j := by
  rw [lane_placed, if_pos (Nat.lt_succ_iff.1 j.isLt)]
  exact entry_le_localRow j hmem has hsb

/-- The same bound with the segment left existential. -/
theorem lane_placed_le_localRow' {n i s : ℕ} {segs : List (ℕ × ℕ)}
    (hs : ∃ ab ∈ segs, ab.1 ≤ s ∧ s ≤ ab.2) (j : Nodes n) :
    (lane (placed n i (packedRow n i segs)) j.val : ℝ) / 4096 ≤ localRow n i s j := by
  obtain ⟨⟨a, b⟩, hmem, has, hsb⟩ := hs
  exact lane_placed_le_localRow hmem has hsb j

/- ## The packed-cost soundness theorem on the reference row -/

/-- `placed` is the local row `CombinedDecoder.placedRow` of the packed-cost soundness theorem. -/
theorem placed_eq_placedRow (n i row : ℕ) : placed n i row = CombinedDecoder.placedRow n i row :=
  rfl

open CombinedDecoder in
/-- A passing cost of the reference row gives the real row inequality, and the shoulders at the
cuts, for every shift `s` of a listed segment: the reference row supplies the `20`-bit and
local-row hypotheses of `rowOK_and_shoulders_of_cost`. -/
theorem rowOK_and_shoulders_of_cost_packedRow {n i s a b : ℕ} {segs : List (ℕ × ℕ)}
    (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b) (tb : Tables) (cuts : List ℕ)
    (ht : tb.finalTents = tableSpec.finalTents) (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : cost tb n i (packedRow n i segs) cuts ≤ limit n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i (packedRow n i segs)) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z :=
  rowOK_and_shoulders_of_cost tb cuts ht hn₀ hn₁
    (fun j => (lane_placed_le n i segs j.val).trans_lt (by norm_num))
    (fun j => lane_placed_le_localRow hmem has hsb j) hcuts hcost

end ErdosSwarm.Erdos530Gap93.SegmentPack
