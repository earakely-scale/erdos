import ErdosSwarm

/-!
# Erdős #530, 93/100 plan G1b′: the final bit-plane products equal the scalar charge cost

Imports only the library root. Restates the exported universal theorem with only its size
bounds (`n ≤ 1536`; `broad` and `loc` in `n + 1` lanes; lanes `c_j ≤ 5 * 65536`,
`broad_j ≤ 235840`, `loc_j ≤ 2^20 - 1`), the lane formula of `short`, and the `integerCost`
form. It then evaluates a three-lane instance (`n = 2`), once directly in the kernel and once
through the theorem:

* lane 0: charge `300000 > 2^18`, a positive deficit `65536 - 8 * 500 - 1000 = 60536`;
* lane 1: charge `7`, the local term `8 * (2^20 - 1)` alone already saturates the deficit to `0`;
* lane 2: the maximum charge `5 * 65536`, with `8 * 1000 + 57536 = 65536`, a deficit of exactly `0`.

Adjacent lanes differ in every input. It pins the axioms.
-/

open Finset ErdosSwarm.Erdos530Gap428.Packed ErdosSwarm.Erdos530Gap94.GridCheck
  ErdosSwarm.Erdos530Gap94.GridSound ErdosSwarm.Erdos530Gap93.FinalCost
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (Tables window integerCost)

-- The universal theorem, as stated in the task.
example (n c broad loc : ℕ) (hn : n ≤ 1536)
    (hb : broad < 2 ^ (96 * (n + 1))) (hl : loc < 2 ^ (96 * (n + 1)))
    (hcl : ∀ j, lane c j ≤ 5 * 65536) (hbl : ∀ j, lane broad j ≤ 235840)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) :
    (287 * products (ones (n + 1)) c (broad + 5 * ones (n + 1)) (2 ^ 20 - 1) 19 +
        1024 * products (ones (n + 1))
          (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1))
          (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1))
          (2 ^ 17 - 1) 17) % (2 ^ 96 - 1) =
      ∑ j ∈ range (n + 1),
        (287 * lane c j * (lane broad j + 5) + 1024 * (65536 - 8 * lane loc j - lane broad j) ^ 2) :=
  final_cost_eq hn hb hl hcl hbl hll

-- The deficit `short`, lane by lane (zero past node `n`).
example (n broad loc : ℕ) (hb : broad < 2 ^ (96 * (n + 1))) (hl : loc < 2 ^ (96 * (n + 1)))
    (hbl : ∀ j, lane broad j ≤ 235840) (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) (j : ℕ) :
    lane (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1)) j =
      if j < n + 1 then 65536 - 8 * lane loc j - lane broad j else 0 :=
  lane_short hb hl hbl hll j

-- `integerCost` past its guard, for any tables.
example (n c loc mask : ℕ) (tb : Tables) (hn : n ≤ 1536)
    (hguard : allGE (ones (n + 1)) (5 * unit * ones (n + 1)) c = true)
    (hb : tb.finalTents.foldl (fun acc t => acc + window mask (ones (n + 1)) c t) 0 <
      2 ^ (96 * (n + 1)))
    (hbl : ∀ j, lane (tb.finalTents.foldl (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j
      ≤ 235840)
    (hl : loc < 2 ^ (96 * (n + 1))) (hcl : ∀ j, lane c j ≤ 5 * 65536)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) :
    integerCost tb mask (ones (n + 1)) (8 * loc) c =
      ∑ j ∈ range (n + 1),
        (287 * lane c j * (lane (tb.finalTents.foldl
            (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j + 5) +
          1024 * (65536 - 8 * lane loc j - lane (tb.finalTents.foldl
            (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j) ^ 2) :=
  integerCost_eq tb hn hguard hb hbl hl hcl hll

-- ## A three-lane instance

theorem lanes_le {N x B : ℕ} (hx : x < 2 ^ (96 * N)) (h : ∀ j < N, lane x j ≤ B) :
    ∀ j, lane x j ≤ B := fun j => by
  by_cases hj : j < N
  · exact h j hj
  · rw [lane_eq_zero hx (by omega)]; exact Nat.zero_le _

abbrev cX : ℕ := 300000 + 7 * 2 ^ 96 + 327680 * 2 ^ 192
abbrev broadX : ℕ := 1000 + 235840 * 2 ^ 96 + 57536 * 2 ^ 192
abbrev locX : ℕ := 500 + (2 ^ 20 - 1) * 2 ^ 96 + 1000 * 2 ^ 192

theorem cX_lt : cX < 2 ^ (96 * (2 + 1)) := by decide +kernel
theorem broadX_lt : broadX < 2 ^ (96 * (2 + 1)) := by decide +kernel
theorem locX_lt : locX < 2 ^ (96 * (2 + 1)) := by decide +kernel
theorem cX_le : ∀ j, lane cX j ≤ 5 * 65536 := lanes_le cX_lt (by decide +kernel)
theorem broadX_le : ∀ j, lane broadX j ≤ 235840 := lanes_le broadX_lt (by decide +kernel)
theorem locX_le : ∀ j, lane locX j ≤ 2 ^ 20 - 1 := lanes_le locX_lt (by decide +kernel)

-- The lanes are the advertised ones; the charge in lane 0 exceeds `2^18`.
example : (List.range 4).map (lane cX) = [300000, 7, 327680, 0] := by decide +kernel
example : (List.range 4).map (lane broadX) = [1000, 235840, 57536, 0] := by decide +kernel
example : (List.range 4).map (lane locX) = [500, 2 ^ 20 - 1, 1000, 0] := by decide +kernel
example : 2 ^ 18 < lane cX 0 := by decide +kernel

/-- The packed deficit of the instance. -/
abbrev shortX : ℕ :=
  positiveDiff (ones 3) (unit * ones 3) (broadX + 8 * locX) (2 ^ 17 - 1)

-- Deficits `60536` (positive), `0` (saturated by the local term) and `0` (exact): directly…
example : (List.range 4).map (lane shortX) = [60536, 0, 0, 0] := by decide +kernel
-- …and through `lane_short`.
example : lane shortX 0 = 60536 := by
  rw [lane_short (n := 2) broadX_lt locX_lt broadX_le locX_le]; decide +kernel
example : lane shortX 1 = 0 := by
  rw [lane_short (n := 2) broadX_lt locX_lt broadX_le locX_le]; decide +kernel
example : lane shortX 2 = 0 := by
  rw [lane_short (n := 2) broadX_lt locX_lt broadX_le locX_le]; decide +kernel
example : lane shortX 3 = 0 := by
  rw [lane_short (n := 2) broadX_lt locX_lt broadX_le locX_le]; decide +kernel

/-- The residue `integerCost` forms from the instance. -/
abbrev costX : ℕ :=
  (287 * products (ones 3) cX (broadX + 5 * ones 3) (2 ^ 20 - 1) 19 +
    1024 * products (ones 3) shortX shortX (2 ^ 17 - 1) 17) % (2 ^ 96 - 1)

-- `287·300000·1005 + 1024·60536² + 287·7·235845 + 287·327680·57541`, directly in the kernel…
example : costX = 9250957194269 := by decide +kernel
example : costX = 287 * 300000 * 1005 + 1024 * 60536 ^ 2 + 287 * 7 * 235845 + 287 * 327680 * 57541 := by
  decide +kernel
-- …and through the theorem.
example : costX = 9250957194269 := by
  rw [costX, shortX, final_cost_eq (n := 2) (by norm_num) broadX_lt locX_lt cX_le broadX_le locX_le]
  decide +kernel

-- A wrong value is rejected: dropping the saturated lane-1 product changes the sum.
example : costX ≠ 9250957194269 - 287 * 7 * 235845 := by decide +kernel

-- ## Axioms

/--
info: 'ErdosSwarm.Erdos530Gap93.FinalCost.final_cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_cost_eq

/--
info: 'ErdosSwarm.Erdos530Gap93.FinalCost.lane_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_short

/--
info: 'ErdosSwarm.Erdos530Gap93.FinalCost.integerCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms integerCost_eq
