import ErdosSwarm.Erdos530Gap94.PositiveDiff

/-!
# Packed local rows for the 93/100 certificate for Erdős #530

The fast lookup in `experiments/erdos530/plan-93/sample_lookup.py` stores the two
endpoint payment rows of each shift segment. A full lane of its mask selects the larger
endpoint payment. The union of the masks distinguishes a covered lane with payment zero
from an uncovered lane, where the certificate uses twice the kernel height.
-/

namespace ErdosSwarm.Erdos530Gap93.LookupAssembly

open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq)
open ErdosSwarm.Erdos530Gap428.Packed (digit digit_ev ev ev_sub)
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones positiveDiff)
open ErdosSwarm.Erdos530Gap94.GridSound
  (lane lane_add lane_and lane_eq_zero lane_low lane_low_sub lane_lt lane_mul_const lane_or
   lane_positiveDiff lane_xor ev_lane low_eq Small small_positiveDiff)

/-- Full 96-bit lanes on the half-open interval from `lo` to `hi`. -/
def laneMask (lo hi : ℕ) : ℕ :=
  (1 <<< (96 * hi)) - (1 <<< (96 * lo))

/-- Lanes whose offset translates the inclusive shift segment into contact with the host. -/
def segMask (n a b : ℕ) : ℕ :=
  laneMask (191 - b) (min 383 (n + 192 - a))

/-- A packed maximum, with 21 bits available to the guarded difference. -/
def laneMax (one x y : ℕ) : ℕ := y + positiveDiff one x y (2 ^ 21 - 1)

private def cover (rows : List (ℕ × ℕ × ℕ)) : ℕ :=
  rows.foldl (fun acc s => acc ||| s.2.2) 0

private def worst (one : ℕ) (rows : List (ℕ × ℕ × ℕ)) : ℕ :=
  rows.foldl (fun acc s => laneMax one acc (laneMax one s.1 s.2.1 &&& s.2.2)) 0

/-- Assemble a source row from packed heights, center payments and triples of left endpoint
payments, right endpoint payments and a segment mask. -/
def assemble (one krow crow : ℕ) (rows : List (ℕ × ℕ × ℕ)) : ℕ :=
  forceN (cover rows) fun covered =>
  forceN (worst one rows) fun w =>
  forceN (2 * krow) fun k2 =>
  forceN (positiveDiff one (krow + crow) w (2 ^ 21 - 1)) fun y =>
  forceN (y - positiveDiff one y k2 (2 ^ 21 - 1)) fun loc =>
    (loc &&& covered) ||| (k2 &&& (low 383 ^^^ covered))

/-- The scalar opponent of one masked pair. A covered zero payment gives `some 0`. -/
def maskedOpponent (j : ℕ) (s : ℕ × ℕ × ℕ) : Option ℕ :=
  if lane s.2.2 j = 0 then none else some (max (lane s.1 j) (lane s.2.1 j))

theorem lane_laneMask (lo hi j : ℕ) :
    lane (laneMask lo hi) j = if lo ≤ j ∧ j < hi then 2 ^ 96 - 1 else 0 := by
  have hmask : laneMask lo hi = low hi - low lo := by
    simp only [laneMask, Nat.one_shiftLeft, low_eq]
    have h₁ : 1 ≤ 2 ^ (96 * lo) := Nat.one_le_two_pow
    have h₂ : 1 ≤ 2 ^ (96 * hi) := Nat.one_le_two_pow
    omega
  rw [hmask]
  by_cases h : lo ≤ hi
  · exact lane_low_sub h j
  · have hp : (2 : ℕ) ^ (96 * hi) ≤ 2 ^ (96 * lo) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [low_eq, low_eq, Nat.sub_eq_zero_of_le (by omega), if_neg (by omega)]
    simp [lane, digit]

/-- The physical mask, including both endpoints and the cutoff at source lane 383. -/
theorem lane_segMask (n a b j : ℕ) :
    lane (segMask n a b) j =
      if j < 383 ∧ 191 ≤ b + j ∧ a + j ≤ n + 191 then 2 ^ 96 - 1 else 0 := by
  have h : (191 - b ≤ j ∧ j < min 383 (n + 192 - a)) ↔
      j < 383 ∧ 191 ≤ b + j ∧ a + j ≤ n + 191 := by omega
  simp only [segMask, lane_laneMask, h]

private theorem widen {n a b x : ℕ} (hx : Small n a x) (hab : a ≤ b) : Small n b x :=
  ⟨hx.1, fun j => (hx.2 j).trans_le (Nat.pow_le_pow_right (by decide) hab)⟩

private theorem lane_diff {x y : ℕ} (hx : Small 382 21 x) (hy : Small 382 21 y) (j : ℕ) :
    lane (positiveDiff (ones 383) x y (2 ^ 21 - 1)) j = lane x j - lane y j := by
  rw [lane_positiveDiff hx.1 hy.1 (fun k _ => (hx.2 k).trans (by decide))
    (fun k _ => (hy.2 k).trans (by decide)) (by decide)
    (fun k _ => (Nat.sub_le _ _).trans_lt (hx.2 k))]
  split_ifs with hj
  · rfl
  · rw [lane_eq_zero hx.1 (by omega), Nat.zero_sub]

private theorem max_spec {x y : ℕ} (hx : Small 382 20 x) (hy : Small 382 20 y) :
    Small 382 20 (laneMax (ones 383) x y) ∧
      ∀ j, lane (laneMax (ones 383) x y) j = max (lane x j) (lane y j) := by
  have hd := small_positiveDiff (n := 382) (b := 21) (by decide) x y
  obtain ⟨hlen, hadd⟩ := lane_add hy.1 hd.1 fun k _ => by
    have := hy.2 k
    have := hd.2 k
    omega
  have hm (j : ℕ) : lane (laneMax (ones 383) x y) j = max (lane x j) (lane y j) := by
    rw [laneMax, hadd, lane_diff (widen hx (by decide)) (widen hy (by decide))]
    omega
  exact ⟨⟨hlen, fun j => (hm j) ▸ max_lt (hx.2 j) (hy.2 j)⟩, hm⟩

/-- The packed maximum preserves the larger endpoint in each lane, including the zero padding. -/
theorem lane_laneMax {x y : ℕ} (hx : Small 382 20 x) (hy : Small 382 20 y) (j : ℕ) :
    lane (laneMax (ones 383) x y) j = max (lane x j) (lane y j) :=
  (max_spec hx hy).2 j

private theorem lane_clip {x y : ℕ} (hx : Small 382 21 x) (hy : Small 382 21 y) (j : ℕ) :
    lane (x - positiveDiff (ones 383) x y (2 ^ 21 - 1)) j = min (lane x j) (lane y j) := by
  let d := positiveDiff (ones 383) x y (2 ^ 21 - 1)
  have hd : Small 382 21 d := small_positiveDiff (by decide) _ _
  have hle (k : ℕ) (_ : k < 383) : lane d k ≤ lane x k := by
    rw [show lane d k = _ from lane_diff hx hy k]
    exact Nat.sub_le _ _
  have hpack : x - d = ev 96 (fun k => lane x k - lane d k) 383 := by
    rw [ev_sub hle, ev_lane hx.1, ev_lane hd.1]
  by_cases hj : j < 383
  · change digit 96 (x - d) j = _
    rw [hpack, digit_ev (f := fun k => lane x k - lane d k)
      (fun k _ => (Nat.sub_le _ _).trans_lt (lane_lt x k)) hj,
      show lane d j = _ from lane_diff hx hy j]
    omega
  · rw [lane_eq_zero ((Nat.sub_le _ _).trans_lt hx.1) (by omega), lane_eq_zero hx.1 (by omega),
      Nat.zero_min]

private theorem max?_snoc (l : List ℕ) (x : ℕ) :
    (l ++ [x]).max? = some (max (l.max?.getD 0) x) := by
  cases l with
  | nil => simp
  | cons a l => simp only [List.cons_append, List.max?_cons', List.foldl_append, List.foldl_cons,
      List.foldl_nil, Option.getD_some]

private theorem small_zero (n b : ℕ) : Small n b 0 := by
  refine ⟨Nat.two_pow_pos (96 * (n + 1)), fun j => ?_⟩
  simp [lane, digit]

private theorem fold_spec (rows : List (ℕ × ℕ × ℕ))
    (hs : ∀ s ∈ rows, Small 382 20 s.1 ∧ Small 382 20 s.2.1 ∧
      ∀ j, lane s.2.2 j = 0 ∨ lane s.2.2 j = 2 ^ 96 - 1) :
    Small 382 20 (worst (ones 383) rows) ∧ ∀ j,
      let w := (rows.filterMap (maskedOpponent j)).max?
      lane (cover rows) j = (if w.isSome then 2 ^ 96 - 1 else 0) ∧
        lane (worst (ones 383) rows) j = w.getD 0 := by
  induction rows using List.reverseRecOn with
  | nil =>
    exact ⟨small_zero 382 20, fun j => by simp [cover, worst, lane, digit]⟩
  | append_singleton rows s ih =>
    obtain ⟨hprev, hlanes⟩ := ih fun t ht => hs t (List.mem_append_left _ ht)
    obtain ⟨hl, hr, hmask⟩ := hs s (by simp)
    obtain ⟨hpeak, hpeakLane⟩ := max_spec hl hr
    have hmasked : Small 382 20 (laneMax (ones 383) s.1 s.2.1 &&& s.2.2) := by
      rw [Nat.and_comm]
      exact hpeak.and _
    have hw : worst (ones 383) (rows ++ [s]) = laneMax (ones 383) (worst (ones 383) rows)
        (laneMax (ones 383) s.1 s.2.1 &&& s.2.2) := by simp [worst, List.foldl_append]
    have hc : cover (rows ++ [s]) = cover rows ||| s.2.2 := by simp [cover, List.foldl_append]
    obtain ⟨hnew, hnewLane⟩ := max_spec hprev hmasked
    rw [hw]
    refine ⟨hnew, fun j => ?_⟩
    obtain ⟨hcj, hwj⟩ := hlanes j
    dsimp only
    rw [hc, lane_or, hnewLane, lane_and, hpeakLane, hcj, hwj, List.filterMap_append]
    rcases hmask j with hm | hm
    · have habs : maskedOpponent j s = none := if_pos hm
      rw [List.filterMap_cons_none habs, List.filterMap_nil, List.append_nil, hm]
      simp
    · have hfit := max_lt (lane_lt s.1 j) (lane_lt s.2.1 j)
      have hp : maskedOpponent j s = some (max (lane s.1 j) (lane s.2.1 j)) := by
        simp [maskedOpponent, hm]
      simp only [hm, List.filterMap_cons_some hp,
        List.filterMap_nil, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hfit]
      rw [max?_snoc]
      cases (rows.filterMap (maskedOpponent j)).max? <;> simp

/-- For a list of endpoint pairs with whole-lane masks, the largest payment over all
covered pairs determines the clipped entry. Without a covering pair the entry is twice
the height. The packed result ends at lane 382. -/
theorem lane_assemble {krow crow : ℕ} (rows : List (ℕ × ℕ × ℕ))
    (hk : Small 382 19 krow) (hc : Small 382 19 crow)
    (hs : ∀ s ∈ rows, Small 382 20 s.1 ∧ Small 382 20 s.2.1 ∧
      ∀ j, lane s.2.2 j = 0 ∨ lane s.2.2 j = 2 ^ 96 - 1) (j : ℕ) :
    lane (assemble (ones 383) krow crow rows) j =
      if j < 383 then
        match (rows.filterMap (maskedOpponent j)).max? with
        | none => 2 * lane krow j
        | some w => min (2 * lane krow j) (lane krow j + lane crow j - w)
      else 0 := by
  obtain ⟨hw, hfold⟩ := fold_spec rows hs
  have hdouble (k : ℕ) : 2 * lane krow k < 2 ^ 21 := by
    have := hk.2 k
    omega
  have htotal (k : ℕ) : lane krow k + lane crow k < 2 ^ 21 := by
    have := hk.2 k
    have := hc.2 k
    omega
  obtain ⟨hlen₂, hmul⟩ := lane_mul_const 2 hk.1 fun k _ => (hdouble k).trans (by decide)
  obtain ⟨hlenSum, hadd⟩ := lane_add hk.1 hc.1 fun k _ => (htotal k).trans (by decide)
  have hk₂ : Small 382 21 (2 * krow) := ⟨hlen₂, fun k => (hmul k) ▸ hdouble k⟩
  have hsum : Small 382 21 (krow + crow) := ⟨hlenSum, fun k => (hadd k) ▸ htotal k⟩
  have hy := small_positiveDiff (n := 382) (b := 21) (by decide)
    (krow + crow) (worst (ones 383) rows)
  obtain ⟨hcover, hworst⟩ := hfold j
  simp only [assemble, forceN_eq, lane_or, lane_and, lane_xor, lane_low, lane_clip hy hk₂,
    lane_diff hsum (widen hw (by decide)), hadd, hmul, hcover, hworst]
  by_cases hj : j < 383
  · have h₂ : 2 * lane krow j < 2 ^ 96 := (hdouble j).trans (by decide)
    rw [if_pos hj, if_pos hj]
    cases (rows.filterMap (maskedOpponent j)).max? with
    | none =>
      simp
      exact (Nat.and_two_pow_sub_one_eq_mod _ 96).trans (Nat.mod_eq_of_lt h₂)
    | some w =>
      have hmin := lt_of_le_of_lt (min_le_left _ (lane krow j + lane crow j - w)) h₂
      simp [min_comm]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 96).trans (Nat.mod_eq_of_lt hmin)
  · simp [hj, lane_eq_zero hk.1 (by omega : 382 + 1 ≤ j)]

/-- The two shared table rows and interval mask read by the fast lookup for a physical
shift segment. Both endpoint tables clip their index at 326. -/
def segmentTables (n : ℕ) (left right : ℕ → ℕ) (s : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (left (min s.1 326), right (min (n - s.2) 326), segMask n s.1 s.2)

/-- A physical segment contributes a payment precisely when its image meets the host. -/
def segmentOpponent (n j : ℕ) (left right : ℕ → ℕ) (s : ℕ × ℕ) : Option ℕ :=
  if 191 ≤ s.2 + j ∧ s.1 + j ≤ n + 191 then
    some (max (lane (left (min s.1 326)) j) (lane (right (min (n - s.2) 326)) j))
  else none

/-- For physical shift segments the scalar formula uses the actual endpoint table reads
and the two inclusive tests for meeting the host. -/
theorem lane_assemble_segments {krow crow : ℕ} (n : ℕ) (left right : ℕ → ℕ)
    (segs : List (ℕ × ℕ)) (hk : Small 382 19 krow) (hc : Small 382 19 crow)
    (hl : ∀ d ≤ 326, Small 382 20 (left d)) (hr : ∀ d ≤ 326, Small 382 20 (right d)) (j : ℕ) :
    lane (assemble (ones 383) krow crow (segs.map (segmentTables n left right))) j =
      if j < 383 then
        match (segs.filterMap (segmentOpponent n j left right)).max? with
        | none => 2 * lane krow j
        | some w => min (2 * lane krow j) (lane krow j + lane crow j - w)
      else 0 := by
  rw [lane_assemble _ hk hc]
  · by_cases hj : j < 383
    · have heq : maskedOpponent j ∘ segmentTables n left right = segmentOpponent n j left right := by
        funext s
        simp only [Function.comp_apply, maskedOpponent, segmentTables, segmentOpponent,
          lane_segMask, hj, true_and]
        split_ifs <;> first | rfl | contradiction
      rw [List.filterMap_map, heq]
    · simp only [if_neg hj]
  · intro row hrow
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨hl _ (min_le_right _ _), hr _ (min_le_right _ _), fun k => ?_⟩
    change lane (segMask n s.1 s.2) k = 0 ∨ _
    simp only [segmentTables, lane_segMask]
    split_ifs <;> simp

end ErdosSwarm.Erdos530Gap93.LookupAssembly
