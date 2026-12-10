import ErdosSwarm.Erdos530Gap93.Data

/-!
# The clipped shift segment gives a lower bound on the real local row

The scalar meaning of the local table lookup of the 93/100 certificate for Erdős #530
(`experiments/erdos530/plan-93/sample_lookup.py`, `segWorst` and `localLane`), independent of
the 96-bit packing.

A record covers the image centers `s` of one or more inclusive segments `[a, b]`. At node `j`
with center `i` (offset `j - i`, radius `r = |j - i|`) the segment `[a, b]` moves to the image
interval `[a + j - i, b + j - i]`. If that misses `[0, n]` it supplies no opponent. Otherwise
the depth `min(x, n - x)` is concave, so on the intersection it is smallest at an end, and
`segDepth` is that smaller end depth `min((a+j-i)₊, (n-b-j+i)₊)`, clipped to `135`. The
transfer table `payNum r` is nonincreasing in the depth (`payNum_antitone`, a kernel check
of the interpolation), so `payNum r (segDepth …)` bounds every opponent of the segment.

`entry` takes the largest such opponent `w` over the eligible segments and returns
`min(2h, h + payNum r (min i (n-i)) - w)` with `h = height r = ⌊4096 · 240 · K r⌋`
(`height_eq_floor`), or `2h` if no segment is eligible. Every opponent is at most
`payCap r ≤ h` (`payNum_le_height`), so the natural subtraction never truncates.

Main theorem: `entry_le_localRow`, for every `s` in any of the segments,
`entry / 4096 ≤ localRow n i s j`.
-/

namespace ErdosSwarm.Erdos530Gap93.SegmentRow

open ErdosSwarm.Erdos530Gap93

/- ## Height and the pay cap -/

/-- `⌊4096 · 240 · K r⌋` in closed form: `960 · 287 = 275520` at `r = 0`, plus `payCap r`
(`height_eq_floor`). -/
def height (r : ℕ) : ℕ := (if r = 0 then 275520 else 0) + payCap r

/-- The rational sum whose floor is `payCap r`. -/
private def capSum (r : ℕ) : ℚ :=
  (tents.map fun kw => ((960 * kw.2 * (kw.1 - r) : ℕ) : ℚ) / (kw.1 : ℚ) ^ 2).sum

private theorem payCap_eq (r : ℕ) : payCap r = ⌊capSum r⌋₊ := rfl

private theorem capSum_nonneg (r : ℕ) : 0 ≤ capSum r := by
  simp only [capSum, tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  positivity

private theorem broad_eq_capSum (r : ℕ) : 4096 * 240 * broad r = ((capSum r : ℚ) : ℝ) := by
  simp only [broad, capSum, tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem broad_nonneg (r : ℕ) : 0 ≤ broad r := by
  have h := broad_eq_capSum r
  have h0 : (0 : ℝ) ≤ ((capSum r : ℚ) : ℝ) := by exact_mod_cast capSum_nonneg r
  linarith

theorem K_nonneg (r : ℕ) : 0 ≤ K r := by
  unfold K
  have := broad_nonneg r
  split_ifs <;> linarith

private theorem K_eq (r : ℕ) :
    4096 * 240 * K r = ((capSum r : ℚ) : ℝ) + ((if r = 0 then 275520 else 0 : ℕ) : ℝ) := by
  rw [← broad_eq_capSum]
  unfold K
  split_ifs <;> push_cast <;> ring

/-- The closed form of `height` is the floor `⌊4096 · 240 · K r⌋`. -/
theorem height_eq_floor (r : ℕ) : height r = ⌊4096 * 240 * K r⌋₊ := by
  rw [K_eq, Nat.floor_add_natCast (by exact_mod_cast capSum_nonneg r), ← Int.floor_toNat,
    Rat.floor_cast, Int.floor_toNat, height, payCap_eq, add_comm]

theorem height_le (r : ℕ) : (height r : ℝ) ≤ 4096 * 240 * K r := by
  rw [height_eq_floor]
  exact Nat.floor_le (by have := K_nonneg r; positivity)

theorem payCap_le_height (r : ℕ) : payCap r ≤ height r := by
  unfold height; omega

theorem payNum_le_payCap (r t : ℕ) : payNum r t ≤ payCap r := by
  unfold payNum
  split_ifs
  · exact Nat.zero_le _
  · exact min_le_right _ _

/-- The pay cap: no table entry exceeds the height, so `h + p - w` does not truncate. -/
theorem payNum_le_height (r t : ℕ) : payNum r t ≤ height r :=
  (payNum_le_payCap r t).trans (payCap_le_height r)

/- ## Depth monotonicity of the transfer table -/

/-- The interpolation inside `payNum`, before the clip to `payCap`. -/
def interp (r t : ℕ) : ℕ :=
  let row := radKnots.findIdx (r < ·) - 1
  let low := radKnots.getD row 0
  let high := radKnots.getD (row + 1) 192
  let d := min t 135
  let left := d * 7 / 135
  let rem := d * 7 % 135
  let a (c : ℕ) := (high - r) * amount row c + (r - low) * amount (row + 1) c
  ((135 - rem) * a left + rem * a (min (left + 1) 7) + 135 * (high - low) / 2) /
    (135 * (high - low))

theorem payNum_eq_min {r : ℕ} (hr : r < 192) (t : ℕ) :
    payNum r t = min (interp r t) (payCap r) := by
  rw [payNum, if_neg (by omega)]; rfl

set_option maxRecDepth 100000 in
/-- The finite check: below radius `192` and depth `135`, one more unit of depth never
raises the interpolated amount. -/
theorem interp_step : ∀ r < 192, ∀ t < 135, interp r (t + 1) ≤ interp r t := by
  decide +kernel

theorem payNum_succ_le (r t : ℕ) : payNum r (t + 1) ≤ payNum r t := by
  by_cases hr : 192 ≤ r
  · simp [payNum, hr]
  rw [payNum_eq_min (by omega), payNum_eq_min (by omega)]
  by_cases ht : t < 135
  · exact min_le_min_right _ (interp_step r (by omega) t ht)
  · have : interp r (t + 1) = interp r t := by
      simp only [interp, min_eq_right (show 135 ≤ t + 1 by omega),
        min_eq_right (show 135 ≤ t by omega)]
    rw [this]

/-- Depth monotonicity: `payNum r` is nonincreasing in the depth. -/
theorem payNum_antitone (r : ℕ) : Antitone (payNum r) :=
  antitone_nat_of_succ_le (payNum_succ_le r)

/- ## Segments and the scalar entry -/

/-- The smaller end depth of the image interval of `seg = [a, b]` at node `j` around center
`i`, clipped to `135`, or `none` if `[a + j - i, b + j - i]` misses `[0, n]`. -/
def segDepth (n i j : ℕ) (seg : ℕ × ℕ) : Option ℕ :=
  let lo : ℤ := (seg.1 : ℤ) + j - i
  let hi : ℤ := (seg.2 : ℤ) + j - i
  if hi < 0 ∨ (n : ℤ) < lo then none else some (min 135 (min lo.toNat ((n : ℤ) - hi).toNat))

/-- The opponents `payNum r (segDepth …)` of the eligible segments. -/
def opponents (n i j : ℕ) (segs : List (ℕ × ℕ)) : List ℕ :=
  (segs.filterMap (segDepth n i j)).map (payNum (Nat.dist j i))

/-- The scalar lower entry of node `j` for the union of the segments `segs`, in units
`1/4096`: `2h` without an eligible segment, else `min(2h, h + payNum r (min i (n-i)) - w)`
with `w` the largest opponent (natural subtraction). -/
def entry (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  match (opponents n i j segs).max? with
  | none => 2 * height (Nat.dist j i)
  | some w => min (2 * height (Nat.dist j i))
      (height (Nat.dist j i) + payNum (Nat.dist j i) (min i (n - i)) - w)

/-- An image center `s` of the segment whose image lies in `[0, n]` makes the segment
eligible, and its depth is at least the segment depth. -/
theorem segDepth_le {n i j a b s : ℕ} (has : a ≤ s) (hsb : s ≤ b)
    (h0 : 0 ≤ (s : ℤ) + j - i) (hn : (s : ℤ) + j - i ≤ n) :
    ∃ d, segDepth n i j (a, b) = some d ∧ d ≤ depthAt n ((s : ℤ) + j - i) := by
  unfold segDepth depthAt
  dsimp only
  rw [if_neg (by omega)]
  refine ⟨_, rfl, ?_⟩
  omega

theorem entry_le_two_height (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    entry n i segs j ≤ 2 * height (Nat.dist j i) := by
  unfold entry
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- The main theorem: for every image center `s` in one of the segments, the scalar entry
is a lower bound on the real local row, `entry / 4096 ≤ localRow n i s j`. -/
theorem entry_le_localRow {n i s : ℕ} {segs : List (ℕ × ℕ)} (j : Nodes n) {a b : ℕ}
    (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b) :
    (entry n i segs j.val : ℝ) / 4096 ≤ localRow n i s j := by
  set r := Nat.dist j.val i with hr
  have hK := height_le r
  unfold localRow
  dsimp only
  rw [← hr]
  split_ifs with himg
  · -- The image lies in `[0, n]`: the segment is eligible.
    obtain ⟨d, hd, hdle⟩ := segDepth_le (j := j.val) has hsb himg.1 himg.2
    have hmemo : payNum r d ∈ opponents n i j.val segs :=
      List.mem_map.2 ⟨d, List.mem_filterMap.2 ⟨(a, b), hmem, hd⟩, rfl⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem hmemo)
    have hwle : payNum r d ≤ w := by
      have := List.le_max?_getD_of_mem (k := 0) hmemo
      rwa [hw, Option.getD_some] at this
    have hwmem : w ∈ opponents n i j.val segs := List.max?_mem hw
    have hwh : w ≤ height r := by
      obtain ⟨d', -, rfl⟩ := List.mem_map.1 hwmem
      exact payNum_le_height _ _
    have hmono : payNum r (depthAt n ((s : ℤ) + j.val - i)) ≤ payNum r d :=
      payNum_antitone r hdle
    have hle : entry n i segs j.val ≤ height r + payNum r (min i (n - i)) - w := by
      unfold entry
      rw [hw, ← hr]
      exact min_le_right _ _
    have hcast : (entry n i segs j.val : ℝ) ≤
        height r + payNum r (min i (n - i)) - payNum r (depthAt n ((s : ℤ) + j.val - i)) := by
      have h1 : ((height r + payNum r (min i (n - i)) - w : ℕ) : ℝ) =
          height r + payNum r (min i (n - i)) - w := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : (w : ℝ) ≥ payNum r (depthAt n ((s : ℤ) + j.val - i)) := by
        exact_mod_cast hmono.trans hwle
      calc (entry n i segs j.val : ℝ) ≤ ((height r + payNum r (min i (n - i)) - w : ℕ) : ℝ) :=
            by exact_mod_cast hle
        _ ≤ _ := by rw [h1]; linarith
    unfold pay
    rw [div_le_iff₀ (by norm_num)]
    have : (240 * K r + (payNum r (min i (n - i)) : ℝ) / 4096 -
        (payNum r (depthAt n ((s : ℤ) + j.val - i)) : ℝ) / 4096) * 4096 =
        4096 * 240 * K r + payNum r (min i (n - i)) -
          payNum r (depthAt n ((s : ℤ) + j.val - i)) := by ring
    rw [this]
    linarith
  · -- No image: the local row is `2 · 240 · K r`.
    have h2 : (entry n i segs j.val : ℝ) ≤ 2 * height r := by
      exact_mod_cast entry_le_two_height n i segs j.val
    rw [div_le_iff₀ (by norm_num)]
    linarith

end ErdosSwarm.Erdos530Gap93.SegmentRow
