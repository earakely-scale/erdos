import ErdosSwarm.Erdos530Gap93.CombinedDecoder
import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap94.GridSound

/-!
# Charge bounds and cut shoulders for the 93/100 certificate

The last charge update masks each node to 39 bits. The decoder then resets both
endpoints and every intervening node within distance 192 of each cut. The exact
lane formula below also covers overlapping cuts. A passing integer cost bounds
each decoded charge by five units.

The integer test and the prescribed cuts are described in
`experiments/erdos530/plan-93/COMBINED.md`.
-/

namespace ErdosSwarm.Erdos530Gap93.CombinedDecoder

open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq)
open ErdosSwarm.Erdos530Gap94.GridCheck (unit ones allGE)
open ErdosSwarm.Erdos530Gap94.GridSound
  (lane lane_lt lane_or lane_xor lane_and lane_place lane_low lane_ones ones_lt
   lane_mul_const lt_of_lanes lane_eq_zero Small small_ones_mul le_of_allGE)

/-- A single reset replaces exactly the 385 lanes centered at the cut. -/
theorem lane_resetCut (c cut j : ℕ) (hcut : 192 ≤ cut) :
    lane (resetCut c cut) j = if Nat.dist j cut ≤ 192 then unit else lane c j := by
  obtain ⟨_, hunit⟩ := lane_mul_const unit (ones_lt 385) fun k hk => by
    rw [lane_ones, if_pos hk]
    norm_num [unit]
  simp only [resetCut, lane_or, lane_xor, lane_and, lane_place, lane_low, hunit, lane_ones]
  by_cases hlo : cut - 192 ≤ j
  · by_cases hhi : j - (cut - 192) < 385
    · have hd : Nat.dist j cut ≤ 192 := by simp only [Nat.dist]; omega
      simp only [if_pos hlo, if_pos hhi, if_pos hd, mul_one, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (lane_lt c j), Nat.xor_self, Nat.zero_or]
    · have hd : ¬ Nat.dist j cut ≤ 192 := by simp only [Nat.dist]; omega
      simp [hlo, hhi, hd]
  · have hd : ¬ Nat.dist j cut ≤ 192 := by simp only [Nat.dist]; omega
    simp [hlo, hd]

/-- Folding the resets writes a unit on the union of their closed intervals. -/
theorem lane_foldl_resetCut (cuts : List ℕ) (c j : ℕ) (hcuts : ∀ q ∈ cuts, 192 ≤ q) :
    lane (cuts.foldl resetCut c) j =
      if ∃ q ∈ cuts, Nat.dist j q ≤ 192 then unit else lane c j := by
  induction cuts generalizing c with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons, ih _ (fun k hk => hcuts k (List.mem_cons_of_mem q hk)),
      lane_resetCut _ _ _ (hcuts q List.mem_cons_self)]
    by_cases h : ∃ k ∈ qs, Nat.dist j k ≤ 192 <;> simp [h]

private theorem after_force {P : ℕ → Prop} {x : ℕ} {k : ℕ → ℕ} (h : ∀ a, P (k a)) :
    P (forceN x k) := by rw [forceN_eq]; exact h x

/-- The final update and the resets suffice for properties independent of the trial charges. -/
private theorem of_last_step {P : ℕ → Prop} (tb : Tables) (mask one loc8 : ℕ) (cuts : List ℕ)
    (h : ∀ c b, P (cuts.foldl resetCut (step one c b loc8))) :
    P (decode tb mask one loc8 cuts) := by
  delta decode
  apply after_force (P := P)
  intro c10
  apply after_force (P := P)
  intro c11
  rw [forceN_eq]
  exact h _ _

private theorem small_step (n c broad loc8 : ℕ) :
    Small n 39 (step (ones (n + 1)) c broad loc8) := by
  simp only [step, forceN_eq]
  exact (small_ones_mul (b := 39) (by decide)).and _

/-- With each full cut interval inside the row, the charge vector occupies at most
`n + 1` lanes, each strictly below `2^39`. -/
theorem small_decode (tb : Tables) (n mask loc8 : ℕ) (cuts : List ℕ)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n) :
    Small n 39 (decode tb mask (ones (n + 1)) loc8 cuts) := by
  apply of_last_step (P := Small n 39)
  intro c b
  have hbase := small_step n c b loc8
  have hlo := fun q hq => (hcuts q hq).1
  constructor
  · apply lt_of_lanes
    intro j hj
    rw [lane_foldl_resetCut _ _ _ hlo, if_neg, lane_eq_zero hbase.1 hj]
    rintro ⟨q, hq, hd⟩
    have hright := (hcuts q hq).2
    simp only [Nat.dist] at hd
    omega
  · intro j
    rw [lane_foldl_resetCut _ _ _ hlo]
    split_ifs
    · norm_num [unit]
    · exact hbase.2 j

/-- The normalized charge is exactly one through both endpoints of a listed cut. -/
theorem normalized_charge_at_cut {cut j : ℕ} (tb : Tables) (mask one loc8 : ℕ) (cuts : List ℕ)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q) (hmem : cut ∈ cuts) (hj : Nat.dist j cut ≤ 192) :
    (lane (decode tb mask one loc8 cuts) j : ℝ) / unit = 1 := by
  apply of_last_step (P := fun c => (lane c j : ℝ) / unit = 1)
  intro c b
  rw [lane_foldl_resetCut _ _ _ hcuts, if_pos ⟨cut, hmem, hj⟩]
  norm_num [unit]

/-- Every listed cut far enough from the center supplies the shoulder required by
`EdgeRows` for the normalized charges. -/
theorem shoulder_decode {n i cut : ℕ} (tb : Tables) (mask one loc8 : ℕ) (cuts : List ℕ)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q) (hmem : cut ∈ cuts) (hdist : 384 ≤ Nat.dist cut i) :
    Shoulder (n := n) i cut (fun j => (lane (decode tb mask one loc8 cuts) j.val : ℝ) / unit) := by
  exact ⟨hdist, fun _ hj => normalized_charge_at_cut tb mask one loc8 cuts hcuts hmem hj⟩

/-- On the certified lengths the failure sentinel exceeds the cost limit. -/
theorem allGE_of_integerCost_le {n c : ℕ} (hn : n ≤ 1536)
    (tb : Tables) (mask loc8 : ℕ)
    (hcost : integerCost tb mask (ones (n + 1)) loc8 c ≤ limit n) :
    allGE (ones (n + 1)) (5 * unit * ones (n + 1)) c = true := by
  by_contra h
  rw [integerCost, if_neg h] at hcost
  norm_num [limit, unit] at hcost
  omega

/-- The guard in a passing cost bounds every lane. Beyond the row each lane is zero. -/
theorem charges_le_of_integerCost {n c : ℕ} (hn : n ≤ 1536) (hc : Small n 39 c)
    (tb : Tables) (mask loc8 : ℕ)
    (hcost : integerCost tb mask (ones (n + 1)) loc8 c ≤ limit n) (j : ℕ) :
    lane c j ≤ 5 * unit := by
  have hguard := allGE_of_integerCost_le hn tb mask loc8 hcost
  by_cases hj : j < n + 1
  · obtain ⟨hlt, hl⟩ := lane_mul_const (5 * unit) (ones_lt (n + 1)) fun k hk => by
      rw [lane_ones, if_pos hk]
      norm_num [unit]
    have hle := le_of_allGE hlt hc.1
      (fun k hk => by rw [hl, lane_ones, if_pos hk]; norm_num [unit])
      (fun k _ => lt_trans (hc.2 k) (by norm_num)) hguard hj
    simpa [hl, lane_ones, hj] using hle
  · rw [lane_eq_zero hc.1 (by omega)]
    exact Nat.zero_le _

/-- A decoded row passing the integer test has all charges at most five units. -/
theorem decode_charges_le_of_integerCost {n : ℕ} (hn : n ≤ 1536) (tb : Tables)
    (mask loc8 : ℕ) (cuts : List ℕ) (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : integerCost tb mask (ones (n + 1)) loc8
      (decode tb mask (ones (n + 1)) loc8 cuts) ≤ limit n) (j : ℕ) :
    lane (decode tb mask (ones (n + 1)) loc8 cuts) j ≤ 5 * unit :=
  charges_le_of_integerCost hn (small_decode tb n mask loc8 cuts hcuts) tb mask loc8 hcost j

end ErdosSwarm.Erdos530Gap93.CombinedDecoder
