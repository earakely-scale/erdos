import ErdosSwarm

/-!
# From a passing packed cost to the real row inequality

The two endpoint certificates use the same one-sided tent of slope 58 and width 146.
At length 768 the cut at 384 resets nodes 192 through 576 to unit charge.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones place dropLanes)
open ErdosSwarm.Erdos530Gap94.GridSound (lane Small)

example {n c loc : ℕ} (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    (hn : n ≤ 1536) (hc : Small n 39 c) (hl : Small n 20 loc)
    (hp : integerCost tb (low (n + 1)) (ones (n + 1)) (8 * loc) c ≤ limit n) :
    integerCost tb (low (n + 1)) (ones (n + 1)) (8 * loc) c =
      scalarRowCost (fun j : Nodes n => lane c j.val) (fun j => lane loc j.val) :=
  integerCost_eq_scalarRowCost tb ht hn hc hl hp

example {n i s source : ℕ} (tb : Tables) (cuts : List ℕ)
    (ht : tb.finalTents = tableSpec.finalTents) (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536) :
    let loc := (if i ≥ 191 then place source (i - 191) else dropLanes source (191 - i)) &&&
      low (n + 1)
    (∀ j : Nodes n, lane loc j.val < 2 ^ 20) →
    (∀ j : Nodes n, (lane loc j.val : ℝ) / 4096 ≤ localRow n i s j) →
    (∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n) → cost tb n i source cuts ≤ limit n →
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * loc) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z := by
  intro loc hbits hloc hcuts hp
  exact rowOK_and_shoulders_of_cost tb cuts ht hn₀ hn₁ hbits hloc hcuts hp

namespace CostSoundFixture

open ErdosSwarm.Erdos530Gap428.Packed (evAcc evAcc_zero digit_ev ev_lt)
open ErdosSwarm.Erdos530Gap94.GridSound (lane_and lane_low lane_lt lane_drop lane_place lane_eq_zero)
open ErdosSwarm.Erdos530Gap93.SegmentRow (entry entry_le_localRow)

private def profile (j : ℕ) : ℕ := 58 * (146 - j)
private def source := place (evAcc 96 profile 146 0) 191

private theorem profile_lt (j : ℕ) : profile j < 2 ^ 20 := by
  unfold profile
  omega

private theorem lane_endpoint {n : ℕ} (j : Nodes n) :
    lane (placedRow n 0 source) j.val = profile j.val := by
  rw [placedRow, if_neg (by decide : ¬ 191 ≤ 0), Nat.sub_zero, lane_and, lane_low, if_pos j.isLt,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt _ _), lane_drop, source, lane_place,
    if_pos (by omega : 191 ≤ j.val + 191), Nat.add_sub_cancel, evAcc_zero]
  have hfit (k : ℕ) (_ : k < 146) : profile k < 2 ^ 96 := (profile_lt k).trans (by decide)
  by_cases hj : j.val < 146
  · exact digit_ev hfit hj
  · rw [lane_eq_zero (ev_lt hfit) (by omega)]
    simp [profile, Nat.sub_eq_zero_of_le (by omega : 146 ≤ j.val)]

private theorem endpoint_bits {n : ℕ} (j : Nodes n) : lane (placedRow n 0 source) j.val < 2 ^ 20 :=
  (lane_endpoint j).symm ▸ profile_lt j.val

private theorem endpoint_local (n : ℕ)
    (hcheck : ∀ k : Fin 146, profile k.val ≤ entry n 0 [(n, n)] k.val)
    (j : Nodes n) : (lane (placedRow n 0 source) j.val : ℝ) / 4096 ≤ localRow n 0 n j := by
  rw [lane_endpoint]
  have h : profile j.val ≤ entry n 0 [(n, n)] j.val := by
    by_cases hj : j.val < 146
    · exact hcheck ⟨j.val, hj⟩
    · simp [profile, Nat.sub_eq_zero_of_le (by omega : 146 ≤ j.val)]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0 : ℝ) ≤ 4096)).trans
    (entry_le_localRow j (by simp : (n, n) ∈ [(n, n)]) le_rfl le_rfl)

-- No cuts. The packed test and the finite lower bound for the local row are both closed checks.
example :
    let c := decode tableSpec (low 289) (ones 289) (8 * placedRow 288 0 source) []
    RowOK 288 0 288 (fun j => (lane c j.val : ℝ) / 65536) := by
  have hp : cost tableSpec 288 0 source [] = 274168522721068 := by decide +kernel
  exact (rowOK_and_shoulders_of_cost tableSpec [] rfl (by decide) (by decide) endpoint_bits
    (endpoint_local 288 (by decide +kernel)) (by simp) (hp ▸ by decide +kernel)).1

-- The same decoded witness satisfies the row bound and the full closed shoulder interval.
example :
    let c := decode tableSpec (low 769) (ones 769) (8 * placedRow 768 0 source) [384]
    let z := fun j : Nodes 768 => (lane c j.val : ℝ) / 65536
    RowOK 768 0 768 z ∧ Shoulder 0 384 z := by
  have hp : cost tableSpec 768 0 source [384] = 866101383641403 := by decide +kernel
  obtain ⟨hr, hs⟩ := rowOK_and_shoulders_of_cost tableSpec [384] rfl (by decide) (by decide)
    endpoint_bits (endpoint_local 768 (by decide +kernel)) (by decide) (hp ▸ by decide +kernel)
  exact ⟨hr, hs 384 (by simp) (by decide)⟩

end CostSoundFixture

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.integerCost_eq_scalarRowCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integerCost_eq_scalarRowCost

/--
info: 'ErdosSwarm.Erdos530Gap93.CombinedDecoder.rowOK_and_shoulders_of_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rowOK_and_shoulders_of_cost
