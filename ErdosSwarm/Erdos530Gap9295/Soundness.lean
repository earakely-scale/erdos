import Batteries.Tactic.OpenPrivate
import ErdosSwarm.Erdos530Gap93.BoundaryReplay
import ErdosSwarm.Erdos530Gap9295.Data

/-!
# Soundness of the endpoint certificates at gain 2721/10000 for Erdős #530

A cost at most the 93/100 cutoff excludes the decoder's failure sentinel, so the integer
and scalar five-tent costs agree. Dividing this cost by `287 · 65536²` bounds the real
row cost. At the smaller four-fifths cutoff, the same decoded charges give the stronger
row inequality and the prescribed shoulders.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset
open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap93.EdgeCover
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones)
open ErdosSwarm.Erdos530Gap94.GridSound (lane)

/-- `⌊(n − 240 · 2721/10000) · 287 · 65536²⌋`, the cost limit at the four-fifths gain. -/
def limit9295 (n : Nat) : Nat := (10000*n - 240*2721) * 287 * 65536^2 / 10000

/-- `BoundaryReplay.checkEnds` with `limit9295` in place of `limit`. -/
def checkEnds9295 (tb : Tables) (row : List (ℕ × ℕ) → ℕ) (a b : ℕ) (ends : List ℕ) : Bool :=
  let n := a + b
  let records := BoundaryReplay.intervalsFrom 0 ends
  checkCover n (fun _ => true) records && records.all fun p =>
    decide (cost tb n a (row (segments n p.1 p.2)) (armCuts a b) ≤ limit9295 n)

private theorem limit9295_le_limit (n : ℕ) : limit9295 n ≤ limit n := by
  norm_num [limit9295, limit, Erdos530Gap94.GridCheck.unit]
  omega

private theorem normalized_limit9295 {n : ℕ} (hn : 300 ≤ n) :
    (limit9295 n : ℝ) / (287 * 65536 ^ 2) ≤ n - 240 * beta := by
  have hsub : 240 * 2721 ≤ 10000 * n := by omega
  have hfloor : (limit9295 n : ℝ) ≤
      (((10000 * n - 240 * 2721) * 287 * 65536 ^ 2 : ℕ) : ℝ) / 10000 :=
    Nat.cast_div_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsub, Nat.cast_ofNat] at hfloor
  unfold beta
  linarith only [hfloor]

section

-- This is the pointwise rounding estimate used by Gap93's `rowOK_of_scalarRowCost`.
open private scalar_node_le from ErdosSwarm.Erdos530Gap93.ScalarRow

/-- The sum of the scalar costs bounds the real row cost at any gain. -/
theorem rowCost_le_scalarRowCost {n i s : ℕ} (c loc : Nodes n → ℕ)
    (hloc : ∀ j, (loc j : ℝ) / 4096 ≤ localRow n i s j) :
    rowCost n i s (fun j => (c j : ℝ) / 65536) ≤
      (scalarRowCost c loc : ℝ) / (287 * 65536 ^ 2) := by
  unfold rowCost scalarRowCost
  dsimp only
  rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => scalar_node_le c loc j (hloc j)

-- Unwrap one decoder continuation per inequality, as in Gap93's packed-cost proof.
open private forceN_le_iff from ErdosSwarm.Erdos530Gap93.CostSound

/-- An integer cost bound below the guard gives the corresponding real bound at a covered
shift. The same witness has unit charges on every prescribed shoulder. -/
theorem witness_of_cost_fastRow {n i s : ℕ} {segs : List (ℕ × ℕ)}
    (hsegs : ∀ p ∈ segs, p.2 ≤ n) (hs : ∃ p ∈ segs, p.1 ≤ s ∧ s ≤ p.2)
    (tb : Tables) (cuts : List ℕ) (ht : tb.finalTents = tableSpec.finalTents)
    (hn : n ≤ 1536) (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    {bound : ℕ} (hcost : cost tb n i (FastLookup.fastRow n i segs) cuts ≤ bound)
    (hbound : bound ≤ limit n) :
    ∃ z : Nodes n → ℝ,
      rowCost n i s z ≤ (bound : ℝ) / (287 * 65536 ^ 2) ∧
      ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z := by
  rw [FastLookup.cost_fastRow hsegs tb cuts] at hcost
  let loc := placedRow n i (SegmentPack.packedRow n i segs)
  let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * loc) cuts
  have hle : integerCost tb (low (n + 1)) (ones (n + 1)) (8 * loc) c ≤ bound := by
    simpa only [cost, forceN_le_iff, c, loc, placedRow] using hcost
  have hscalar := integerCost_eq_scalarRowCost (c := c) (loc := loc) tb ht hn
    (small_decode tb n (low (n + 1)) (8 * loc) cuts hcuts)
    (SegmentPack.small_placed n i segs) (hle.trans hbound)
  rw [hscalar] at hle
  refine ⟨fun j => (lane c j.val : ℝ) / 65536, ?_, fun _ hq hd =>
    shoulder_decode tb (low (n + 1)) (ones (n + 1)) (8 * loc) cuts
      (fun q h => (hcuts q h).1) hq hd⟩
  exact (rowCost_le_scalarRowCost _ _ (SegmentPack.lane_placed_le_localRow' hs)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))

end

/-- A passing center supplies a row of gain `2721/10000` at every physical edge shift,
with both shoulders when both arms are capped. -/
theorem rows_of_checkEnds9295 {tb : Tables} (ht : tb.finalTents = tableSpec.finalTents)
    {a b : ℕ} {row : List (ℕ × ℕ) → ℕ}
    (hrow : ∀ segs, row segs = FastLookup.fastRow (a + b) a segs)
    (hn₀ : 300 ≤ a + b) (hn₁ : a + b ≤ 1536) {ends : List ℕ}
    (h : checkEnds9295 tb row a b ends = true) :
    ∀ s ≤ a + b, (s ≤ 327 ∨ a + b < s + 327) →
      ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) := by
  intro s hs hedge
  obtain ⟨hcover, hcosts⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p, hp, _, hlo, hhi, hseg⟩ := checked_interval_of_edge hcover hs hedge
  have hcost := of_decide_eq_true (List.all_eq_true.mp hcosts p hp)
  rw [hrow] at hcost
  obtain ⟨z, hz, hshoulders⟩ := witness_of_cost_fastRow
    (fun _ hmem => (segments_valid hlo hhi hmem).2) hseg tb (armCuts a b) ht hn₁
    (fun _ hq => ⟨(armCuts_valid hq).1, (armCuts_valid hq).2.1⟩)
    hcost (limit9295_le_limit _)
  have shoulder (q : ℕ) (hq : q ∈ armCuts a b) : Shoulder a q z :=
    hshoulders q hq (armCuts_valid hq).2.2.ge
  exact ⟨z, hz.trans (normalized_limit9295 hn₀),
    fun hr => shoulder _ (by simp [armCuts, hr]), fun hl => shoulder _ (by simp [armCuts, hl])⟩

end ErdosSwarm.Erdos530Gap9295
