import ErdosSwarm.Erdos530Gap93.ChargeCuts
import ErdosSwarm.Erdos530Gap93.FinalCost
import ErdosSwarm.Erdos530Gap93.FinalWindows

/-!
# Soundness of one packed row certificate for Erdős #530

A passing cost for a bounded charge vector is the scalar five-tent cost. The decoder's charges
therefore satisfy the real row inequality for every shift whose local weights are at least the
packed entries divided by 4096. The same charges equal one after normalization on the prescribed
cut intervals. The integer cost is from slope2 §3
(`experiments/erdos530/upper-slope2/NOTES.md`, Lemma 4).
-/

namespace ErdosSwarm.Erdos530Gap93.CombinedDecoder

open ErdosSwarm.Erdos530Gap94.GridCheck (low ones place dropLanes)
open ErdosSwarm.Erdos530Gap94.GridSound (lane lane_eq_zero low_lt Small)

/-- The local row used by `cost`, shifted from source lane 191 to node `i` and clipped to the host. -/
def placedRow (n i source : ℕ) : ℕ :=
  (if 191 ≤ i then place source (i - 191) else dropLanes source (191 - i)) &&& low (n + 1)

/-- On a passing certificate the packed test gives the exact scalar cost of its lanes. Only
the five final tents are prescribed. The trial table and combined kernel can be arbitrary. -/
theorem integerCost_eq_scalarRowCost {n c loc : ℕ} (tb : Tables)
    (ht : tb.finalTents = tableSpec.finalTents) (hn : n ≤ 1536)
    (hc : Small n 39 c) (hl : Small n 20 loc)
    (hcost : integerCost tb (low (n + 1)) (ones (n + 1)) (8 * loc) c ≤ limit n) :
    integerCost tb (low (n + 1)) (ones (n + 1)) (8 * loc) c =
      scalarRowCost (fun j : Nodes n => lane c j.val) (fun j => lane loc j.val) := by
  have hguard := allGE_of_integerCost_le hn tb _ _ hcost
  have hcap := charges_le_of_integerCost hn hc tb _ _ hcost
  have hcin (v : ℕ) (_ : v ≤ n) : lane c v ≤ 5 * 65536 := hcap v
  have hfold : tb.finalTents.foldl
      (fun acc t => acc + window (low (n + 1)) (ones (n + 1)) c t) 0 = finalWindows n c := by
    rw [ht]; rfl
  have hsum := FinalCost.integerCost_eq (loc := loc) tb hn hguard
    (hfold ▸ finalWindows_lt hc.1 hcin)
    (hfold ▸ lane_finalWindows_le hc.1 hcin) hl.1 hcap (fun j => Nat.le_sub_one_of_lt (hl.2 j))
  rw [hfold, ← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [scalarRowCost, lane_finalWindows hc.1 hcin] using hsum

-- Rewrite the bound one continuation at a time so the kernel need not unfold the charge decoder.
private theorem forceN_le_iff {x b : ℕ} {k : ℕ → ℕ} :
    ErdosSwarm.Erdos530Gap78.forceN x k ≤ b ↔ k x ≤ b := by
  rw [ErdosSwarm.Erdos530Gap78.forceN_eq]

/-- A passing decoded certificate supplies a real row witness and all of its requested
shoulders. Each shift can use the same cost check and the same charges. -/
theorem rowOK_and_shoulders_of_cost {n i s source : ℕ} (tb : Tables) (cuts : List ℕ)
    (ht : tb.finalTents = tableSpec.finalTents) (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536)
    (hbits : ∀ j : Nodes n, lane (placedRow n i source) j.val < 2 ^ 20)
    (hloc : ∀ j : Nodes n, (lane (placedRow n i source) j.val : ℝ) / 4096 ≤ localRow n i s j)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : cost tb n i source cuts ≤ limit n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i source) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z := by
  intro c z
  have hlen : placedRow n i source < 2 ^ (96 * (n + 1)) :=
    lt_of_le_of_lt Nat.and_le_right (low_lt _)
  have hl : Small n 20 (placedRow n i source) := by
    refine ⟨hlen, fun j => ?_⟩
    by_cases hj : j < n + 1
    · exact hbits ⟨j, hj⟩
    · rw [lane_eq_zero hlen (Nat.le_of_not_gt hj)]
      decide
  have hc : Small n 39 c := small_decode tb n _ _ cuts hcuts
  have hle : integerCost tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i source) c ≤
      limit n := by
    simpa only [cost, forceN_le_iff, placedRow, c] using hcost
  rw [integerCost_eq_scalarRowCost tb ht hn₁ hc hl hle] at hle
  exact ⟨rowOK_of_scalarRowCost hn₀ _ _ hloc hle, fun _ hq hd =>
    shoulder_decode tb _ _ _ cuts (fun q h => (hcuts q h).1) hq hd⟩

end ErdosSwarm.Erdos530Gap93.CombinedDecoder
