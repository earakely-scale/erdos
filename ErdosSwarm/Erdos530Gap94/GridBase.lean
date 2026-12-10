import ErdosSwarm.Erdos530Gap94.GridReplay.B
import ErdosSwarm.Erdos530Gap94.GridReplay.D00
import ErdosSwarm.Erdos530Gap94.GridReplay.D01
import ErdosSwarm.Erdos530Gap94.GridReplay.D02
import ErdosSwarm.Erdos530Gap94.GridReplay.D03
import ErdosSwarm.Erdos530Gap94.GridReplay.D04
import ErdosSwarm.Erdos530Gap94.GridReplay.D05
import ErdosSwarm.Erdos530Gap94.GridReplay.D06
import ErdosSwarm.Erdos530Gap94.GridReplay.D07
import ErdosSwarm.Erdos530Gap94.GridReplay.D08
import ErdosSwarm.Erdos530Gap94.GridReplay.D09
import ErdosSwarm.Erdos530Gap94.GridReplay.D10
import ErdosSwarm.Erdos530Gap94.GridReplay.D11
import ErdosSwarm.Erdos530Gap94.GridReplay.D12
import ErdosSwarm.Erdos530Gap94.GridReplay.D13
import ErdosSwarm.Erdos530Gap94.GridReplay.D14
import ErdosSwarm.Erdos530Gap94.GridReplay.D15
import ErdosSwarm.Erdos530Gap94.GridReplay.D16
import ErdosSwarm.Erdos530Gap94.GridReplay.D17
import ErdosSwarm.Erdos530Gap94.GridReplay.D18

/-!
# G1c: `base_rows` from the kernel replay (Erdős #530, 0.94 plan)

The modules `GridReplay/B` and `GridReplay/D00`, …, `GridReplay/D18` replay the 40,690 records
of `experiments/erdos530/grid-certificate-94/rows.json` that `BaseRows` needs, by kernel
evaluation of `GridCheck.replay` (`decide +kernel`). They are printed by `emit_replay.py`
in the same folder. `GridSound.rows_of_check` turns each passing record into `IntegerRow` at
every center of its block, at scale `D = 65536`, with `Shoulder` at each cut.

* Pairs with `b < 1860` (so `4 ∣ a + b`): the direct-block chain of `GridCover.scan` runs from
  `(320, 0)` to `(3716, 1859)` through the 19 direct modules (`direct_inv`).
* Pairs with `b = 1860`, on or off the stride: record `a` of module `B` is the singleton at
  `(a + 1860, a)` with the right cut at `a + 930`, and also the left cut at `930` when
  `a = 1860` (`GridCover.bndOK`).
-/

namespace ErdosSwarm.Erdos530Gap94

open ErdosSwarm.Erdos530Gap94.GridCheck ErdosSwarm.Erdos530Gap94.GridSound
open ErdosSwarm.Erdos530Gap94.GridCover ErdosSwarm.Erdos530Gap94.GridReplay

namespace GridBase

/-- The chain of the direct modules: every direct pair is in a passing block. -/
theorem direct_inv : Inv (Good shapes profiles) (3716, 1859) :=
  inv_scan D18.good D18.chain <| inv_scan D17.good D17.chain <| inv_scan D16.good D16.chain <|
  inv_scan D15.good D15.chain <| inv_scan D14.good D14.chain <| inv_scan D13.good D13.chain <|
  inv_scan D12.good D12.chain <| inv_scan D11.good D11.chain <| inv_scan D10.good D10.chain <|
  inv_scan D09.good D09.chain <| inv_scan D08.good D08.chain <| inv_scan D07.good D07.chain <|
  inv_scan D06.good D06.chain <| inv_scan D05.good D05.chain <| inv_scan D04.good D04.chain <|
  inv_scan D03.good D03.chain <| inv_scan D02.good D02.chain <| inv_scan D01.good D01.chain <|
  inv_scan D00.good D00.chain (inv_start _)

/-- `rows_of_check` at one center, with the length rewritten. -/
theorem rows_at {n lo hi steps cut1 cut2 N i : ℕ}
    (h : check shapes profiles n lo hi steps cut1 cut2 = true) (hn : n = N) (hlo : lo ≤ i)
    (hhi : i ≤ hi) :
    ∃ c : Nodes N → ℕ, IntegerRow N i GridCheck.unit c ∧
      (cut1 ≠ 0 → Shoulder i cut1 (fun j => (c j : ℝ) / GridCheck.unit)) ∧
      (cut2 ≠ 0 → Shoulder i cut2 (fun j => (c j : ℝ) / GridCheck.unit)) := by
  subst hn
  obtain ⟨c, hc⟩ := rows_of_check shapesOK h
  exact ⟨c, hc i hlo hhi⟩

end GridBase

open GridBase in
/-- G1. The finite replay and its coverage, including off-stride stretching bases. -/
theorem base_rows : BaseRows := by
  intro a b hab hb h320 hcase
  have hD : 0 < GridCheck.unit := by norm_num [GridCheck.unit]
  rcases Nat.lt_or_ge b 1860 with hb' | hb'
  · have h4 : 4 ∣ a + b := hcase.resolve_right (by omega)
    obtain ⟨code, hG, hn, hlo, hhi⟩ := direct_of_inv direct_inv hab hb' h320 h4
    obtain ⟨c, hc, -, -⟩ := rows_at hG hn hlo hhi
    exact ⟨_, c, hD, hc, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · obtain rfl : b = 1860 := by omega
    have ha : a < 1861 := by omega
    obtain ⟨h1, h2, h3, h4⟩ := bnd_fields B.bnd ha
    have hG := B.good a ha
    unfold Good at hG
    rw [h1, h2, h3, h4] at hG
    obtain ⟨c, hc, hr, hl⟩ := rows_at hG rfl le_rfl (by omega)
    refine ⟨_, c, hD, hc, fun _ => ?_, fun ha' => ?_⟩
    · have e : (if (if a = 1860 then 2 else 1) == 0 then 0 else a + (a + 1860 - a) / 2) =
          a + 930 := by
        have h0 : ((if a = 1860 then 2 else 1) == 0) = false := by split_ifs <;> rfl
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [e] at hr
      exact hr (by omega)
    · subst ha'
      exact hl (by decide)

end ErdosSwarm.Erdos530Gap94
