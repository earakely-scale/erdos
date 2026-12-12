import ErdosSwarm.Erdos530Gap9295.Soundness

/-!
# The 384 odd capped lengths for the 0.9295 bound in Erdős #530

At odd length the right arm must be 768. The 16 consecutive odd left arms in each
block share one list of inclusive endpoints in the ordered edge shifts. The certificate
has 24 blocks. The kernel replays every interval at each arm with its own five-tent
cost, the cutoff at gain `2721/10000`, and the shoulder cut at `a + 384`.
The generator and an independent integer replay are in
`experiments/erdos530/plan-9295/odd_capped.py`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open ErdosSwarm.Erdos530Gap93 (Nodes Shoulder)
open ErdosSwarm.Erdos530Gap93.ReplayTables (decoder decoder_eq row row_eq)
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (Tables)

namespace OddCapped

private def readEnds (source : String) : Option (List (List ℕ)) :=
  (source.trimAsciiEnd.toString.splitOn "\n").mapM fun line =>
    (line.splitOn ",").mapM String.toNat?

private def endpoints : List (List ℕ) := eval% (readEnds
  (include_str "../../experiments/erdos530/plan-9295/odd-capped-ends.txt")).getD []

private def checkArm (a : ℕ) : Bool :=
  checkEnds9295 decoder (row (a + 768) a) a 768 (endpoints.getD (a / 32) [])

private abbrev Checked (b : ℕ) := ∀ j : Fin 16, checkArm (32 * b + 2 * j.val + 1) = true

-- Separate declarations bound the kernel work per proof.
private theorem block0 : Checked 0 := by intro j; fin_cases j <;> decide +kernel
private theorem block1 : Checked 1 := by intro j; fin_cases j <;> decide +kernel
private theorem block2 : Checked 2 := by intro j; fin_cases j <;> decide +kernel
private theorem block3 : Checked 3 := by intro j; fin_cases j <;> decide +kernel
private theorem block4 : Checked 4 := by intro j; fin_cases j <;> decide +kernel
private theorem block5 : Checked 5 := by intro j; fin_cases j <;> decide +kernel
private theorem block6 : Checked 6 := by intro j; fin_cases j <;> decide +kernel
private theorem block7 : Checked 7 := by intro j; fin_cases j <;> decide +kernel
private theorem block8 : Checked 8 := by intro j; fin_cases j <;> decide +kernel
private theorem block9 : Checked 9 := by intro j; fin_cases j <;> decide +kernel
private theorem block10 : Checked 10 := by intro j; fin_cases j <;> decide +kernel
private theorem block11 : Checked 11 := by intro j; fin_cases j <;> decide +kernel
private theorem block12 : Checked 12 := by intro j; fin_cases j <;> decide +kernel
private theorem block13 : Checked 13 := by intro j; fin_cases j <;> decide +kernel
private theorem block14 : Checked 14 := by intro j; fin_cases j <;> decide +kernel
private theorem block15 : Checked 15 := by intro j; fin_cases j <;> decide +kernel
private theorem block16 : Checked 16 := by intro j; fin_cases j <;> decide +kernel
private theorem block17 : Checked 17 := by intro j; fin_cases j <;> decide +kernel
private theorem block18 : Checked 18 := by intro j; fin_cases j <;> decide +kernel
private theorem block19 : Checked 19 := by intro j; fin_cases j <;> decide +kernel
private theorem block20 : Checked 20 := by intro j; fin_cases j <;> decide +kernel
private theorem block21 : Checked 21 := by intro j; fin_cases j <;> decide +kernel
private theorem block22 : Checked 22 := by intro j; fin_cases j <;> decide +kernel
private theorem block23 : Checked 23 := by intro j; fin_cases j <;> decide +kernel

private theorem checked (b : Fin 24) : Checked b.val := by
  fin_cases b
  exacts [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9,
    block10, block11, block12, block13, block14, block15, block16, block17, block18, block19,
    block20, block21, block22, block23]

private theorem checkArm_of_odd {a : ℕ} (ha : a ≤ 768) (hodd : Odd a) : checkArm a = true := by
  obtain ⟨k, rfl⟩ := hodd
  let b : Fin 24 := ⟨k / 16, by omega⟩
  have h := checked b ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  dsimp only [b] at h
  rwa [show 32 * (k / 16) + 2 * (k % 16) + 1 = 2 * k + 1 by omega] at h

end OddCapped

/-- For an odd left arm and right arm 768, every edge shift has a row at the
four-fifths gain with a unit-charge shoulder at `a + 384`. -/
theorem odd_capped_rows (a : ℕ) (ha : a ≤ 768) (hodd : Odd a)
    (s : ℕ) (hs : s ≤ a + 768) (he : s ≤ 327 ∨ a + 768 < s + 327) :
    ∃ c : Nodes (a + 768) → ℝ, RowOK (a + 768) a s c ∧ Shoulder a (a + 384) c := by
  obtain ⟨c, hc, hr, _⟩ := rows_of_checkEnds9295 (a := a) (b := 768)
    (congrArg Tables.finalTents decoder_eq) (row_eq (a + 768) a)
    (by omega) (by omega) (OddCapped.checkArm_of_odd ha hodd) s hs he
  exact ⟨c, hc, hr rfl⟩

/-- The remaining edge rows are precisely the even-length cases, including their
capped centers and the two shoulders at `a = b = 768`. -/
theorem edgeRows_of_even
    (even : ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → 2 ∣ a + b → ∀ s ≤ a + b,
      (s ≤ 327 ∨ a + b < s + 327) → ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)) :
    EdgeRows := by
  intro a b hab hb hn hgrid s hs he
  by_cases h2 : 2 ∣ a + b
  · exact even a b hab hb hn h2 s hs he
  · obtain rfl := hgrid.resolve_left h2
    have hodd : Odd a := ⟨a / 2, by omega⟩
    obtain ⟨c, hc, hr⟩ := odd_capped_rows a hab hodd s hs he
    exact ⟨c, hc, fun _ => hr, fun h => absurd h (by omega)⟩

end ErdosSwarm.Erdos530Gap9295
