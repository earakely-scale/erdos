import ErdosSwarm.Erdos530Gap93.BoundaryReplay
import ErdosSwarm.Erdos530Gap93.CappedData

/-! Check the capped-arm certificates for left arms 0 through 127. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

/-- The Boolean interval check at the capped center with left arm `a`. -/
def centerOK (a : ℕ) : Bool :=
  BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row (a + 768) a) a 768
    (CappedData.ends a)

/-- All capped centers whose left arm is below `n` pass. -/
def CheckedBefore (n : ℕ) : Prop := ∀ a < n, centerOK a = true

/-- Extend the checked prefix by reducing one center at a time. -/
theorem nextEight {n : ℕ} (prev : CheckedBefore n)
    (points : ∀ k : Fin 8, centerOK (n + k.val) = true) : CheckedBefore (n + 8) := by
  intro a ha
  by_cases h : a < n
  · exact prev a h
  · let k : Fin 8 := ⟨a - n, by omega⟩
    have hk : n + k.val = a := by dsimp [k]; omega
    simpa only [hk] using points k

private theorem below0 : CheckedBefore 0 := by intro a h; omega

private theorem below8 : CheckedBefore 8 :=
  nextEight below0 (by intro k; fin_cases k <;> decide +kernel)
private theorem below16 : CheckedBefore 16 :=
  nextEight below8 (by intro k; fin_cases k <;> decide +kernel)
private theorem below24 : CheckedBefore 24 :=
  nextEight below16 (by intro k; fin_cases k <;> decide +kernel)
private theorem below32 : CheckedBefore 32 :=
  nextEight below24 (by intro k; fin_cases k <;> decide +kernel)
private theorem below40 : CheckedBefore 40 :=
  nextEight below32 (by intro k; fin_cases k <;> decide +kernel)
private theorem below48 : CheckedBefore 48 :=
  nextEight below40 (by intro k; fin_cases k <;> decide +kernel)
private theorem below56 : CheckedBefore 56 :=
  nextEight below48 (by intro k; fin_cases k <;> decide +kernel)
private theorem below64 : CheckedBefore 64 :=
  nextEight below56 (by intro k; fin_cases k <;> decide +kernel)
private theorem below72 : CheckedBefore 72 :=
  nextEight below64 (by intro k; fin_cases k <;> decide +kernel)
private theorem below80 : CheckedBefore 80 :=
  nextEight below72 (by intro k; fin_cases k <;> decide +kernel)
private theorem below88 : CheckedBefore 88 :=
  nextEight below80 (by intro k; fin_cases k <;> decide +kernel)
private theorem below96 : CheckedBefore 96 :=
  nextEight below88 (by intro k; fin_cases k <;> decide +kernel)
private theorem below104 : CheckedBefore 104 :=
  nextEight below96 (by intro k; fin_cases k <;> decide +kernel)
private theorem below112 : CheckedBefore 112 :=
  nextEight below104 (by intro k; fin_cases k <;> decide +kernel)
private theorem below120 : CheckedBefore 120 :=
  nextEight below112 (by intro k; fin_cases k <;> decide +kernel)
theorem below128 : CheckedBefore 128 :=
  nextEight below120 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
