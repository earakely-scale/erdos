import ErdosSwarm.Erdos530Gap93.CappedReplay.Below256

/-! Check the capped-arm certificates for left arms 256 through 383. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

private theorem below264 : CheckedBefore 264 :=
  nextEight below256 (by intro k; fin_cases k <;> decide +kernel)
private theorem below272 : CheckedBefore 272 :=
  nextEight below264 (by intro k; fin_cases k <;> decide +kernel)
private theorem below280 : CheckedBefore 280 :=
  nextEight below272 (by intro k; fin_cases k <;> decide +kernel)
private theorem below288 : CheckedBefore 288 :=
  nextEight below280 (by intro k; fin_cases k <;> decide +kernel)
private theorem below296 : CheckedBefore 296 :=
  nextEight below288 (by intro k; fin_cases k <;> decide +kernel)
private theorem below304 : CheckedBefore 304 :=
  nextEight below296 (by intro k; fin_cases k <;> decide +kernel)
private theorem below312 : CheckedBefore 312 :=
  nextEight below304 (by intro k; fin_cases k <;> decide +kernel)
private theorem below320 : CheckedBefore 320 :=
  nextEight below312 (by intro k; fin_cases k <;> decide +kernel)
private theorem below328 : CheckedBefore 328 :=
  nextEight below320 (by intro k; fin_cases k <;> decide +kernel)
private theorem below336 : CheckedBefore 336 :=
  nextEight below328 (by intro k; fin_cases k <;> decide +kernel)
private theorem below344 : CheckedBefore 344 :=
  nextEight below336 (by intro k; fin_cases k <;> decide +kernel)
private theorem below352 : CheckedBefore 352 :=
  nextEight below344 (by intro k; fin_cases k <;> decide +kernel)
private theorem below360 : CheckedBefore 360 :=
  nextEight below352 (by intro k; fin_cases k <;> decide +kernel)
private theorem below368 : CheckedBefore 368 :=
  nextEight below360 (by intro k; fin_cases k <;> decide +kernel)
private theorem below376 : CheckedBefore 376 :=
  nextEight below368 (by intro k; fin_cases k <;> decide +kernel)
theorem below384 : CheckedBefore 384 :=
  nextEight below376 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
