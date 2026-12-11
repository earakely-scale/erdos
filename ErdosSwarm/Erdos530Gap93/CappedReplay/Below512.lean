import ErdosSwarm.Erdos530Gap93.CappedReplay.Below384

/-! Check the capped-arm certificates for left arms 384 through 511. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

private theorem below392 : CheckedBefore 392 :=
  nextEight below384 (by intro k; fin_cases k <;> decide +kernel)
private theorem below400 : CheckedBefore 400 :=
  nextEight below392 (by intro k; fin_cases k <;> decide +kernel)
private theorem below408 : CheckedBefore 408 :=
  nextEight below400 (by intro k; fin_cases k <;> decide +kernel)
private theorem below416 : CheckedBefore 416 :=
  nextEight below408 (by intro k; fin_cases k <;> decide +kernel)
private theorem below424 : CheckedBefore 424 :=
  nextEight below416 (by intro k; fin_cases k <;> decide +kernel)
private theorem below432 : CheckedBefore 432 :=
  nextEight below424 (by intro k; fin_cases k <;> decide +kernel)
private theorem below440 : CheckedBefore 440 :=
  nextEight below432 (by intro k; fin_cases k <;> decide +kernel)
private theorem below448 : CheckedBefore 448 :=
  nextEight below440 (by intro k; fin_cases k <;> decide +kernel)
private theorem below456 : CheckedBefore 456 :=
  nextEight below448 (by intro k; fin_cases k <;> decide +kernel)
private theorem below464 : CheckedBefore 464 :=
  nextEight below456 (by intro k; fin_cases k <;> decide +kernel)
private theorem below472 : CheckedBefore 472 :=
  nextEight below464 (by intro k; fin_cases k <;> decide +kernel)
private theorem below480 : CheckedBefore 480 :=
  nextEight below472 (by intro k; fin_cases k <;> decide +kernel)
private theorem below488 : CheckedBefore 488 :=
  nextEight below480 (by intro k; fin_cases k <;> decide +kernel)
private theorem below496 : CheckedBefore 496 :=
  nextEight below488 (by intro k; fin_cases k <;> decide +kernel)
private theorem below504 : CheckedBefore 504 :=
  nextEight below496 (by intro k; fin_cases k <;> decide +kernel)
theorem below512 : CheckedBefore 512 :=
  nextEight below504 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
