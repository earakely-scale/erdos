import ErdosSwarm.Erdos530Gap93.CappedReplay.Below512

/-! Check the capped-arm certificates for left arms 512 through 639. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

private theorem below520 : CheckedBefore 520 :=
  nextEight below512 (by intro k; fin_cases k <;> decide +kernel)
private theorem below528 : CheckedBefore 528 :=
  nextEight below520 (by intro k; fin_cases k <;> decide +kernel)
private theorem below536 : CheckedBefore 536 :=
  nextEight below528 (by intro k; fin_cases k <;> decide +kernel)
private theorem below544 : CheckedBefore 544 :=
  nextEight below536 (by intro k; fin_cases k <;> decide +kernel)
private theorem below552 : CheckedBefore 552 :=
  nextEight below544 (by intro k; fin_cases k <;> decide +kernel)
private theorem below560 : CheckedBefore 560 :=
  nextEight below552 (by intro k; fin_cases k <;> decide +kernel)
private theorem below568 : CheckedBefore 568 :=
  nextEight below560 (by intro k; fin_cases k <;> decide +kernel)
private theorem below576 : CheckedBefore 576 :=
  nextEight below568 (by intro k; fin_cases k <;> decide +kernel)
private theorem below584 : CheckedBefore 584 :=
  nextEight below576 (by intro k; fin_cases k <;> decide +kernel)
private theorem below592 : CheckedBefore 592 :=
  nextEight below584 (by intro k; fin_cases k <;> decide +kernel)
private theorem below600 : CheckedBefore 600 :=
  nextEight below592 (by intro k; fin_cases k <;> decide +kernel)
private theorem below608 : CheckedBefore 608 :=
  nextEight below600 (by intro k; fin_cases k <;> decide +kernel)
private theorem below616 : CheckedBefore 616 :=
  nextEight below608 (by intro k; fin_cases k <;> decide +kernel)
private theorem below624 : CheckedBefore 624 :=
  nextEight below616 (by intro k; fin_cases k <;> decide +kernel)
private theorem below632 : CheckedBefore 632 :=
  nextEight below624 (by intro k; fin_cases k <;> decide +kernel)
theorem below640 : CheckedBefore 640 :=
  nextEight below632 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
