import ErdosSwarm.Erdos530Gap93.CappedReplay.Below640

/-! Check the capped-arm certificates for left arms 640 through 767. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

private theorem below648 : CheckedBefore 648 :=
  nextEight below640 (by intro k; fin_cases k <;> decide +kernel)
private theorem below656 : CheckedBefore 656 :=
  nextEight below648 (by intro k; fin_cases k <;> decide +kernel)
private theorem below664 : CheckedBefore 664 :=
  nextEight below656 (by intro k; fin_cases k <;> decide +kernel)
private theorem below672 : CheckedBefore 672 :=
  nextEight below664 (by intro k; fin_cases k <;> decide +kernel)
private theorem below680 : CheckedBefore 680 :=
  nextEight below672 (by intro k; fin_cases k <;> decide +kernel)
private theorem below688 : CheckedBefore 688 :=
  nextEight below680 (by intro k; fin_cases k <;> decide +kernel)
private theorem below696 : CheckedBefore 696 :=
  nextEight below688 (by intro k; fin_cases k <;> decide +kernel)
private theorem below704 : CheckedBefore 704 :=
  nextEight below696 (by intro k; fin_cases k <;> decide +kernel)
private theorem below712 : CheckedBefore 712 :=
  nextEight below704 (by intro k; fin_cases k <;> decide +kernel)
private theorem below720 : CheckedBefore 720 :=
  nextEight below712 (by intro k; fin_cases k <;> decide +kernel)
private theorem below728 : CheckedBefore 728 :=
  nextEight below720 (by intro k; fin_cases k <;> decide +kernel)
private theorem below736 : CheckedBefore 736 :=
  nextEight below728 (by intro k; fin_cases k <;> decide +kernel)
private theorem below744 : CheckedBefore 744 :=
  nextEight below736 (by intro k; fin_cases k <;> decide +kernel)
private theorem below752 : CheckedBefore 752 :=
  nextEight below744 (by intro k; fin_cases k <;> decide +kernel)
private theorem below760 : CheckedBefore 760 :=
  nextEight below752 (by intro k; fin_cases k <;> decide +kernel)
theorem below768 : CheckedBefore 768 :=
  nextEight below760 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
