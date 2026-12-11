import ErdosSwarm.Erdos530Gap93.CappedReplay.Below128

/-! Check the capped-arm certificates for left arms 128 through 255. -/

set_option Elab.async false

namespace ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks

private theorem below136 : CheckedBefore 136 :=
  nextEight below128 (by intro k; fin_cases k <;> decide +kernel)
private theorem below144 : CheckedBefore 144 :=
  nextEight below136 (by intro k; fin_cases k <;> decide +kernel)
private theorem below152 : CheckedBefore 152 :=
  nextEight below144 (by intro k; fin_cases k <;> decide +kernel)
private theorem below160 : CheckedBefore 160 :=
  nextEight below152 (by intro k; fin_cases k <;> decide +kernel)
private theorem below168 : CheckedBefore 168 :=
  nextEight below160 (by intro k; fin_cases k <;> decide +kernel)
private theorem below176 : CheckedBefore 176 :=
  nextEight below168 (by intro k; fin_cases k <;> decide +kernel)
private theorem below184 : CheckedBefore 184 :=
  nextEight below176 (by intro k; fin_cases k <;> decide +kernel)
private theorem below192 : CheckedBefore 192 :=
  nextEight below184 (by intro k; fin_cases k <;> decide +kernel)
private theorem below200 : CheckedBefore 200 :=
  nextEight below192 (by intro k; fin_cases k <;> decide +kernel)
private theorem below208 : CheckedBefore 208 :=
  nextEight below200 (by intro k; fin_cases k <;> decide +kernel)
private theorem below216 : CheckedBefore 216 :=
  nextEight below208 (by intro k; fin_cases k <;> decide +kernel)
private theorem below224 : CheckedBefore 224 :=
  nextEight below216 (by intro k; fin_cases k <;> decide +kernel)
private theorem below232 : CheckedBefore 232 :=
  nextEight below224 (by intro k; fin_cases k <;> decide +kernel)
private theorem below240 : CheckedBefore 240 :=
  nextEight below232 (by intro k; fin_cases k <;> decide +kernel)
private theorem below248 : CheckedBefore 248 :=
  nextEight below240 (by intro k; fin_cases k <;> decide +kernel)
theorem below256 : CheckedBefore 256 :=
  nextEight below248 (by intro k; fin_cases k <;> decide +kernel)

end ErdosSwarm.Erdos530Gap93.CappedReplay.Blocks
