import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 03: left arms 59 ≤ a < 67 (452 cases, 80816 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk03 : chunkOK 59 67 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
