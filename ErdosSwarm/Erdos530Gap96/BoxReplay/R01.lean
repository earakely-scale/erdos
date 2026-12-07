import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 01: left arms 36 ≤ a < 49 (468 cases, 78949 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk01 : chunkOK 36 49 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
