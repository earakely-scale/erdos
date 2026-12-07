import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 04: left arms 67 ≤ a < 74 (448 cases, 81774 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk04 : chunkOK 67 74 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
