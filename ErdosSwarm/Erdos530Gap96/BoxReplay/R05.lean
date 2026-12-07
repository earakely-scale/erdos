import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 05: left arms 74 ≤ a < 80 (403 cases, 75511 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk05 : chunkOK 74 80 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
