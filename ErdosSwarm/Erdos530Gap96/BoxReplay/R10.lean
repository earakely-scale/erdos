import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 10: left arms 110 ≤ a < 121 (319 cases, 77990 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk10 : chunkOK 110 121 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
