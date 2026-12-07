import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 02: left arms 49 ≤ a < 59 (475 cases, 82810 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk02 : chunkOK 49 59 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
