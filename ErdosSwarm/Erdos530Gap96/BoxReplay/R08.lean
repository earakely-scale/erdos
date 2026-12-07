import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 08: left arms 93 ≤ a < 101 (380 cases, 82492 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk08 : chunkOK 93 101 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
