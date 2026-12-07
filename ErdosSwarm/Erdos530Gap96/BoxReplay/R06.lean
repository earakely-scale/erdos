import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 06: left arms 80 ≤ a < 86 (369 cases, 72390 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk06 : chunkOK 80 86 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
