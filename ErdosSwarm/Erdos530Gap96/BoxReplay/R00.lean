import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 00: left arms 0 ≤ a < 36 (507 cases, 82747 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk00 : chunkOK 0 36 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
