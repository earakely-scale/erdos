import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 11: left arms 121 ≤ a < 144 (276 cases, 73140 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk11 : chunkOK 121 144 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
