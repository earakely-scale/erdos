import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk 09: left arms 101 ≤ a < 110 (351 cases, 80640 nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk09 : chunkOK 101 110 = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
