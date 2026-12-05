import ErdosSwarm.Erdos530Gap75.GridCheck
import ErdosSwarm.Erdos530Gap75.GridData75.Format

/-! # One numerical test of the 74/75 grid certificate -/

namespace ErdosSwarm.Erdos530Gap75.GridData75

/-- All rectangles of the part use the same row profiles and a local witness list. -/
def checkPart {entry : Alloc32Row} (p : Profiles entry) (part : List Batch) : Bool :=
  gridCheck75 (profileRadius entry) (profileLast entry) p.left p.right
    (partWitnesses part) (partBlocks part)

end ErdosSwarm.Erdos530Gap75.GridData75
