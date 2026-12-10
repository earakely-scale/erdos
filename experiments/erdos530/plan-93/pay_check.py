"""Print a Lean file comparing Plan.lean's `payNum` with certificate.py's PAY table.

Run from the repository root:
  python3 experiments/erdos530/plan-93/pay_check.py > PayCheck.lean
  lake env lean PayCheck.lean      # prints [] (no mismatching (r, t)) and (193, 136)
"""
import sys
from pathlib import Path

sys.path.insert(0, "experiments/erdos530/upper-slope2")
from certificate import PAY  # noqa: E402

plan = Path("ErdosSwarm/Erdos530Gap93/Plan.lean").read_text().rstrip()
tail = "end ErdosSwarm.Erdos530Gap93"
assert plan.endswith(tail)
rows = ",".join("[" + ",".join(str(int(x)) for x in row) + "]" for row in PAY)
print(plan[: -len(tail)] + f"""namespace PayCheck
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
def pyPay : List (List ℕ) := [{rows}]
#eval ((List.range {PAY.shape[0]}).flatMap fun r => (List.range {PAY.shape[1]}).filterMap fun t =>
  if payNum r t = (pyPay.getD r []).getD t 0 then none else some (r, t)).take 10
#eval (pyPay.length, (pyPay.getD 0 []).length)
end PayCheck

{tail}""")
