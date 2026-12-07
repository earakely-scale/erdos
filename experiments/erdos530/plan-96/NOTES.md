# Probes behind `ErdosSwarm/Erdos530Gap96/PLAN.md` (24/25 plan)

These scripts are float and replay probes, not proofs. They support the statements and
estimates of the plan. From the repository root:

~~~sh
python3 -I experiments/erdos530/plan-96/tilt_probe.py           # needs mpmath
python3 -I experiments/erdos530/plan-96/width_error_probe.py    # needs mpmath
C=experiments/erdos530/upper-deletion-sharper/check.py          # needs numpy
python3 -I experiments/erdos530/plan-96/measure_cert.py $C
python3 -I experiments/erdos530/plan-96/slack_probe.py $C
python3 -I experiments/erdos530/plan-96/localize_probe.py $C
~~~

Each `.log` beside a script is its output from 2026-12-06/07.

* **`tilt_probe.py`** evaluates the normalized log of the `IndepTail` bound for
  `δ = 163/2000`, `f = 18·401/2^46` and `λ = max(1/1000, min(2/25, 1 − x))`, for tilts
  1.001–1.02, at `m = 2^512`. It adds the leaf count `ρA(1 − log ρ)` and `coverLog/m`.
* **`width_error_probe.py`** evaluates the left side of (12) of `upper-deletion-sharper` at
  the fixed level `L = 2^46`, for `m = 2^512 … 2^4096` and `R ∈ {25/2, 1000}`. It also checks
  the packing side condition and the lower side `1/50 − 2(σ/12 + 1000f)`.
* **`measure_cert.py`** replays `check_grid` of the paper's checker and keeps the charges. It
  reports the number of vectors and entries, the entries different from `1/12`, those far
  from the ends and centres, the largest entry, and the time.
* **`slack_probe.py`** is the same replay. For every passing block it records the energy slack
  `(n′/12 − 2 − 1/50) − cᵀGc`, and gives its minimum by length range and by the distance of the
  centres from the left end.
* **`localize_probe.py`** takes three long cases. It resets every charge farther than `W`
  nodes from the ends and the centre to `1/12` during the iteration, and tests both
  inequalities of (10).

The A1-0 outer-cover certificate at deficit `2/25` checks all 65 translated centres.
The accompanying exact replay recovers the published five-tent squared margin of
8702.905. [Certificate, proof and reproduction commands](initial-row/README.md)
