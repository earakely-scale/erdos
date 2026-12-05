import ErdosSwarm.Erdos530Gap75.Main512

/-!
# Former proof plan for the 74/75 upper bound in Erdős #530

Every lemma of the plan is proved. The library root imports `Main75.lean`
(`cover75`, `visible_gap_75_720` at `N ≥ 2^720`) and `Main512.lean`
(`cover75At512`, `visible_gap_75 : ∀ N, 2 ^ 512 ≤ N → ℓ(N) < (74/75)·√N`). `PLAN.md` maps
each brief to its module. Importing this file exposes those theorems under their plan
names; `lake env lean ErdosSwarm/Erdos530Gap75/Plan.lean` gives no warning.

The plan's last open lemma, the three-pass cover `three_pass_cover` (briefs C0–C6), has no
copy: it is replaced by the one-pass cover at the fixed level `2^48`,
`FixedLevel.fixed_level_cover : Charging P → MissingEnergy → SeedLower P → Cover75At512`
(`FixedCover.lean`), which has the same statement. Its paper proof is
`experiments/erdos530/upper-fixed-level/NOTES.md`.
-/
