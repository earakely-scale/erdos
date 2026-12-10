import ErdosSwarm.Erdos530Gap94.Main94

/-!
# Former proof plan for the 47/50 upper bound in Erdős #530

Every lemma of the plan is proved. The library root imports `Main94.lean`, which holds F1
(`scaled_records`), H2 (`host_bounds`), H3 (`host_of_events`) and
`visible_gap_94 : ∀ N, 2 ^ 448 ≤ N → ℓ(N) < (47/50)·√N`, with the statements this file had
at 47e581f. The other briefs are in the root-imported modules of `Erdos530Gap94`; `PLAN.md`
maps each brief to its module. Importing this file exposes those theorems under their plan
names; `lake env lean ErdosSwarm/Erdos530Gap94/Plan.lean` gives no warning.
-/
