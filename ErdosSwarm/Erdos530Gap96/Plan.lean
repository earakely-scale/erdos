import ErdosSwarm.Erdos530Gap96.Main96

/-!
# Former proof plan for the 24/25 upper bound in Erdős #530

Every lemma of the plan is proved. The library root imports `Main96.lean`, which exports
`graph_width_96` (W7), `large_sidon_probability_96` (T4) and
`visible_gap_96 : ∀ N, 2 ^ 1024 ≤ N → ℓ(N) < (24/25)·√N`; it also lists the changes from
the paper's finite calculation. `PLAN.md` maps each brief to its module. Importing this file
exposes those theorems under their plan names; `lake env lean ErdosSwarm/Erdos530Gap96/Plan.lean`
gives no warning.

`Main96.lean` keeps the plan's statement of T4 (with the hypotheses `Cover96`, `IndepTail`
and `PairTail96`) and adds `large_sidon_probability_96_holds`, which supplies them
(`cover96`, `Erdos530Gap78.indepTail_holds`, `pair_tail_96`) and has only `2^512 ≤ √M`.
-/
