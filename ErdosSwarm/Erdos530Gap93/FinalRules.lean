import ErdosSwarm.Erdos530Gap93.FinalCensus
import ErdosSwarm.Erdos530Gap93.FinalPrefix
import ErdosSwarm.Erdos530Gap93.FinalRecord
import ErdosSwarm.Erdos530Gap93.FinalReps
import ErdosSwarm.Erdos530Gap93.SidonPath

/-!
# Final refinement rules for the 93/100 bound in Erdős #530

Lemma 5 of `experiments/erdos530/upper-slope-threshold/NOTES.md` uses the thresholds
`(L, 2L, 8L², 16L², 1024L³)`. The prefix insertion counts give its record bound (4)
through `final_record_of_counts`. Together with the Sidon path, deterministic replay
and terminal counting bounds, this gives the seven fields used in the width and
probability estimates.
-/

namespace ErdosSwarm.Erdos530Gap93

/-- Threshold Lemma 5 in the form required by the 93/100 plan. -/
theorem final_rules : FinalRules where
  path := final_path
  record := final_record_of_counts final_prefix_counts
  replay := final_replay
  degree := final_degree
  reps := final_reps
  quadruples := final_quadruples
  progressions := final_progressions

end ErdosSwarm.Erdos530Gap93
