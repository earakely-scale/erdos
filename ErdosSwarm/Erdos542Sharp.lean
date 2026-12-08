import FormalConjectures.ErdosProblems.«542»

/-!
# Sharpness of the reciprocal-sum bound in Erdős problem 542

The three pairwise least common multiples of `2, 3, 5` are `6, 10, 15`.
-/

namespace ErdosSwarm.Erdos542

/-- The lcm-free set `{2, 3, 5}` attains the reciprocal sum `31 / 30` at `n = 5`. -/
theorem sharp : type_of% @_root_.Erdos542.erdos_542.variants.sharp := by
  refine ⟨⟨by decide, ?_⟩, by norm_num⟩
  simp only [Set.Pairwise, Finset.mem_coe]
  decide

end ErdosSwarm.Erdos542
