import Mathlib

/-!
# Agreement sets of entire functions in Erdős Problem 1119
-/

namespace ErdosSwarm.Erdos1119

/-- Two distinct entire functions agree at only countably many points. -/
theorem countable_setOf_eq_of_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfg : f ≠ g) : {z : ℂ | f z = g z}.Countable := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hfg
  have hdiff : AnalyticOnNhd ℂ (f - g) Set.univ := fun z _ => (hf.sub hg).analyticAt z
  have hzeros : {z : ℂ | f z - g z = 0}ᶜ ∈ Filter.codiscrete ℂ :=
    hdiff.preimage_zero_mem_codiscrete (x := w) (sub_ne_zero.mpr hw)
  obtain ⟨hclosed, hdiscrete⟩ := compl_mem_codiscrete_iff.mp hzeros
  simpa only [sub_eq_zero] using hclosed.isLindelof.countable_of_isDiscrete hdiscrete

end ErdosSwarm.Erdos1119
