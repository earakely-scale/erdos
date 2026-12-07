import ErdosSwarm.Erdos530Gap.Assembly
import ErdosSwarm.Erdos530Gap96.Data

/-!
# Fingerprints at deficit `2/25` for Erdős #530

Phal and Gemini's sampling argument (Lemma 4.4) bounds the extension by the
seed size plus the number of exceptional points. Section 5 of
`experiments/erdos530/upper-large-deficit/NOTES.md` uses this argument with
`R = 25/2` and `s = 2400`. The fingerprint count uses only the size of the sample.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap

/-- A seed with fewer than `4800 σ √M` exceptional points has a fingerprint
whose extension covers it and has size at most `width * √M`. -/
theorem exists_fingerprint_96 {M : ℕ} {S : Finset ℕ} (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma)
    (hE : ((exceptional M sigma S).card : ℝ) < 4800 * sigma * Real.sqrt M) :
    ∃ T ∈ fingerprints96 M, T ⊆ S ∧ S ⊆ extension M T := by
  obtain ⟨T, hTS, hTcard, hST, hsize⟩ := exists_fingerprint_le_add_exceptional
    (by norm_num [sigma] : 0 < sigma) (by norm_num [sigma]) hm hS hsid hk
  refine ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS), hTcard, ?_⟩, hTS, hST⟩
  rw [show 4800 * sigma = 384 by norm_num [sigma]] at hE
  change ((extension M T).card : ℝ) ≤ 401 * Real.sqrt M
  linarith only [hsize, hE, Real.sqrt_nonneg (M : ℝ)]

/-- The number of fingerprints at deficit `2/25` is at most `exp (coverLog M sigma)`. -/
theorem fingerprint_count_96 {M : ℕ} (hM : 2 ≤ M) :
    ((fingerprints96 M).card : ℝ) ≤ Real.exp (coverLog M sigma) := by
  apply (fingerprint_count_of_card_le (F := fingerprints96 M) hM
    (by norm_num [sigma] : 0 < sigma) ?_).2
  intro T hT
  obtain ⟨hhost, hcard, _⟩ := mem_filter.mp hT
  exact ⟨mem_powerset.mp hhost, hcard⟩

end ErdosSwarm.Erdos530Gap96
