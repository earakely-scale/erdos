import ErdosSwarm.Erdos530Gap96.Fingerprint
import ErdosSwarm.Erdos530Gap96.InitialRow

/-!
# An outer cover for Sidon sets at deficit `2/25`

The containers are the one-step extensions of the fingerprints from Phal and Gemini's
Lemma 4.4, specialized to the row of `experiments/erdos530/upper-large-deficit/NOTES.md` §5.
If a fingerprint lies in a Sidon set, each point of that set can be added to the fingerprint
while preserving the Sidon property. Thus the same container covers the whole set even when
the fingerprint was obtained from a smaller seed.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap

set_option exponentiation.threshold 1024 in
/-- The extensions of the fingerprints at deficit `2/25` cover every Sidon set of
cardinality at least `seedSize M sigma` in the host. -/
theorem cover96 : Cover96 := by
  classical
  intro M hm
  have hscale : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M :=
    le_trans (by norm_num [sigma]) hm
  have hM : 2 ≤ M := by
    by_contra! h
    interval_cases M <;> norm_num at hm
  refine ⟨(fingerprints96 M).image (extension M),
    (Nat.cast_le.mpr card_image_le).trans (fingerprint_count_96 hM), ?_, ?_⟩
  · intro C hC
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hC
    exact ⟨filter_subset _ _, (mem_filter.mp hT).2.2⟩
  · intro S hS hsid hk
    obtain ⟨S₀, h₀, hk₀⟩ := exists_subset_card_eq hk
    have hhost := h₀.trans hS
    have hsid₀ := Set.IsSidon.subset hsid h₀
    obtain ⟨T, hT, hT₀, -⟩ := exists_fingerprint_96 hscale hhost hsid₀ hk₀
      (exceptional_card_96 hscale hhost hsid₀ hk₀)
    refine ⟨extension M T, mem_image_of_mem _ hT, fun x hx => ?_⟩
    exact mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx (hT₀.trans h₀))⟩

end ErdosSwarm.Erdos530Gap96
