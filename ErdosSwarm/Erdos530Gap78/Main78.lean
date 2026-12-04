import ErdosSwarm.Erdos530Gap78.Main89
import ErdosSwarm.Erdos530Gap78.Refined
import ErdosSwarm.Erdos530Gap78.WindowTransfer

/-!
# The 77/78 upper bound for Erdős #530

For `N ≥ 2 ^ 720`, the largest Sidon subset size guaranteed in every `N`-element set of
reals is strictly less than `(77 / 78) * Real.sqrt N`. `ℓ(N)` is the Formal Conjectures
function `Erdos530FC.ell`, the function of `Erdos530Gap103.visible_gap_103` and of
`visible_gap_89`.

`Assembly.lean` proves the bound from the `K = 7` cover and five stage-2 statements
(`visible_gap_78_of_parts`). Here each of them is the theorem of its own module, so the
result is unconditional:

* the cover: `cover_7_of_inputs` (`Cover.lean`) applied to `coverInputs` (`Main89.lean`:
  `second_occurrence`, `missing_energy`, `seed_lower`; the last one rests on the
  kernel-checked grid certificate `GridData78/`);
* `IndepTail`: `indepTail_holds` (`Assembly.lean`, from `indep_tail` in `IndepTail.lean`);
* `RefinedCount`, `RefinedLeaf`: `refined_count`, `refined_leaf` (`Refined.lean`);
* `GraphSize96`: `graphSize96_holds` (`WindowTransfer.lean`: the window transfer
  `windowTransfer_holds` and the selection `graph_size_96_of_transfer` of `Selection.lean`);
* `PairTail78`: `pairTail78_holds` (`Assembly.lean`, from `pair_tail_78` in
  `Parameters.lean`).

The paper proof is `experiments/erdos530/upper-smaller-k2/NOTES.md` (Theorems 1–2, the
`R = 32` row), with the tail taken from the graph exponential moment of
`experiments/erdos530/upper-threshold/NOTES.md` §5; `PLAN.md` in this folder maps each step
to its module. The smaller thresholds of those notes are not formalised here.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

/-- **Brief B3.** Theorem 5 (7) of `experiments/erdos530/upper-deletion-constant/NOTES.md`,
with its statement written out: a large independent set forces a small vertex set. The
hypotheses are the conclusions of the accepted `leaf_census` at level `L = ⌈m^(5/32)⌉` for a
container of size at most `2m`. -/
theorem graph_size_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ Erdos530Gap.host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    {lam : ℝ} (hlam0 : 4 / 10 ^ 6 ≤ lam) (hlam1 : lam ≤ 1 / 100)
    (hα : (1 - lam) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (1 + 96 * lam) * Real.sqrt M :=
  graphSize96_holds hm hU hn hedges hquads hlam0 hlam1 hα

set_option exponentiation.threshold 1024 in
/-- **The 77/78 bound.** The finite Sidon upper bound for the real-set function
`Erdos530FC.ell`: `ℓ(N) < (77/78)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_78 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N :=
  fun N hN =>
    visible_gap_78_of_parts (fun hm => cover_7_of_inputs coverInputs hm) indepTail_holds
      @refined_count @refined_leaf graphSize96_holds pairTail78_holds N hN

end

end ErdosSwarm.Erdos530Gap78
