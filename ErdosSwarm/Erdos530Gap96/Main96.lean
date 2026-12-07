import ErdosSwarm.Erdos530Gap78.Assembly
import ErdosSwarm.Erdos530Gap96.Cover
import ErdosSwarm.Erdos530Gap96.Discard
import ErdosSwarm.Erdos530Gap96.Host
import ErdosSwarm.Erdos530Gap96.Large
import ErdosSwarm.Erdos530Gap96.PairTail
import ErdosSwarm.Erdos530Gap96.TwoTent
import ErdosSwarm.Erdos530Gap96.Width

/-!
# The 24/25 upper bound for Erdős #530 at `N ≥ 2^1024`

The paper proof is `experiments/erdos530/upper-deletion-sharper/NOTES.md`, Theorem 1 and
§§2–5 ("Finite calculation for 24/25"). Its outer cover is the fixed `2/25` row of
`experiments/erdos530/upper-large-deficit/NOTES.md` (§§4–5, `R = 25/2`, `s = 2400`).
`PLAN.md` maps each lemma of the plan to the imported module that proves it. This module
assembles them:

* W7, the terminal width `graph_width_96`, from W3 (`distance_packing`, `Discard.lean`) and
  W5 (`two_tent`, `TwoTent.lean`) by `graph_width_96_of_parts` (`Width.lean`);
* T4, the large event `large_sidon_probability_96`, from W7 by
  `large_sidon_probability_96_of_width` (`Large.lean`), with the plan's hypotheses;
  `large_sidon_probability_96_holds` supplies them: A4 (`cover96`, `Cover.lean`), the accepted
  tilted tail `Erdos530Gap78.indepTail_holds` (`Assembly.lean`) and T1 (`pair_tail_96`,
  `PairTail.lean`);
* the target `visible_gap_96` from T4 and T2/T5 (`host96_bounds`,
  `visible_gap_96_of_large`, `Host.lean`).

W3 (`distance_packing`) uses W1 (`rep_bounds`, `RepBounds.lean`), W2 (`prog_bound`,
`Progressions.lean`), W3a (`packed_heavy_list_of_common_hits`, `HeavyPacking.lean`) and the
common-hit bound (`card_hits_inter_le_multBound`, `CommonHits.lean`); W5 (`two_tent`) uses the
kernel-checked box certificate (`BoxReplay.lean`, data `experiments/erdos530/grid-certificate-96/`).

Changes from the paper's finite calculation (§5), each discussed in `PLAN.md`:

* the refinement uses the **fixed** level `2^46` (the paper's `⌊2^46 y^(1/16)⌋` at `y = 1`).
  Every error term of (12) still decreases in `m`, and the accepted level-generic lemmas
  `leaf_count_of_level` and `fixed_card_le_of_level` give the count and the record bound;
* the record bound is `18·401/2^46 · m` (`fixed_card_le_of_level` with `ρ = 18/2^46`) instead
  of `32·401/2^46 · m`;
* the upper bound on `α` is the accepted `(1 + 52 m^(-1/8)) m` of
  `card_le_of_few_additiveQuadruples` instead of `(1 + 10⁻⁶) m`;
* the concentration step is the accepted tilted tail `IndepTail` (tilt `101/100`), not the
  bounded-differences bound of the paper, and the deletion probability is
  `δ = 163/2000 < 1 − (23/24)²` with the Hoeffding host `M = ⌊N/(1 − δ − η)⌋` of the earlier
  assemblies (not the paper's exact-size binomial mode).

This is a bound on `ℓ(N)`; it is not the Formal Conjectures statement of problem 530.
-/

namespace ErdosSwarm.Erdos530Gap96

open MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (IndepTail indepTail_holds)

open scoped Classical in
/-- **W7.** The terminal width (the corollary of §4 at the finite parameters of §5), with
the statement of the plan: `graph_width_96_of_parts` (`Width.lean`) with W3
(`distance_packing`) and W5 (`two_tent`). -/
theorem graph_width_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {lam : ℝ} (hlam0 : 1 / 1000 ≤ lam) (hlam1 : lam ≤ sigma)
    (hα : (1 - lam - recFrac) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (G.induce (U : Set ℕ)).indepNum + 25 / 2 * lam * Real.sqrt M :=
  graph_width_96_of_parts distance_packing two_tent hm hU hn hdeg hquads hlam0 hlam1 hα

/-- **T4.** The large event, with the statement of the plan: the union over `cover96` and its
leaves (B1–B4, W7), bounded by `IndepTail` and `PairTail96`. This is
`large_sidon_probability_96_of_width` (`Large.lean`) with W7 = `graph_width_96`. -/
theorem large_sidon_probability_96 (hcover : Cover96) (htail : IndepTail)
    (hpair : PairTail96) {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 :=
  large_sidon_probability_96_of_width (fun hm hU hn hdeg hquads _ hlam0 hlam1 hα =>
    graph_width_96 hm hU hn hdeg hquads hlam0 hlam1 hα) hcover htail hpair hm

/-- **T4, unconditional.** At `√M ≥ 2^512` the deleted host keeps a Sidon set of size
`seedSize M sigma` with probability below `1/4`: the plan's hypotheses are the accepted
`cover96` (A4), `Erdos530Gap78.indepTail_holds` and `pair_tail_96` (T1). -/
theorem large_sidon_probability_96_holds {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 :=
  large_sidon_probability_96 cover96 indepTail_holds pair_tail_96 hm

set_option exponentiation.threshold 1024 in
/-- **Target.** For every `N ≥ 2^1024`, the largest Sidon subset size guaranteed in every
`N`-element set of reals is strictly less than `(24/25)·√N`. -/
theorem visible_gap_96 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N := fun N hN =>
  visible_gap_96_of_large N hN (large_sidon_probability_96_holds (host96_bounds N hN).2.2.1)

end ErdosSwarm.Erdos530Gap96
