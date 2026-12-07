import ErdosSwarm

/-!
# Root-import checks for `Erdos530Gap96/Main96.lean` (24/25 at `N ≥ 2^1024`)

Each `example` below states a theorem of the former `Erdos530Gap96/Plan.lean` (at 0a9855d,
the head before Main96) with its binders and conclusion copied verbatim (only `theorem <name>`
is replaced by `example`), in Plan.lean's namespace, `open`s and options, and closes it with
the theorem exported from the library root. Run: `lake env lean
experiments/erdos530/plan-96/CheckMain96.lean`.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (leaves adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (IndepTail indepTail_holds)

noncomputable section

set_option exponentiation.threshold 1024

-- W7 (Plan.lean `graph_width_96`).
open scoped Classical in
example {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {lam : ℝ} (hlam0 : 1 / 1000 ≤ lam) (hlam1 : lam ≤ sigma)
    (hα : (1 - lam - recFrac) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (G.induce (U : Set ℕ)).indepNum + 25 / 2 * lam * Real.sqrt M :=
  graph_width_96 hm hU hn hdeg hquads hlam0 hlam1 hα

-- T4 (Plan.lean `large_sidon_probability_96`, with the plan's hypotheses).
example (hcover : Cover96) (htail : IndepTail)
    (hpair : PairTail96) {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 :=
  large_sidon_probability_96 hcover htail hpair hm

-- T4 with the plan's hypotheses discharged.
example {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 :=
  large_sidon_probability_96_holds hm

-- Target (Plan.lean `visible_gap_96`).
example :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N :=
  visible_gap_96

-- The hypotheses of `Width.lean` and `Large.lean` are now theorems.
example : DistancePacking96 := fun hm hU hn hS hind hB hdeg hquads hH hBJ =>
  distance_packing hm hU hn hS hind hB hdeg hquads hH hBJ
example : GraphWidth96 := fun hm hU hn hdeg hquads _ hlam0 hlam1 hα =>
  graph_width_96 hm hU hn hdeg hquads hlam0 hlam1 hα

end

end ErdosSwarm.Erdos530Gap96

-- The criterion's form, outside the namespace.
example : ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap96.visible_gap_96

#print axioms ErdosSwarm.Erdos530Gap96.graph_width_96
#print axioms ErdosSwarm.Erdos530Gap96.large_sidon_probability_96
#print axioms ErdosSwarm.Erdos530Gap96.large_sidon_probability_96_holds
#print axioms ErdosSwarm.Erdos530Gap96.visible_gap_96
