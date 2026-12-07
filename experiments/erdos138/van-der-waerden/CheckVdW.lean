import ErdosSwarm

/-!
# Check: Erdős #138, `monoAP_guarantee_set_nonempty` (van der Waerden's theorem)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos138/van-der-waerden/CheckVdW.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos138.monoAP_guarantee_set_nonempty :=
  ErdosSwarm.Results.erdos_138_monoAP_guarantee_set_nonempty

-- The same statement, written out token for token as in FC (line 62 of 138.lean), with the
-- set `_root_`-qualified.
example (r k) : (_root_.Erdos138.monoAP_guarantee_set r k).Nonempty :=
  ErdosSwarm.Erdos138.monoAP_guarantee_set_nonempty r k

-- `monoAPNumber_mem`: the van der Waerden number lies in the guarantee set.
example (r k : ℕ) :
    _root_.Erdos138.monoAPNumber r k ∈ _root_.Erdos138.monoAP_guarantee_set r k :=
  ErdosSwarm.Erdos138.monoAPNumber_mem r k

-- Degenerate cases: no colours (`r = 0`) and empty progressions (`k = 0`).
example (k : ℕ) : (_root_.Erdos138.monoAP_guarantee_set 0 k).Nonempty :=
  ErdosSwarm.Erdos138.monoAP_guarantee_set_nonempty 0 k

example (r : ℕ) : (_root_.Erdos138.monoAP_guarantee_set r 0).Nonempty :=
  ErdosSwarm.Erdos138.monoAP_guarantee_set_nonempty r 0

-- `(r, k) = (2, 3)`: some `N` forces a monochromatic 3-term progression in every 2-colouring
-- of `{1, …, N}`; in particular `N = W 3 = monoAPNumber 2 3` does.
example : (_root_.Erdos138.monoAP_guarantee_set 2 3).Nonempty :=
  ErdosSwarm.Erdos138.monoAP_guarantee_set_nonempty 2 3

example : ∀ coloring : Finset.Icc 1 (_root_.Erdos138.W 3) → Fin 2,
    ContainsMonoAPofLength coloring 3 :=
  ErdosSwarm.Erdos138.monoAPNumber_mem 2 3

-- Any number of colours and any length.
example (r k : ℕ) : ∀ coloring : Finset.Icc 1 (_root_.Erdos138.monoAPNumber r k) → Fin r,
    ContainsMonoAPofLength coloring k :=
  ErdosSwarm.Erdos138.monoAPNumber_mem r k

example (r k N : ℕ) :
    N ∈ _root_.Erdos138.monoAP_guarantee_set r k ↔ _root_.Erdos138.monoAPNumber r k ≤ N :=
  ErdosSwarm.Erdos138.mem_monoAP_guarantee_set_iff r k N

-- A two-colouring avoiding k-term progressions certifies a strict lower bound for W(k).
example (k N : ℕ) : N < _root_.Erdos138.W k ↔
    ∃ c : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength c k := by
  simpa only [_root_.Erdos138.monoAP_guarantee_set, Set.mem_ofPred_eq, not_forall, not_le]
    using (ErdosSwarm.Erdos138.mem_monoAP_guarantee_set_iff 2 k N).not.symm

#print axioms ErdosSwarm.Results.erdos_138_monoAP_guarantee_set_nonempty
#print axioms ErdosSwarm.Erdos138.monoAP_guarantee_set_nonempty
#print axioms ErdosSwarm.Erdos138.monoAPNumber_mem
#print axioms ErdosSwarm.Erdos138.mem_monoAP_guarantee_set_iff
