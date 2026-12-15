import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Card

/-!
# Counting component starts and internal edges on a cycle

Orient each step of `ZMod n` from `i` to `i + 1`. Each vertex of `S` is the endpoint
of one step. If its predecessor lies outside `S`, the step starts a component. If its
predecessor lies in `S`, the step is an internal edge. This also counts the full cycle,
where every step is internal.

This is the counting identity in §4 of `experiments/erdos530/upper-marginal-sharp/cmax/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530CycleComponents

theorem card_eq_starts_add_edges {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    S.card = (Finset.univ.filter (fun i => i ∉ S ∧ i + 1 ∈ S)).card
      + (Finset.univ.filter (fun i => i ∈ S ∧ i + 1 ∈ S)).card := by
  let incoming := Finset.univ.filter (fun i : ZMod n => i + 1 ∈ S)
  calc
    S.card = incoming.card := by
      symm
      exact Finset.card_equiv (Equiv.addRight 1) (fun i => by simp [incoming])
    _ = _ := by
      simpa only [incoming, Finset.filter_filter, not_not, and_comm] using
        (Finset.card_filter_add_card_filter_not (s := incoming) (fun i => i ∉ S)).symm

end ErdosSwarm.Erdos530CycleComponents
