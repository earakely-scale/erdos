import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-! In the sharpness colouring for Erdős #780, all edges of each colour after the first
meet a block of `k - 1` points. The lemma below rules out a matching of size `k` in that colour. -/

namespace ErdosSwarm.Erdos780

/-- A finset meeting each of `k` pairwise disjoint finsets has at least `k` points. -/
theorem not_disjoint_family_meeting {α : Type*} [DecidableEq α] (Y : Finset α) (k : ℕ)
    (hY : Y.card < k) (e : Fin k → Finset α) (hmeet : ∀ j, (e j ∩ Y).Nonempty)
    (hd : Pairwise fun a b ↦ Disjoint (e a) (e b)) : False := by
  simp only [Finset.Nonempty, Finset.mem_inter] at hmeet
  choose point hedge hinY using hmeet
  have hinj : Function.Injective point := by
    intro a b heq
    by_contra hne
    exact Finset.disjoint_left.mp (hd hne) (heq ▸ hedge a) (hedge b)
  apply Nat.not_le_of_lt hY
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := Y) point
    (fun j _ ↦ hinY j) hinj.injOn

end ErdosSwarm.Erdos780
