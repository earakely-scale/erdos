import ErdosSwarm.Erdos138VdW

/-!
# The first two van der Waerden numbers for two colours

In a three-point interval, two points share a colour and form a two-term progression.
A two-point interval admits an injective colouring.
-/

namespace ErdosSwarm.Erdos138

/-- One point guarantees a monochromatic singleton. -/
theorem monoAPNumber_two_one : type_of% @_root_.Erdos138.monoAPNumber_two_one := by
  apply le_antisymm
  · apply (mem_monoAP_guarantee_set_iff 2 1 1).mp
    intro coloring
    let x : Finset.Icc 1 1 := ⟨1, by decide⟩
    exact ⟨coloring x, {x}, by simp, by simp⟩
  · apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    obtain ⟨_, s, hs, _⟩ := (mem_monoAP_guarantee_set_iff 2 1 0).mpr h (fun _ => 0)
    obtain ⟨a, ha⟩ := Set.IsAPOfLength.one.mp hs
    obtain ⟨x, _, _⟩ : a ∈ Subtype.val '' s := by simp [ha]
    have hx := Finset.mem_Icc.mp x.property
    omega

/-- Three points guarantee a monochromatic pair for two colours. -/
theorem monoAPNumber_two_two : type_of% @_root_.Erdos138.monoAPNumber_two_two := by
  apply le_antisymm
  · apply (mem_monoAP_guarantee_set_iff 2 2 3).mp
    intro coloring
    obtain ⟨a, b, hab, hcolor⟩ := Fintype.exists_ne_map_eq_of_card_lt coloring (by decide)
    refine ⟨coloring a, {a, b}, ?_, by simp [hcolor]⟩
    rw [Set.image_pair]
    rcases lt_or_gt_of_ne hab with h | h
    · exact Nat.isAPOfLength_pair h
    · rw [Set.pair_comm]
      exact Nat.isAPOfLength_pair h
  · apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    let color : Finset.Icc 1 2 ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
    obtain ⟨c, s, hs, hcolor⟩ := (mem_monoAP_guarantee_set_iff 2 2 2).mpr h color
    have hsub : s.Subsingleton := fun a ha b hb =>
      color.injective ((hcolor a ha).trans (hcolor b hb).symm)
    have hle := Set.encard_le_one_iff_subsingleton.mpr (hsub.image Subtype.val)
    rw [← ENat.card_coe_set_eq, hs.card] at hle
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hle

end ErdosSwarm.Erdos138
