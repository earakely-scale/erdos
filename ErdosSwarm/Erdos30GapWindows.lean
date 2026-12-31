import ErdosSwarm.Erdos30CyclicGap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose

/-!
# Empty translates of a cyclic interval

Each clockwise gap of length g contributes exactly g - L starting points (natural subtraction)
for which the following L residues are empty. For Sidon sets the gap lengths have no repetitions.
This gives the support count used in interpolation arguments for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (L : ℕ)

/-- Starts x for which x+1 through x+L all lie outside S, cyclically. -/
def gapWindows : Finset (ZMod m) :=
  univ.filter fun x => ∀ t ∈ Ioc 0 L, x + (t : ZMod m) ∉ S

/-- Locate each empty window in a gap from a to b, allowing the start x to equal a. -/
theorem mem_gapWindows_iff (hk : 2 ≤ S.card) (x : ZMod m) :
    x ∈ gapWindows S L ↔
      ∃ a ∈ S, ∃ b ∈ S, b ≠ a ∧
        (∀ c ∈ S, c ≠ a → (b - a).val ≤ (c - a).val) ∧
        ∃ j : ℕ, j + L < (b - a).val ∧ x = a + j := by
  classical
  simp only [gapWindows, mem_filter, mem_univ, true_and, mem_Ioc]
  constructor
  · intro hx
    obtain ⟨a, ha, hlast⟩ := S.exists_min_image (fun c => (x - c).val)
      (card_pos.mp (by omega))
    obtain ⟨b, hb, hnext⟩ := (S.erase a).exists_min_image (fun c => (c - a).val)
      (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    have hxb : (x - a).val < (b - a).val := by
      by_contra! hle
      have h := hlast b hb
      rw [← sub_sub_sub_cancel_right x b a, ZMod.val_sub hle] at h
      have := ZMod.val_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have hdist : (b - x).val = (b - a).val - (x - a).val := by
      rw [← sub_sub_sub_cancel_right b x a, ZMod.val_sub hxb.le]
    refine ⟨a, ha, b, hb, hne, fun c hc hca => hnext c (mem_erase.mpr ⟨hca, hc⟩),
      (x - a).val, ?_, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    by_contra! hle
    apply hx (b - x).val ⟨by omega, by omega⟩
    rwa [ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro ⟨a, _, b, _, _, hmin, j, hj, rfl⟩ t ⟨ht, htL⟩ hmem
    have hval : (a + (j : ZMod m) + (t : ZMod m) - a).val = j + t := by
      rw [add_assoc, add_sub_cancel_left, ← Nat.cast_add, ZMod.val_natCast_of_lt]
      exact lt_trans (by omega : j + t < (b - a).val) (ZMod.val_lt _)
    have hne := sub_ne_zero.mp (ZMod.val_pos.mp (show 0 <
      (a + (j : ZMod m) + (t : ZMod m) - a).val by omega))
    have := hmin _ hmem hne
    omega

/-- Count window starts by the pair consisting of gap length and offset within the gap. -/
theorem card_gapWindows (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    (gapWindows S L).card = ∑ g ∈ cyclicGaps S, (g - L) := by
  classical
  have hex (g : ℕ) (hg : g ∈ cyclicGaps S) :
      ∃ a b : ZMod m, a ∈ S ∧ b ∈ S ∧ b ≠ a ∧ (b - a).val = g ∧
        ∀ c ∈ S, c ≠ a → g ≤ (c - a).val := by
    obtain ⟨a, ha, b, hb, hne, hd, hmin⟩ := mem_cyclicGaps_iff.mp hg
    exact ⟨a, b, ha, hb, hne, hd, hmin⟩
  choose! a b ha hb hne hd hmin using hex
  let T := (cyclicGaps S).sigma fun g => range (g - L)
  have spec (g j : ℕ) : (⟨g, j⟩ : Σ _ : ℕ, ℕ) ∈ T ↔
      g ∈ cyclicGaps S ∧ j + L < g := by
    simp [T, Nat.lt_sub_iff_add_lt]
  have offset {g j k : ℕ} (hg : g ∈ cyclicGaps S) (hj : j + L < g)
      {c : ZMod m} (hc : c ∈ S) (he : a g + j = c + (k : ZMod m)) : j ≤ k := by
    by_contra! hlt
    have hval : (c - a g).val = j - k := by
      rw [show c - a g = ((j - k : ℕ) : ZMod m) by
        rw [Nat.cast_sub hlt.le, sub_eq_sub_iff_add_eq_add, add_comm (j : ZMod m)]
        exact he.symm]
      exact ZMod.val_natCast_of_lt (lt_trans (by omega : j - k < g)
        (cut_of_mem_cyclicGaps hg).2.1)
    have := hmin g hg c hc (sub_ne_zero.mp (ZMod.val_pos.mp (by omega)))
    omega
  have bij : T.card = (gapWindows S L).card := by
    refine card_bij (fun p _ => a p.1 + (p.2 : ZMod m)) ?_ ?_ ?_
    · rintro ⟨g, j⟩ hp
      obtain ⟨hg, hj⟩ := (spec g j).mp hp
      exact (mem_gapWindows_iff S L hk _).mpr ⟨a g, ha g hg, b g, hb g hg, hne g hg,
        by rw [hd g hg]; exact hmin g hg, j, by rw [hd g hg]; exact hj, rfl⟩
    · rintro ⟨g, j⟩ hp ⟨h, k⟩ hp' he
      obtain ⟨hg, hj⟩ := (spec g j).mp hp
      obtain ⟨hh, hklt⟩ := (spec h k).mp hp'
      have heq : j = k := le_antisymm (offset hg hj (ha h hh) he) (offset hh hklt (ha g hg) he.symm)
      subst k
      have haa : a g = a h := add_right_cancel he
      have hgh := hmin g hg (b h) (hb h hh) (haa.symm ▸ hne h hh)
      have hhg := hmin h hh (b g) (hb g hg) (haa ▸ hne g hg)
      rw [haa, hd h hh] at hgh
      rw [← haa, hd g hg] at hhg
      rw [le_antisymm hgh hhg]
    · intro x hx
      obtain ⟨u, hu, v, hv, hvu, hmin', j, hj, rfl⟩ := (mem_gapWindows_iff S L hk x).mp hx
      let g := (v - u).val
      have hg : g ∈ cyclicGaps S := mem_cyclicGaps_iff.mpr ⟨u, hu, v, hv, hvu, rfl, hmin'⟩
      refine ⟨⟨g, j⟩, (spec g j).mpr ⟨hg, hj⟩, ?_⟩
      have hdif : b g - a g = v - u := ZMod.val_injective m (hd g hg)
      rcases hS _ (hb g hg) _ hv _ hu _ (ha g hg)
          (sub_eq_sub_iff_add_eq_add.mp hdif) with h | h
      · exact congrArg (· + (j : ZMod m)) h.2.symm
      · exact absurd h.1 (hne g hg)
  simpa only [T, card_sigma, card_range] using bij.symm

end ErdosSwarm.Erdos30
