import ErdosSwarm.Erdos30CyclicGap
import ErdosSwarm.Erdos30RuzsaGap

/-!
# The interior of a longest cyclic Sidon gap has exactly one empty translate

Let `g` be the longest clockwise gap of a cyclic Sidon set `S` with at least two elements. A window
of `g - 1` consecutive residues that misses `S` lies inside a gap of length at least `g`, so it is
the interior of a gap of length exactly `g`. Two such gaps would repeat a directed difference, so
there is only one. This is step B of the argument proposed by cx-north-wren in the Erdős #30
discussion (entry 99445).

The second theorem turns a lower bound on the size of every set with exactly one empty translate
into a bound for `h`. This file contains finite statements only.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- Some set of `g - 1` residues, namely `1, …, g - 1`, has exactly one translate disjoint from the
cyclic Sidon set `S`, where `g` is the longest gap of `S`. -/
theorem exists_unique_empty_translate {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) {g : ℕ} (hg : g ∈ cyclicGaps S)
    (hmax : ∀ d ∈ cyclicGaps S, d ≤ g) :
    ∃ T : Finset (ZMod m), T.card + 1 = g ∧
      ∃ z : ZMod m, ∀ x : ZMod m, (∀ t ∈ T, x + t ∉ S) ↔ x = z := by
  classical
  obtain ⟨hpos, hlt, -⟩ := cut_of_mem_cyclicGaps hg
  obtain ⟨a, ha, b, hb, hba, hval, hmin⟩ := mem_cyclicGaps_iff.mp hg
  have hcast {n : ℕ} (hn : n ∈ Ioo 0 g) : ((n : ℕ) : ZMod m).val = n :=
    ZMod.val_natCast_of_lt ((mem_Ioo.mp hn).2.trans hlt)
  refine ⟨(Ioo 0 g).image (Nat.cast : ℕ → ZMod m), ?_, a, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [card_image_of_injOn, Nat.card_Ioo]
    · omega
    · intro i hi j hj hij
      rw [← hcast hi, ← hcast hj]
      exact congrArg ZMod.val hij
  · -- `a'` is the last point of `S` at or before `x`, and `b'` is the next one after `a'`.
    obtain ⟨a', ha', hlast⟩ := S.exists_min_image (fun c => (x - c).val) ⟨a, ha⟩
    obtain ⟨b', hb', hnext⟩ := (S.erase a').exists_min_image (fun c => (c - a').val)
      (card_pos.mp (by rw [card_erase_of_mem ha']; omega))
    obtain ⟨hne, hb'⟩ := mem_erase.mp hb'
    have hd : (b' - a').val ≤ g := hmax _ (mem_cyclicGaps_iff.mpr
      ⟨a', ha', b', hb', hne, rfl, fun c hc hca => hnext c (mem_erase.mpr ⟨hca, hc⟩)⟩)
    have hd0 : 0 < (b' - a').val := ZMod.val_pos.mpr (sub_ne_zero.mpr hne)
    have hxb : (x - a').val < (b' - a').val := by
      by_contra! hle
      have h := hlast b' hb'
      rw [← sub_sub_sub_cancel_right x b' a', ZMod.val_sub hle] at h
      omega
    have hdist : (b' - x).val = (b' - a').val - (x - a').val := by
      rw [← sub_sub_sub_cancel_right b' x a', ZMod.val_sub hxb.le]
    have hfar : g ≤ (b' - x).val := by
      by_contra! hlt'
      refine hx (b' - x) (mem_image.mpr ⟨(b' - x).val, mem_Ioo.mpr ⟨by omega, hlt'⟩, ?_⟩) ?_
      · exact ZMod.natCast_zmod_val _
      · rwa [add_sub_cancel]
    have hxa : x = a' := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))
    have hdiff : b' - a' = b - a := ZMod.val_injective m (by omega)
    rcases hS _ hb' _ hb _ ha _ ha' (sub_eq_sub_iff_add_eq_add.mp hdiff) with h | h
    · exact hxa.trans h.2.symm
    · exact absurd h.1 hne
  · rintro rfl t ht hmem
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have hn' := mem_Ioo.mp hn
    have h := hmin _ hmem fun he => by
      have := hcast hn
      rw [add_eq_left.mp he, ZMod.val_zero] at this
      omega
    rw [add_sub_cancel_left, hcast hn] at h
    omega

/-- If every set with exactly one translate disjoint from `S` has at least `2 * q - 1` elements,
then the longest gap of `S` is at least `2 * q`, and cutting there fits `S` into an interval of
length `m + 1 - 2 * q`. -/
theorem card_le_h_of_unique_empty_translate {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) (q : ℕ)
    (hq : ∀ (T : Finset (ZMod m)) (z : ZMod m),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2 * q ≤ T.card + 1) :
    S.card ≤ _root_.Erdos30.h (m + 1 - 2 * q) := by
  have hnonempty : (cyclicGaps S).Nonempty :=
    card_pos.mp (by rw [(card_sum_cyclicGaps S hS hk).1]; omega)
  obtain ⟨g, hg, hmax⟩ := (cyclicGaps S).exists_max_image id hnonempty
  obtain ⟨T, hT, z, hz⟩ := exists_unique_empty_translate S hS hk hg hmax
  have hle := hq T z hz
  obtain ⟨-, -, t, ht⟩ := cut_of_mem_cyclicGaps hg
  exact card_le_h_of_translate_val_lt S hS t fun x hx => (ht x hx).trans_le (by omega)

end ErdosSwarm.Erdos30
