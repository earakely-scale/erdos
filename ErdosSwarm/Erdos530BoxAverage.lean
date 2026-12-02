import ErdosSwarm.Erdos530Box
import ErdosSwarm.Erdos530Spread

/-!
# Translate averaging on a short box (Erdős Problem 530)

Lean version of the short-quotient-interval theorem of
`experiments/erdos530/dense-structured/NOTES.md` §2. On the box of points `x + e*q` with `x < w`
and `e < L`, where `2*(w-1) < q`, a Sidon set `B` of `ZMod (L*w)` pulls back to a Sidon set of
`ZMod (L*q)` (`isSidon_boxPreimage`). Averaging over the translates of `B` then gives, inside any
`D ⊆ ZMod (L*q)`, a Sidon set `T` with `|D ∩ box| * |B| ≤ L * w * |T|`.

* `exists_sidon_subset_of_box`: the averaging statement.
-/

open Finset

namespace ErdosSwarm.Erdos530

/-- If `2*(w-1) < q` and `B` is a Sidon set in `ZMod (L*w)`, then every `D ⊆ ZMod (L*q)` contains
a Sidon set `T` with `(number of box points x + e*q of D) * |B| ≤ L * w * |T|`. -/
theorem exists_sidon_subset_of_box {q w L : ℕ} (hw : 2 * (w - 1) < q)
    (D : Finset (ZMod (L * q))) (B : Finset (ZMod (L * w)))
    (hB : IsSidon (B : Set (ZMod (L * w)))) :
    ∃ T ⊆ D, IsSidon (T : Set (ZMod (L * q))) ∧
      ((univ : Finset (Fin w × Fin L)).filter fun p => boxPoint q p ∈ D).card * B.card
        ≤ L * w * T.card := by
  classical
  rcases Nat.eq_zero_or_pos (L * w) with h0 | hpos
  · -- An empty box: `T = ∅` works.
    have hemp : IsEmpty (Fin w × Fin L) := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · subst h; infer_instance
      · subst h; infer_instance
    refine ⟨∅, empty_subset _, by simp [IsSidon], ?_⟩
    simp [univ_eq_empty]
  · have : NeZero (L * w) := ⟨hpos.ne'⟩
    have hwq : w ≤ q := by omega
    set P := (univ : Finset (Fin w × Fin L)).filter fun p => boxPoint q p ∈ D with hP
    -- Choose the translate `t + B` that meets the images `x + e*w` of the points of `P` most.
    obtain ⟨t, ht⟩ :=
      exists_card_mul_card_le_card_mul_card_filter_sub_mem (P.image (boxPoint w)) B
    rw [ZMod.card, card_image_of_injective _ (boxPoint_injective le_rfl)] at ht
    set B' : Finset (ZMod (L * w)) := B.image (fun x => t + x) with hB'
    have hB'S : IsSidon (B' : Set (ZMod (L * w))) := by
      rw [hB', coe_image]
      exact isSidon_image_add_left t hB
    set Q := P.filter fun p => boxPoint w p ∈ B' with hQ
    refine ⟨Q.image (boxPoint q), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (mem_filter.mp hp).1).2
    · refine Set.IsSidon.subset (isSidon_boxPreimage hw B' hB'S) ?_
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_image.mpr
        ⟨p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    · rw [card_image_of_injective _ (boxPoint_injective hwq)]
      refine ht.trans (Nat.mul_le_mul_left _ ?_)
      rw [filter_image]
      refine card_image_le.trans (card_le_card ?_)
      intro p hp
      obtain ⟨hpP, hpB⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpP, mem_image.mpr ⟨boxPoint w p - t, hpB, add_sub_cancel t _⟩⟩

end ErdosSwarm.Erdos530
