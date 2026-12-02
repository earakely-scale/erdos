import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Fibre counts for Sidon sets under `ZMod (L * q) → ZMod q` (Erdős Problem 530)

Lean versions of the first proposition of `experiments/erdos530/dense-structured/NOTES.md` §1.
Write `π` for the reduction `ZMod (L * q) → ZMod q`.

* `card_filter_castHom_eq`: every fibre of `π` has exactly `L` points.
* `sidon_card_offDiag_filter_castHom_sub_le`: for a Sidon set `T ⊆ ZMod (L * q)`, at most `L - 1`
  ordered pairs of distinct elements of `T` have a difference with zero projection, and at most
  `L` have a difference with any given nonzero projection.
-/

namespace ErdosSwarm.Erdos530

open Finset

/-- Every fibre of the reduction `ZMod (L * q) → ZMod q` has exactly `L` points: translating by
a lift of `b - a` maps the fibre over `a` injectively into the fibre over `b`, so the `q` fibres
have the same size, and their sizes add up to `L * q`. -/
theorem card_filter_castHom_eq {q L : ℕ} [NeZero q] [NeZero L] (r : ZMod q) :
    ((univ : Finset (ZMod (L * q))).filter fun z =>
      ZMod.castHom (dvd_mul_left q L) (ZMod q) z = r).card = L := by
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  -- `u ↦ (u.val : ZMod (L * q))` is a section of `π`.
  have hsec : ∀ u : ZMod q, π ((u.val : ℕ) : ZMod (L * q)) = u := fun u => by
    simp only [map_natCast, ZMod.natCast_zmod_val]
  -- Translation by a lift of `b - a` maps the fibre over `a` into the fibre over `b`.
  have hle : ∀ a b : ZMod q, ((univ : Finset (ZMod (L * q))).filter fun z => π z = a).card
      ≤ ((univ : Finset (ZMod (L * q))).filter fun z => π z = b).card := by
    intro a b
    refine card_le_card_of_injOn (fun z => z + (((b - a).val : ℕ) : ZMod (L * q))) ?_ ?_
    · intro z hz
      have hz' : π z = a := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_add, hsec, hz', add_sub_cancel]
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  -- The fibres partition `ZMod (L * q)`, and each has the size of the fibre over `r`.
  have hsum : (univ : Finset (ZMod (L * q))).card
      = ∑ b : ZMod q, ((univ : Finset (ZMod (L * q))).filter fun z => π z = b).card :=
    card_eq_sum_card_fiberwise fun z _ => mem_univ (π z)
  rw [sum_congr rfl fun b _ => le_antisymm (hle b r) (hle r b), sum_const, smul_eq_mul,
    card_univ, card_univ, ZMod.card, ZMod.card] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos q) ((mul_comm q L).trans hsum)).symm

/-- For a Sidon set `T ⊆ ZMod (L * q)`, the ordered pairs of distinct elements of `T` whose
difference projects to `r` number at most `L`, and at most `L - 1` when `r = 0`: the difference
map is injective on ordered pairs of distinct elements of a Sidon set, and it sends these pairs
to nonzero points of the fibre over `r`, which has `L` points and contains `0` exactly when
`r = 0`. -/
theorem sidon_card_offDiag_filter_castHom_sub_le {q L : ℕ} [NeZero q] [NeZero L]
    (T : Finset (ZMod (L * q))) (hT : IsSidon (T : Set (ZMod (L * q)))) (r : ZMod q) :
    (T.offDiag.filter fun p =>
      ZMod.castHom (dvd_mul_left q L) (ZMod q) (p.1 - p.2) = r).card
        ≤ if r = 0 then L - 1 else L := by
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  have hle : (T.offDiag.filter fun p => π (p.1 - p.2) = r).card
      ≤ (((univ : Finset (ZMod (L * q))).filter fun z => π z = r).erase 0).card := by
    refine card_le_card_of_injOn (fun p => p.1 - p.2) ?_ ?_
    · intro p hp
      obtain ⟨hp, hpr⟩ := mem_filter.mp hp
      exact mem_erase.mpr
        ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2, mem_filter.mpr ⟨mem_univ _, hpr⟩⟩
    · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp (mem_filter.mp (mem_coe.mp hab)).1
      obtain ⟨hc, hd, _⟩ := mem_offDiag.mp (mem_filter.mp (mem_coe.mp hcd)).1
      rcases hT a ha c hc d hd b hb (sub_eq_sub_iff_add_eq_add.mp heq) with h | h
      · exact Prod.ext h.1 h.2.symm
      · exact (hne h.1).elim
  split_ifs with hr
  · have h0 : (0 : ZMod (L * q)) ∈ (univ : Finset (ZMod (L * q))).filter fun z => π z = r :=
      mem_filter.mpr ⟨mem_univ _, by rw [map_zero, hr]⟩
    rwa [card_erase_of_mem h0, card_filter_castHom_eq r] at hle
  · exact hle.trans ((card_erase_le).trans (card_filter_castHom_eq r).le)

end ErdosSwarm.Erdos530
