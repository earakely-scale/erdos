import ErdosSwarm.Erdos530MomentLayers

/-!
# Erdős #530 and the number of occupied fibres

Summing the pointwise bound from formula (2) of
`experiments/erdos530/lower-method/NOTES.md` over the image of a finite set gives
its counting form. A fibre of size `r` contributes `r * (r - 1)` ordered pairs
of distinct elements with the same image.
-/

namespace ErdosSwarm.Erdos530MomentLayers

open Finset

/-- For every `k`, the layer inequality bounds `2 * k * A.card` by a multiple of
the image size plus the number of ordered pairs of distinct inputs with equal images. -/
theorem two_mul_card_le_layer {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (k : ℕ) :
    2 * k * A.card ≤ k * (k + 1) * (A.image f).card +
      ∑ b ∈ A.image f, (A.filter fun a => f a = b).card * ((A.filter fun a => f a = b).card - 1) := by
  rw [card_eq_sum_card_image f A, mul_sum, card_eq_sum_ones (A.image f), mul_sum]
  simp only [mul_one, ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  exact two_mul_le_layer k _ (card_pos.mpr (filter_nonempty_iff.mpr (mem_image.mp hb)))

end ErdosSwarm.Erdos530MomentLayers
