import ErdosSwarm.Erdos530SymbolSpace
import ErdosSwarm.WeakSidon
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Sidon representatives from a cubic in characteristic two

The graph of `x ↦ x³` has distinct sums of unordered pairs of distinct points.
Every double in the field plane is zero. In a source with injective doubling, the
source equality distinguishes the doubles after one representative is chosen per cell.
The vertical translates partition the finite plane, so one of them meets at least
`|g(B)| / |F|` occupied cells.

This formalizes the plane-map assertion of Theorem 2 in
`experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`. The real
corollary also uses the odd-characteristic parabola in `Erdos530PrimeField`, following
Proposition 7.2 of the October 2026 sidon-palomar report. `Erdos530BinaryProjection`
formalizes Theorem 1 on projection occupancy. The asymptotic bounds have paper proofs.
-/

namespace ErdosSwarm.Erdos530BinaryCubic

open Finset Erdos530SymbolSpace

variable {F : Type*} [Field F] [CharP F 2]

private theorem cube_add (a b : F) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 + (a * b) * (a + b) := by
  rw [pow_succ (a + b) 2, CharTwo.add_sq]
  ring

/-- On each vertical translate, the nonzero sum of the abscissas and the sum of
their cubes determine their product, hence the unordered pair of points. -/
theorem cubic_translate_isWeakSidon (s : F) :
    IsWeakSidon (Set.range fun x : F => (x, x ^ 3 + s)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hab _ heq
  have hs : a + b = c + d := congrArg Prod.fst heq
  have hy : (a ^ 3 + s) + (b ^ 3 + s) = (c ^ 3 + s) + (d ^ 3 + s) :=
    congrArg Prod.snd heq
  have hcubes : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := by linear_combination hy
  have hne : a + b ≠ 0 := fun h =>
    hab (congrArg (fun x : F => (x, x ^ 3 + s)) (CharTwo.add_eq_zero.mp h))
  have hprod : a * b = c * d := by
    apply mul_right_cancel₀ hne
    have he : (a + b) ^ 3 = (c + d) ^ 3 := congrArg (fun u : F => u ^ 3) hs
    rw [cube_add, cube_add, ← hs, ← hcubes] at he
    exact add_left_cancel he
  have hroot : (a - c) * (a - d) = 0 := by linear_combination a * hs - hprod
  rcases mul_eq_zero.mp hroot with h | h
  · obtain rfl := sub_eq_zero.mp h
    obtain rfl := add_left_cancel hs
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := sub_eq_zero.mp h
    obtain rfl := add_left_cancel (hs.trans (add_comm _ _))
    exact Or.inr ⟨rfl, rfl⟩

/-- The graph of the cubic is weak Sidon over every field of characteristic two. -/
theorem cubic_isWeakSidon : IsWeakSidon (Set.range fun x : F => (x, x ^ 3)) := by
  simpa only [add_zero] using cubic_translate_isWeakSidon (0 : F)

/-- Any injective choice of representatives with weak Sidon labels in characteristic
two is strict Sidon when source doubles determine their summands. -/
theorem isSidon_of_weakSidon_labels {α R : Type*} [AddCommMonoid α] [Ring R] [CharP R 2]
    (hdbl : Function.Injective fun a : α => a + a) (S : Finset α) (g : α → R)
    (hg : PreservesSums S (fun a => g a.val)) (hinj : Set.InjOn g S)
    {T : Set R} (hmap : Set.MapsTo g S T) (hT : IsWeakSidon T) : IsSidon (S : Set α) := by
  intro a ha c hc b hb d hd hsum
  have he : g a + g b = g c + g d := hg ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hsum
  by_cases hzero : g a + g b = 0
  · obtain rfl := hinj ha hb (CharTwo.add_eq_zero.mp hzero)
    obtain rfl := hinj hc hd (CharTwo.add_eq_zero.mp (he.symm.trans hzero))
    exact Or.inl ⟨hdbl hsum, hdbl hsum⟩
  · have hcd : g c + g d ≠ 0 := he ▸ hzero
    rcases hT _ (hmap ha) _ (hmap hb) _ (hmap hc) _ (hmap hd)
        (CharTwo.add_eq_zero.not.mp hzero) (CharTwo.add_eq_zero.not.mp hcd) he with h | h
    · exact Or.inl ⟨hinj ha hc h.1, hinj hb hd h.2⟩
    · exact Or.inr ⟨hinj ha hd h.1, hinj hb hc h.2⟩

/-- Partition the occupied cells by the vertical offset of their cubic. Choosing one
source representative for each cell of a largest part gives a strict Sidon subset. -/
theorem exists_sidon_subset_of_plane_map [Fintype F] [DecidableEq F]
    {α : Type*} [AddCommMonoid α] (hdbl : Function.Injective fun a : α => a + a)
    (B : Finset α) (g : α → F × F) (hg : PreservesSums B (fun a => g a.val)) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ (B.image g).card ≤ Fintype.card F * S.card := by
  classical
  let offset (z : F × F) := z.2 - z.1 ^ 3
  let cells (s : F) := (B.image g).filter fun z => offset z = s
  obtain ⟨s, _, hmax⟩ := exists_max_image (univ : Finset F) (fun s => (cells s).card) univ_nonempty
  have hcount : (B.image g).card ≤ Fintype.card F * (cells s).card := by
    simpa only [card_univ, Nat.mul_comm] using card_le_mul_card_image_of_maps_to
      (s := B.image g) (fun z _ => mem_univ (offset z)) (cells s).card hmax
  obtain ⟨S, hSB, hinj, hSimg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := g)
    (B : Set α) (cells s) (surjOn_iff_subset_image.mpr (filter_subset _ _))
  have hmap : Set.MapsTo g S (Set.range fun x : F => (x, x ^ 3 + s)) := by
    intro a ha
    have hz : g a ∈ cells s := hSimg ▸ mem_image_of_mem g ha
    have hy : (g a).2 - (g a).1 ^ 3 = s := (mem_filter.mp hz).2
    exact ⟨(g a).1, Prod.ext rfl (by linear_combination -hy)⟩
  have hcard : (cells s).card = S.card := by rw [← hSimg, card_image_of_injOn hinj]
  refine ⟨S, hSB, isSidon_of_weakSidon_labels hdbl S g ?_ hinj hmap
    (cubic_translate_isWeakSidon s), hcard ▸ hcount⟩
  intro a b c d he
  exact hg ⟨a, hSB a.2⟩ ⟨b, hSB b.2⟩ ⟨c, hSB c.2⟩ ⟨d, hSB d.2⟩ he

/-- The binary symbol-space interface also allows labels defined only on `B`. -/
theorem exists_sidon_subset_of_plane_labels [Fintype F] [DecidableEq F]
    {α : Type*} [AddCommMonoid α] (hdbl : Function.Injective fun a : α => a + a)
    (B : Finset α) (g : B → F × F) (hg : PreservesSums B g) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ (univ.image g).card ≤ Fintype.card F * S.card := by
  classical
  let f (a : α) : F × F := if ha : a ∈ B then g ⟨a, ha⟩ else 0
  have hf (a : B) : f a = g a := dif_pos a.2
  obtain ⟨S, hSB, hsid, hcard⟩ := exists_sidon_subset_of_plane_map hdbl B f
    (fun a b c d he => by simpa only [hf] using hg a b c d he)
  refine ⟨S, hSB, hsid, (card_le_card ?_).trans hcard⟩
  intro z hz
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨a, a.2, hf a⟩

omit [CharP F 2] in
/-- For a finite real source the cubic and parabola give the same bound in every
finite field. -/
theorem exists_sidon_subset_real_of_plane_map [Fintype F] [DecidableEq F]
    (B : Finset ℝ) (g : ℝ → F × F) (hg : PreservesSums B (fun a => g a.val)) :
    ∃ S ⊆ B, IsSidon (S : Set ℝ) ∧ (B.image g).card ≤ Fintype.card F * S.card := by
  by_cases htwo : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
    apply exists_sidon_subset_of_plane_map _ B g hg
    simpa only [two_nsmul] using (nsmul_right_injective (M := ℝ) (by decide : 2 ≠ 0))
  · exact Erdos530PrimeField.exists_sidon_subset_of_plane_map htwo B g
      (fun a ha b hb c hc d hd he => hg ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ he)

end ErdosSwarm.Erdos530BinaryCubic
