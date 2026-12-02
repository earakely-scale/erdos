import ErdosSwarm.Erdos530ZModCount
import FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet

/-!
# Perfect difference sets from equality in the cyclic Sidon bound

A cyclic Sidon set of size `k` has `k * (k - 1)` distinct nonzero differences.
If these exhaust the nonzero residues, the least natural representatives form a perfect
difference set in the sense of Erdős problem 707. For instance, the size-`q + 1` Sidon sets
in Singer's covering attain this count modulo `q^2 + q + 1`
(Bailleul–Riblet, *On the largest Sidon subset in a finite subset of ℝᴺ*, arXiv:2605.03181).
-/

namespace ErdosSwarm.Erdos707

open Finset

/-- Equality in the cyclic Sidon bound makes subtraction bijective onto the nonzero residues. -/
theorem bijOn_sub_of_sidon_card_eq {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hcard : S.card * (S.card - 1) = m - 1) :
    Set.BijOn (fun p : ZMod m × ZMod m => p.1 - p.2) (S : Set _).offDiag {x | x ≠ 0} := by
  let diff (p : ZMod m × ZMod m) := p.1 - p.2
  let T := univ.erase (0 : ZMod m)
  have hmap : Set.MapsTo diff (S.offDiag : Set _) (T : Set _) := by
    intro p hp
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2, mem_univ _⟩
  have hinj : Set.InjOn diff (S.offDiag : Set _) := by
    simpa only [coe_offDiag] using sidon_injOn_sub_offDiag hS
  have hsize : T.card = S.offDiag.card := by
    rw [offDiag_card, ← Nat.mul_sub_one, hcard]
    simp [T, ZMod.card]
  have hT : (T : Set (ZMod m)) = {x | x ≠ 0} := by
    ext x
    simp [T]
  rw [← coe_offDiag, ← hT]
  exact ⟨hmap, hinj, surjOn_of_injOn_of_card_le diff hmap hinj hsize.le⟩

/-- An injective change of representatives preserves ordered pairs of distinct elements. -/
private theorem offDiag_image_of_injective {α β : Type*} (s : Set α) {f : α → β}
    (hf : Function.Injective f) : (f '' s).offDiag = Prod.map f f '' s.offDiag := by
  apply Set.Subset.antisymm
  · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩
    exact ⟨(a, b), ⟨ha, hb, fun h => hne (congrArg f h)⟩, rfl⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hne⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hf.ne hne⟩

/-- The least natural representatives of a cyclic Sidon set attaining the difference bound
form a perfect difference set of the same size. -/
theorem isPerfectDifferenceSet_of_sidon_card_eq {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hcard : S.card * (S.card - 1) = m - 1) :
    let B := ZMod.val '' (S : Set (ZMod m))
    IsPerfectDifferenceSet B m ∧ B.ncard = S.card := by
  dsimp only
  have hval := ZMod.val_injective m
  refine ⟨?_, by rw [Set.ncard_image_of_injective _ hval, Set.ncard_coe_finset]⟩
  unfold IsPerfectDifferenceSet
  rw [offDiag_image_of_injective _ hval]
  apply (Set.bijOn_comp_iff (hval.prodMap hval).injOn).mp
  apply (bijOn_sub_of_sidon_card_eq S hS hcard).congr
  rintro ⟨a, b⟩ _
  simp

/-- The least representatives of the three-element cyclic Sidon set modulo seven. -/
theorem isPerfectDifferenceSet_zero_one_three :
    IsPerfectDifferenceSet ({0, 1, 3} : Set ℕ) 7 ∧ ({0, 1, 3} : Set ℕ).ncard = 3 := by
  let S : Finset (ZMod 7) := {0, 1, 3}
  have hcard : S.card = 3 := by decide
  have hrep : ZMod.val '' (S : Set (ZMod 7)) = ({0, 1, 3} : Set ℕ) := by
    simp [S, Set.image_insert_eq, ZMod.val_one_eq_one_mod, show (3 : ZMod 7).val = 3 by decide]
  simpa only [hrep, hcard] using
    isPerfectDifferenceSet_of_sidon_card_eq S (by decide) (by rw [hcard])

end ErdosSwarm.Erdos707
