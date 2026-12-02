import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos530Spread

/-!
# Erdős Problem 30 lower bounds

Averaging translates of a cyclic Sidon set against an initial interval gives
a lower bound for the largest Sidon subset of that interval.
-/

namespace ErdosSwarm.Erdos30

open Finset ErdosSwarm.Erdos530

/-- A cyclic Sidon set modulo `m` meets some translate of an interval of length
`min N m` in at least the average number of points. Positive representatives
lift that intersection to a Sidon subset of `[1, N]`. -/
theorem min_mul_card_le_mul_h_of_isSidon (N : ℕ) {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) :
    min N m * S.card ≤ m * _root_.Erdos30.h N := by
  classical
  let residue (j : ℕ) : ZMod m := (j : ZMod m) + 1
  let repr (x : ZMod m) : ℕ := (x - 1).val + 1
  have hsection (x : ZMod m) : (repr x : ZMod m) = x := by simp [repr]
  have hrepr {j : ℕ} (hj : j < min N m) : repr (residue j) = j + 1 := by
    simp [repr, residue, ZMod.val_natCast, Nat.mod_eq_of_lt (hj.trans_le (min_le_right N m))]
  let I := (range (min N m)).image residue
  have hI : I.card = min N m := by
    have hinj : Set.InjOn residue (range (min N m) : Set ℕ) := by
      intro a ha b hb hab
      have heq := congrArg repr hab
      rwa [hrepr (mem_range.mp ha), hrepr (mem_range.mp hb), Nat.add_right_cancel_iff] at heq
    exact (card_image_of_injOn hinj).trans (card_range _)
  obtain ⟨t, havg⟩ := exists_card_mul_card_le_card_mul_card_filter_sub_mem I S
  let V := I.filter fun x => x - t ∈ S
  have hV : IsSidon (V : Set (ZMod m)) := by
    apply Set.IsSidon.subset (isSidon_image_add_left t hS)
    intro x hx
    exact ⟨x - t, (mem_filter.mp hx).2, add_sub_cancel t x⟩
  have hsidon : IsSidon (V.image repr : Set ℕ) := by
    rw [coe_image]
    exact isSidon_image_of_section (Nat.castAddMonoidHom (ZMod m)) repr
      (fun x _ => hsection x) hV
  have hinterval : V.image repr ⊆ Icc 1 N := by
    rintro _ hx
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_filter.mp (show x ∈ V from hxV)).1
    have hj' := mem_range.mp hj
    rw [hrepr hj', mem_Icc]
    exact ⟨by omega, Nat.succ_le_of_lt (hj'.trans_le (min_le_left N m))⟩
  have hinj : Function.Injective repr := Function.LeftInverse.injective hsection
  have hcard := card_le_h hsidon hinterval
  rw [card_image_of_injective _ hinj] at hcard
  rw [ZMod.card, hI] at havg
  exact havg.trans (Nat.mul_le_mul_left m hcard)

end ErdosSwarm.Erdos30
