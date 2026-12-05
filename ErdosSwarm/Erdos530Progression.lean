import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How many points of a three-AP-free set can lie on arithmetic progressions?

In the digit example of `experiments/erdos530/lower-middle-energy/NOTES.md` §6, a
three-AP-free set `B` is enlarged by a finite set `G`. Among the indices of any
nonconstant length-`L` arithmetic progression, those that hit `B` are themselves
three-AP-free. Each row therefore contributes at most `rothNumberNat L` points of `B`.
The points of `G` contribute at most `G.card` across the entire union of rows.

For the explicit bound in §6, the Roth number of eight is four. Subadditivity of the
Roth number gives four points per complete block and at most four more in the last block.
-/

namespace ErdosSwarm.Erdos530Progression

open Finset

/-- The sharp maximum on eight consecutive sites. -/
theorem rothNumberNat_eight : rothNumberNat 8 = 4 := by decide +kernel

/-- Split a length-`L` interval into blocks of eight and a final shorter block. -/
theorem rothNumberNat_le_blocks (L : ℕ) :
    rothNumberNat L ≤ 4 * (L / 8) + min 4 (L % 8) := by
  have blocks (q : ℕ) : rothNumberNat (8 * q) ≤ 4 * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.mul_succ]
      exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add ih rothNumberNat_eight.le)
  have tail : rothNumberNat (L % 8) ≤ min 4 (L % 8) :=
    le_min ((rothNumberNat.monotone (Nat.mod_lt L (by decide : 0 < 8)).le).trans
      rothNumberNat_eight.le) (rothNumberNat_le _)
  calc
    rothNumberNat L = rothNumberNat (8 * (L / 8) + L % 8) := by rw [Nat.div_add_mod]
    _ ≤ _ := rothNumberNat_add_le _ _
    _ ≤ _ := Nat.add_le_add (blocks _) tail

/-- A three-term progression among the occupied indices would give one in `B`. -/
theorem card_filter_progression_le_rothNumberNat {B : Finset ℕ} (hB : ThreeAPFree (B : Set ℕ))
    (a d L : ℕ) (hd : 0 < d) :
    ((range L).filter fun i => a + d * i ∈ B).card ≤ rothNumberNat L := by
  apply ThreeAPFree.le_addRothNumber _ (filter_subset _ _)
  intro i hi j hj k hk h
  have heq : (a + d * i) + (a + d * k) = (a + d * j) + (a + d * j) := by
    simp only [add_add_add_comm a _ a, ← Nat.mul_add, h]
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel
    (hB (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2 heq))

/-- An explicit occupancy bound for one progression, including the incomplete block. -/
theorem card_filter_progression_le {B : Finset ℕ} (hB : ThreeAPFree (B : Set ℕ))
    (a d L : ℕ) (hd : 0 < d) :
    ((range L).filter fun i => a + d * i ∈ B).card ≤ 4 * (L / 8) + min 4 (L % 8) :=
  (card_filter_progression_le_rothNumberNat hB a d L hd).trans (rothNumberNat_le_blocks L)

/-- Each row contributes at most the Roth number of its length. All exceptional points
are charged to `G` once, even when the rows overlap. -/
theorem card_union_inter_progressions_le_rothNumberNat {B : Finset ℕ} (hB : ThreeAPFree (B : Set ℕ))
    (G : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2) (L : ℕ) :
    ((B ∪ G).filter fun n => ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i).card ≤
      P.card * rothNumberNat L + G.card := by
  let hits (p : ℕ × ℕ) := (range L).filter fun i => p.1 + p.2 * i ∈ B
  let row (p : ℕ × ℕ) := (hits p).image fun i => p.1 + p.2 * i
  have hsub : (B ∪ G).filter (fun n => ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i) ⊆
      P.biUnion row ∪ G := by
    intro n hn
    obtain ⟨hBG, p, hp, i, hi, rfl⟩ := mem_filter.mp hn
    rcases mem_union.mp hBG with h | h
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨p, hp, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, h⟩, rfl⟩⟩)
    · exact mem_union_right _ h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  calc
    (P.biUnion row).card ≤ ∑ p ∈ P, (row p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ P, rothNumberNat L := sum_le_sum fun p hp =>
      card_image_le.trans (card_filter_progression_le_rothNumberNat hB p.1 p.2 L (hP p hp))
    _ = _ := by simp

/-- The finite progression estimate of §6 for `B ∪ G` and a family of length-`L` rows. -/
theorem card_union_inter_progressions_le {B : Finset ℕ} (hB : ThreeAPFree (B : Set ℕ))
    (G : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2) (L : ℕ) :
    ((B ∪ G).filter fun n => ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i).card ≤
      P.card * (4 * (L / 8) + min 4 (L % 8)) + G.card :=
  (card_union_inter_progressions_le_rothNumberNat hB G P hP L).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (rothNumberNat_le_blocks L)) _)

end ErdosSwarm.Erdos530Progression
