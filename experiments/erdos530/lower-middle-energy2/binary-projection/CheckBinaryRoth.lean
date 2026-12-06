import ErdosSwarm

/-! # Root-import checks for the finite Roth bounds in Proposition 7 -/

namespace CheckBinaryRoth

open Finset ErdosSwarm.Erdos530BinaryRoth ErdosSwarm.Erdos530Progression
  ErdosSwarm.Erdos530SymbolSpace

example (B : Finset ℤ) :
    ∃ C ⊆ B, C.card = classCount (ZMod 2) B ∧ ThreeAPFree (C : Set ℤ) :=
  exists_threeAPFree_representatives (fun a b (h : a + a = b + b) => by omega) B

example {A B : Finset ℝ} (hBA : B ⊆ A) : classCount (ZMod 2) B ≤ addRothNumber A :=
  classCount_le_addRothNumber (fun a b (h : a + a = b + b) => by linarith) hBA

example {B : Finset ℕ} (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2)
    (hcover : ∀ n ∈ B, ∃ p ∈ P, ∃ i < 8, n = p.1 + p.2 * i) :
    classCount (ZMod 2) B ≤ P.card * 4 := by
  simpa only [rothNumberNat_eight] using classCount_le_card_mul_rothNumberNat P hP 8 hcover

-- The rows [0,7] and [4,11] meet in four places.
example {B : Finset ℕ} (hB : B ⊆ range 12) : classCount (ZMod 2) B ≤ 8 := by
  let P : Finset (ℕ × ℕ) := {(0, 1), (4, 1)}
  have hcover : ∀ n ∈ range 12, ∃ p ∈ P, ∃ i < 8, n = p.1 + p.2 * i := by decide
  simpa only [show P.card = 2 by decide, rothNumberNat_eight] using
    classCount_le_card_mul_rothNumberNat P (by decide) 8 (fun n hn => hcover n (hB hn))

example (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2) (L : ℕ) :
    classCount (ZMod 2) (∅ : Finset ℕ) ≤ P.card * rothNumberNat L :=
  classCount_le_card_mul_rothNumberNat P hP L (by simp)

example {B : Finset ℕ} (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2) (L : ℕ)
    (hcover : ∀ n ∈ B, ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i) (h : P = ∅ ∨ L = 0) :
    classCount (ZMod 2) B = 0 := by
  have hbound := classCount_le_card_mul_rothNumberNat P hP L hcover
  rcases h with rfl | rfl <;> simpa [rothNumberNat_zero] using hbound

private def points : Finset ℕ := {0, 1, 3, 4}

private def digits (n : ℕ) : ZMod 2 × ZMod 2 := ((n % 3 : ℕ), (n / 3 : ℕ))

-- One length-eight row attains the bound. Pairwise sums of the two ternary digits have no carry.
example : points ⊆ range 8 ∧ classCount (ZMod 2) points = rothNumberNat 8 := by
  have hadd : ∀ a ∈ points, ∀ b ∈ points, digits (a + b) = digits a + digits b := by decide
  have hpres : PreservesSums points (fun a => digits a.1) := by
    intro a b c d h
    rw [← hadd a a.2 b b.2, h, hadd c c.2 d d.2]
  have hdistinct : ∀ a ∈ points, ∀ b ∈ points, digits a = digits b → a = b := by decide
  have hinj : Function.Injective (fun a : points => digits a.1) :=
    fun a b h => Subtype.ext (hdistinct a a.2 b b.2 h)
  rw [classCount_eq_card_of_injective (ZMod 2) points _ hpres hinj, rothNumberNat_eight]
  decide

#print axioms ErdosSwarm.Erdos530BinaryRoth.threeAPFree_range_of_section
#print axioms ErdosSwarm.Erdos530BinaryRoth.exists_threeAPFree_representatives
#print axioms ErdosSwarm.Erdos530BinaryRoth.classCount_le_addRothNumber
#print axioms ErdosSwarm.Erdos530BinaryRoth.classCount_le_card_mul_rothNumberNat

end CheckBinaryRoth
