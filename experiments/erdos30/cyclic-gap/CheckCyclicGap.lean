import ErdosSwarm

/-!
# Checks for cyclic gaps and doubling in Erdős #30

Run `lake env lean -DwarningAsError=true experiments/erdos30/cyclic-gap/CheckCyclicGap.lean`
after building the root.
-/

open ErdosSwarm.Erdos30

section General

variable {m : ℕ} [NeZero m] (S : Finset (ZMod m))

example (g : ℕ) : g ∈ cyclicGaps S ↔
    ∃ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (b - a).val = g ∧ ∀ c ∈ S, c ≠ a → g ≤ (c - a).val :=
  mem_cyclicGaps_iff

example (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    (cyclicGaps S).card = S.card ∧ ∑ g ∈ cyclicGaps S, g = m :=
  card_sum_cyclicGaps S hS hk

example (g : ℕ) (hg : g ∈ cyclicGaps S) :
    0 < g ∧ g < m ∧ ∃ t : ZMod m, ∀ x ∈ S, (x + t).val < m + 1 - g :=
  cut_of_mem_cyclicGaps hg

example (hm : Odd m) (hS : IsSidon (S : Set (ZMod m))) :
    (doubleSet S).card = S.card ∧ IsSidon (doubleSet S : Set (ZMod m)) :=
  ⟨card_doubleSet hm S, isSidon_doubleSet hm hS⟩

example (hm : Odd m) (d : ℕ) (hd : 2 * d ∈ cyclicGaps (doubleSet S)) :
    d ∈ cyclicGaps S :=
  mem_cyclicGaps_of_double hm hd

example (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    ∃ t : ZMod m, ∃ L : ℕ, L ≤ m ∧ (∀ x ∈ S, (x + t).val < L) ∧
      2 * m + S.card * (S.card - 1) ≤ 2 * S.card * (m + 1 - L) :=
  exists_translate_val_lt_of_isSidon S hS hk

end General

section Seven

local notation "D" => ({0, 1, 3} : Finset (ZMod 7))

example : cyclicGaps D = {1, 2, 4} := by decide
example : doubleSet D = {0, 2, 6} := by decide
example : cyclicGaps (doubleSet D) = {1, 2, 4} := by decide

example : (cyclicGaps D).card = 3 ∧ ∑ g ∈ cyclicGaps D, g = 7 := by
  have h := card_sum_cyclicGaps D (by decide) (by decide)
  rwa [show Finset.card D = 3 by decide] at h

-- The wraparound gap from 3 to 0 leaves four consecutive residues.
example : ∃ t : ZMod 7, ∀ x ∈ D, (x + t).val < 4 :=
  (cut_of_mem_cyclicGaps (S := D) (g := 4) (by decide)).2.2

example : (doubleSet D).card = 3 ∧ IsSidon (doubleSet D : Set (ZMod 7)) :=
  ⟨(card_doubleSet (by decide) D).trans (by decide),
    isSidon_doubleSet (S := D) (by decide) (by decide)⟩

example : 2 ∈ cyclicGaps D :=
  mem_cyclicGaps_of_double (by decide) (by decide)

end Seven

example : cyclicGaps (∅ : Finset (ZMod 1)) = ∅ := by decide
example : cyclicGaps ({0} : Finset (ZMod 1)) = ∅ := by decide

-- A gap can split under doubling, even when twice its length is below the modulus.
example : let S := ({0, 2, 5} : Finset (ZMod 9))
    IsSidon (S : Set (ZMod 9)) ∧ 2 ∈ cyclicGaps S ∧ 4 ∉ cyclicGaps (doubleSet S) := by
  decide

#print axioms mem_cyclicGaps_iff
#print axioms card_sum_cyclicGaps
#print axioms cut_of_mem_cyclicGaps
#print axioms card_doubleSet
#print axioms isSidon_doubleSet
#print axioms mem_cyclicGaps_of_double
#print axioms exists_translate_val_lt_of_isSidon
