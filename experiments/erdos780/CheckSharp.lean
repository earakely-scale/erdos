import ErdosSwarm

/-!
# Check: Erdős #780, `Erdos780.erdos_780.variants.sharp`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos780/CheckSharp.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos780.erdos_780.variants.sharp :=
  @ErdosSwarm.Results.erdos_780_variants_sharp

-- The same statement, written out token for token as in FC 780.lean:61-64.
section Literal

open Erdos780

example (k r t : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ c : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) //
          e.card = r}), (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 :=
  ErdosSwarm.Results.erdos_780_variants_sharp k r t hk hr ht

end Literal

-- `(k, r, t) = (2, 2, 2)`: on `n = 3 + 1 = 4` points, a 2-colouring of the pairs with no colour
-- class holding 2 disjoint pairs.
example : ∃ c : {e : Finset (Fin 4) // e.card = 2} → Fin 2,
    ¬ ∃ (i : Fin 2) (e : Fin 2 → {e : Finset (Fin 4) // e.card = 2}),
      (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 :=
  ErdosSwarm.Erdos780.sharp 2 2 2 (by decide) (by decide) (by decide)

-- `(k, r, t) = (1, 3, 2)`: `n = 2 < 3`, so there are no 3-sets at all.
example : ∃ c : {e : Finset (Fin 2) // e.card = 3} → Fin 2,
    ¬ ∃ (i : Fin 2) (e : Fin 1 → {e : Finset (Fin 2) // e.card = 3}),
      (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 :=
  ErdosSwarm.Erdos780.sharp 1 3 2 (by decide) (by decide) (by decide)

example : IsEmpty {e : Finset (Fin 2) // e.card = 3} :=
  ⟨fun e => absurd (e.2 ▸ Finset.card_le_univ e.1) (by simp)⟩

-- The block colouring for `(2, 2, 2)`: block `0` is `{0, 1, 2}` and block `1` is `{3}`.
example : (List.range 4).map (ErdosSwarm.Erdos780.blk 2 3) = [0, 0, 0, 1] := by decide

-- The two starter lemmas the proof uses.
example : ∀ e : Fin 2 → Finset ℕ, (∀ j, e j ⊆ Finset.range 3) → (∀ j, (e j).card = 2) →
    ¬ Pairwise fun a b ↦ Disjoint (e a) (e b) := fun e hsub hcard hd =>
  ErdosSwarm.Erdos780.not_disjoint_family_of_card_lt (Finset.range 3) 2 2 (by simp) e hsub hcard hd
example : ∀ e : Fin 2 → Finset ℕ, (∀ j, (e j ∩ {3}).Nonempty) →
    ¬ Pairwise fun a b ↦ Disjoint (e a) (e b) := fun e hmeet hd =>
  ErdosSwarm.Erdos780.not_disjoint_family_meeting {3} 2 (by simp) e hmeet hd

#print axioms ErdosSwarm.Results.erdos_780_variants_sharp
#print axioms ErdosSwarm.Erdos780.sharp
