import ErdosSwarm

/-!
# Root-import checks for the Erdős #944 integer-box bound
-/

open ErdosSwarm.Erdos944.LargeK
universe u

open Classical in
example {D s : ℕ} (hs : 2 ≤ s) (hD : 1 ≤ D) (S : Finset (Fin D → ℤ))
    (hS : S.card = s ^ D + 1) :
    s ^ (D - 1) ≤ (S.sym2.filter (fun e => ∃ x y : Fin D → ℤ,
      e = s(x, y) ∧ ∃ i, (s : ℤ) ≤ |x i - y i|)).card :=
  card_farPairs_ge hs hD S hS

example {V : Type u} [Finite V] (G : SimpleGraph V) {D s : ℕ} (hs : 2 ≤ s)
    (hD : 1 ≤ D)
    (hlift : ∀ t : Finset V, t.card = s ^ D + 1 → ∀ u ∈ t, (∀ x ∈ t, ¬ G.Adj u x) →
      ∃ f : V → (Fin D → ℤ), Set.InjOn f t ∧
        ∀ x ∈ t, ∀ y ∈ t, (∃ i, (s : ℤ) ≤ |f x i - f y i|) → G.Adj x y)
    (t : Finset V) (ht : t.card = s ^ D + 1) :
    s ^ (D - 1) ≤ (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t}).ncard :=
  spanned_ge_of_lift G hs hD hlift t ht

open Classical in
example (S : Finset (Fin 3 → ℤ)) (hS : S.card = 9) :
    4 ≤ (S.sym2.filter (fun e => ∃ x y : Fin 3 → ℤ,
      e = s(x, y) ∧ ∃ i, (2 : ℤ) ≤ |x i - y i|)).card :=
  card_farPairs_ge (s := 2) (by decide) (by decide) S hS

open Classical in
example (S : Finset (Fin 2 → ℤ)) (hS : S.card = 10) :
    3 ≤ (S.sym2.filter (fun e => ∃ x y : Fin 2 → ℤ,
      e = s(x, y) ∧ ∃ i, (3 : ℤ) ≤ |x i - y i|)).card :=
  card_farPairs_ge (s := 3) (by decide) (by decide) S hS

/-- The full box of digits from zero through `s-1`, together with `(s,0,…,0)`. -/
private def boxPlusOne (s D : ℕ) : Finset (Fin D → ℤ) :=
  insert (fun i => if i.val = 0 then (s : ℤ) else 0)
    ((Finset.univ : Finset (Fin D → Fin s)).image fun x i => (x i : ℤ))

open Classical in
example : (boxPlusOne 2 2).card = 5 ∧
    ((boxPlusOne 2 2).sym2.filter (fun e => ∃ x y : Fin 2 → ℤ,
      e = s(x, y) ∧ ∃ i, (2 : ℤ) ≤ |x i - y i|)).card = 2 := by
  refine ⟨by decide, ?_⟩
  exact (congrArg Finset.card (farPairs_eq_filter 2 (boxPlusOne 2 2))).symm.trans (by decide)

example : (boxPlusOne 2 3).card = 9 ∧ (farPairs 2 id (boxPlusOne 2 3)).card = 4 := by
  decide

example : (boxPlusOne 3 2).card = 10 ∧ (farPairs 3 id (boxPlusOne 3 2)).card = 3 := by
  decide

example : (boxPlusOne 4 1).card = 5 ∧ (farPairs 4 id (boxPlusOne 4 1)).card = 1 := by
  decide

#print axioms ErdosSwarm.Erdos944.LargeK.card_farPairs_ge
#print axioms ErdosSwarm.Erdos944.LargeK.spanned_ge_of_lift
