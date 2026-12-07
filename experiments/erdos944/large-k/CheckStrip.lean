import ErdosSwarm

/-! # Integer-strip bound and two sharp examples for Erdős #944 -/

open ErdosSwarm.Erdos944.LargeK

universe u

example {V : Type*} {s : ℕ} (hs : 2 ≤ s) (S : Finset V) (hS : s ^ 2 < S.card)
    (z : V → ℤ) (hinj : Set.InjOn z S) (E : Finset (Sym2 V))
    (hE : ∀ x ∈ S, ∀ y ∈ S, StripFar s (z x) (z y) → s(x, y) ∈ E) :
    s ≤ E.card :=
  strip_far_pairs_ge hs S hS z hinj E hE

example {s : ℕ} (hs : 0 < s) (x y : ℤ) :
    StripFar s x y ↔ (2 * (s : ℤ) + 1) * (s - 1) < |x - y| ∨
      (x - y) % (2 * (s : ℤ)) = s :=
  stripFar_iff_emod hs x y

open Classical in
example {s : ℕ} (hs : 2 ≤ s) (S : Finset ℤ) (hS : S.card = s ^ 2 + 1) :
    s ≤ (S.sym2.filter (fun e => ∃ x y : ℤ, e = s(x, y) ∧
      ((2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |x - y| ∨ x - y ≡ (s : ℤ) [ZMOD 2 * s]))).card :=
  card_stripFarPairs_ge hs S hS

example {V : Type u} [Finite V] (G : SimpleGraph V) {s : ℕ}
    (hs : 2 ≤ s)
    (hlift : ∀ t : Finset V, t.card = s ^ 2 + 1 → ∀ u ∈ t, (∀ x ∈ t, ¬ G.Adj u x) →
      ∃ f : V → ℤ, Set.InjOn f t ∧ ∀ x ∈ t, ∀ y ∈ t,
        ((2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |f x - f y| ∨
          f x - f y ≡ (s : ℤ) [ZMOD 2 * s]) → G.Adj x y)
    (t : Finset V) (ht : t.card = s ^ 2 + 1) :
    s ≤ (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t}).ncard :=
  spanned_ge_of_strip_lift G hs hlift t ht

-- The extra site at 0 has two antipodal-residue partners in the translated tile.
private def tileTwo : Finset ℤ := {0, 1, 2, 5, 6}
private def pairsTwo : Finset (Sym2 ℤ) := {s(0, 2), s(0, 6)}

-- All labels have residues 0, 1, or 2 modulo 6. Distance alone separates the extra
-- site at 18 from the three sites in the first row of the tile.
private def tileThree : Finset ℤ := {0, 1, 2, 6, 7, 8, 12, 13, 14, 18}
private def pairsThree : Finset (Sym2 ℤ) := {s(0, 18), s(1, 18), s(2, 18)}

example : 2 ≤ pairsTwo.card :=
  strip_far_pairs_ge (s := 2) (by decide) tileTwo (by decide) id Function.injective_id.injOn
    pairsTwo (by decide)

example : 3 ≤ pairsThree.card :=
  strip_far_pairs_ge (s := 3) (by decide) tileThree (by decide) id Function.injective_id.injOn
    pairsThree (by decide)

example : pairsTwo.card = 2 ∧ pairsThree.card = 3 := by decide

private def listedPairs (s : ℕ) (S : Finset ℤ) : Finset (Sym2 ℤ) :=
  S.sym2.filter (fun e => ∃ x ∈ S, ∃ y ∈ S, e = s(x, y) ∧
    ((2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |x - y| ∨ (x - y) % (2 * (s : ℤ)) = s))

example : tileTwo.card = 5 ∧ listedPairs 2 tileTwo = pairsTwo := by decide
example : tileThree.card = 10 ∧ listedPairs 3 tileThree = pairsThree := by decide

example : StripFar 3 (-3) 0 ∧ ¬ StripFar 3 (-6) 0 ∧ ¬ StripFar 3 (-14) 0 := by decide

#print axioms ErdosSwarm.Erdos944.LargeK.strip_far_pairs_ge
#print axioms ErdosSwarm.Erdos944.LargeK.stripFar_iff_emod
#print axioms ErdosSwarm.Erdos944.LargeK.card_stripFarPairs_ge
#print axioms ErdosSwarm.Erdos944.LargeK.spanned_ge_of_strip_lift
