import ErdosSwarm

/-!
# Erdős #530, 93/100 plan R1: a Sidon set follows the generalized refinement

Imports only the library root. Restates the prefix containment and independence for every
threshold tuple and number of steps, plugs the terminal form into the `path` field of
`FinalRules` at the final thresholds, and checks the empty prefix, the empty container, zero
and positive thresholds, and the ordinary thresholds, where it recovers the containment part of
the accepted `refinement_path` without `3 ≤ l`.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap.Refinement (follow steps)

-- The prefix theorem: every threshold tuple, every container, every Sidon target, every prefix.
example {C I : Finset ℕ} (th : Thresholds) (i : ℕ) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ⊆ I ∧
      I ⊆ (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ∪
        (runT C th (fun _ f => decide (f ⊆ I)) i).1.live ∧
      (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed ∪
        (runT C th (fun _ f => decide (f ⊆ I)) i).1.live ⊆ C ∧
      Disjoint (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed
        (runT C th (fun _ f => decide (f ⊆ I)) i).1.live ∧
      (runT C th (fun _ f => decide (f ⊆ I)) i).1.leaf.graph.IsIndepSet
        ((I \ (runT C th (fun _ f => decide (f ⊆ I)) i).1.fixed : Finset ℕ) : Set ℕ) :=
  runT_path_prefix th i hI hsid

-- The terminal state, for every threshold tuple.
example {C I : Finset ℕ} (th : Thresholds) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    (followT C th I).1.leaf.fixed ⊆ I ∧
      I ⊆ (followT C th I).1.leaf.fixed ∪ (followT C th I).1.leaf.live ∧
      (followT C th I).1.leaf.fixed ∪ (followT C th I).1.leaf.live ⊆ C ∧
      Disjoint (followT C th I).1.leaf.fixed (followT C th I).1.leaf.live ∧
      (followT C th I).1.leaf.graph.IsIndepSet
        ((I \ (followT C th I).1.leaf.fixed : Finset ℕ) : Set ℕ) :=
  followT_path th hI hsid

-- The `path` field of `FinalRules`, at the final thresholds `(L, 2L, 8L², 16L², 1024L³)`.
example {C I : Finset ℕ} {L : ℕ} (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    let P := (followT C (Thresholds.final L) I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  final_path hI hs

-- It has exactly the type of the field: it can replace the field of any `FinalRules`.
example (R : FinalRules) : FinalRules := { R with path := final_path }

-- The empty prefix: nothing is recorded, everything is live, and the theorem gives `I ⊆ C`.
example (C I : Finset ℕ) (th : Thresholds) :
    (runT C th (fun _ f => decide (f ⊆ I)) 0).1.fixed = ∅ ∧
      (runT C th (fun _ f => decide (f ⊆ I)) 0).1.live = C := ⟨rfl, rfl⟩

example {C I : Finset ℕ} (th : Thresholds) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    I ⊆ ∅ ∪ C :=
  (runT_path_prefix th 0 hI hsid).2.1

private lemma isSidon_empty : IsSidon ((∅ : Finset ℕ) : Set ℕ) := by
  intro a ha
  simp at ha

-- The empty container: the only target is `∅`, and the terminal leaf is empty.
example (th : Thresholds) (I : Finset ℕ) (hI : I ⊆ ∅) (i : ℕ) :
    (runT ∅ th (fun _ f => decide (f ⊆ I)) i).1.fixed = ∅ ∧
      (runT ∅ th (fun _ f => decide (f ⊆ I)) i).1.live = ∅ := by
  obtain rfl := subset_empty.mp hI
  have h := (runT_path_prefix th i (empty_subset ∅) isSidon_empty).2.2.1
  exact ⟨subset_empty.mp (subset_union_left.trans h),
    subset_empty.mp (subset_union_right.trans h)⟩

-- Zero thresholds: every eligible face is queried at once; the invariant still holds.
example {C I : Finset ℕ} (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) (i : ℕ) :
    let s := (runT C ⟨0, 0, 0, 0, 0⟩ (fun _ f => decide (f ⊆ I)) i).1
    s.fixed ⊆ I ∧ I ⊆ s.fixed ∪ s.live ∧ s.fixed ∪ s.live ⊆ C ∧ Disjoint s.fixed s.live ∧
      s.leaf.graph.IsIndepSet ((I \ s.fixed : Finset ℕ) : Set ℕ) :=
  runT_path_prefix ⟨0, 0, 0, 0, 0⟩ i hI hsid

-- Positive thresholds in no particular order, and the final thresholds at `L = 1024`.
example {C I : Finset ℕ} (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let P := (followT C ⟨7, 1, 5, 2, 3⟩ I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.fixed ∪ P.live ⊆ C ∧ Disjoint P.fixed P.live ∧
      P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  followT_path ⟨7, 1, 5, 2, 3⟩ hI hsid

example {C I : Finset ℕ} (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let P := (followT C ⟨1024, 2048, 8 * 1024 ^ 2, 16 * 1024 ^ 2, 1024 * 1024 ^ 3⟩ I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  final_path (L := 1024) hI hsid

-- Ordinary thresholds: the containment and independence part of the accepted
-- `refinement_path`, now for every level `l`.
example {C I : Finset ℕ} (l : ℕ) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let P := (follow C l I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.fixed ∪ P.live ⊆ C ∧ Disjoint P.fixed P.live ∧
      P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  follow_path l hI hsid

-- At `l ≥ 3` it agrees with the accepted theorem, which still compiles.
example {C I : Finset ℕ} (l : ℕ) (hl : 3 ≤ l) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    (follow C l I).1.leaf.follows I ∧
      (follow C l I).1.leaf.graph.IsIndepSet ((I \ (follow C l I).1.leaf.fixed : Finset ℕ) : Set ℕ) :=
  ⟨(refinement_path C I l hl hI hsid).2.2.1, (follow_path l hI hsid).2.2.2.2⟩

/--
info: 'ErdosSwarm.Erdos530Gap93.runT_path_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms runT_path_prefix

/--
info: 'ErdosSwarm.Erdos530Gap93.followT_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms followT_path

/--
info: 'ErdosSwarm.Erdos530Gap93.final_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_path

/--
info: 'ErdosSwarm.Erdos530Gap93.follow_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms follow_path
