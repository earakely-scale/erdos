import ErdosSwarm

/-! The size of one similarity class of distance-preserving erasures of a planar set. -/

open EuclideanGeometry Erdos91 ErdosSwarm.Erdos91

private theorem erasure_class {A B : Finset ℝ²} (hBA : B ⊆ A) (hA : 3 ≤ A.card)
    (hD : ∀ p ∈ B, distanceSet (A.erase p) = distanceSet A)
    (h : ∀ p ∈ B, ∀ q ∈ B, DilationEquivSimilar (A.erase p) (A.erase q)) :
    Cospherical (B : Set ℝ²) ∧ B.card ≤ 2 * distinctDistances A + 1 :=
  ⟨cospherical_subset_of_similar_erasures hBA hA hD h, card_le_of_similar_erasures hBA hA hD h⟩

example {A : Finset ℝ²} (hA : 3 ≤ A.card) :
    Cospherical ((∅ : Finset ℝ²) : Set ℝ²) ∧ (∅ : Finset ℝ²).card ≤ 2 * distinctDistances A + 1 :=
  erasure_class (Finset.empty_subset A) hA (by simp) (by simp)

example {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A) (hA : 3 ≤ A.card)
    (hD : distanceSet (A.erase p) = distanceSet A) :
    Cospherical (({p} : Finset ℝ²) : Set ℝ²) ∧ ({p} : Finset ℝ²).card ≤ 2 * distinctDistances A + 1 := by
  apply erasure_class (Finset.singleton_subset_iff.mpr hp) hA
  · simpa only [Finset.mem_singleton, forall_eq] using hD
  · simpa only [Finset.mem_singleton, forall_eq] using dilationEquivSimilar_equivalence.refl (A.erase p)

/-- info: 'ErdosSwarm.Erdos91.cospherical_subset_of_similar_erasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cospherical_subset_of_similar_erasures

/-- info: 'ErdosSwarm.Erdos91.card_le_of_similar_erasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_le_of_similar_erasures
