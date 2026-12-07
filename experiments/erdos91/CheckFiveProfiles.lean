import ErdosSwarm

/-! Root-import checks for the five-profile reduction and its use with the finite exclusion. -/

open ErdosSwarm.Erdos91 EuclideanGeometry

example {A : Finset ℝ²} (hA : 8 ≤ A.card) (hD : distinctDistances A ≤ 3) :
    ∃ x y s : ℝ, 0 < x ∧ 0 < y ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ (s = 1 ∨ s = x) ∧
      0 < s ∧ s < 4 ∧ ∃ S : Finset (Fin 27), S.card = 5 ∧ ThreeDistance.Equations x y s S :=
  exists_five_profiles_of_distinctDistances_le_three hA hD

#print axioms ErdosSwarm.Erdos91.exists_five_profiles_of_distinctDistances_le_three

-- The finite exclusion can use the strict upper bound on the squared base.
example (exclude : ∀ {x y s : ℝ}, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y →
    (s = 1 ∨ (s = x ∧ x ≠ 4)) → ∀ {S : Finset (Fin 27)}, 5 ≤ S.card →
    ThreeDistance.Equations x y s S → False) {A : Finset ℝ²} (hA : 8 ≤ A.card) :
    4 ≤ distinctDistances A := by
  by_contra! hD
  obtain ⟨x, y, s, hx, hy, hx1, hy1, hxy, hbase, _, hs4, S, hcard, hEq⟩ :=
    exists_five_profiles_of_distinctDistances_le_three hA (by omega)
  apply exclude hx.ne' hx1 hy.ne' hy1 hxy ?_ hcard.ge hEq
  rcases hbase with h | rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl, hs4.ne⟩
