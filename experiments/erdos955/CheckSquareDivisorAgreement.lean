import ErdosSwarm

/-! Root-import checks for agreement of square divisors along finite aliquot orbits. -/

namespace CheckSquareDivisorAgreement

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev disagreement (k : ℕ) : Set ℕ :=
  {n | ∃ j ≤ k, {d : ℕ | d ^ 2 ∣ s^[j] n} ≠ {d : ℕ | d ^ 2 ∣ n}}

private abbrev visitBound (P : Set ℕ) (k : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ Y : ℕ, 0 < Y ∧
    (P ∩ {n : ℕ | ∃ j ≤ k, ∃ d > Y, d ^ 2 ∣ s^[j] n}).upperDensity < ε

private abbrev statusChange (k : ℕ) : Set ℕ :=
  {n | ∃ j ≤ k, ¬ (Squarefree (s^[j] n) ↔ Squarefree n)}

example (P : Set ℕ) (k : ℕ) (h : (P ∩ disagreement k).HasDensity 0) : visitBound P k :=
  (hasDensity_zero_aliquotSquareDivisorDisagreement_iff P k).mp h

example (P : Set ℕ) (k : ℕ) (h : visitBound P k) : (P ∩ disagreement k).HasDensity 0 :=
  (hasDensity_zero_aliquotSquareDivisorDisagreement_iff P k).mpr h

example (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) :
    (disagreement k).HasDensity 0 ∧ (statusChange k).HasDensity 0 :=
  ⟨hasDensity_zero_aliquotSquareDivisorDisagreement h k,
    hasDensity_zero_aliquot_squarefree_disagreement h k⟩

example {P : Set ℕ} (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k : ℕ) :
    (P ∩ disagreement k).HasDensity 0 ∧ (P ∩ statusChange k).HasDensity 0 :=
  ⟨hasDensity_zero_aliquotSquareDivisorDisagreement_of_injOn hmap hinj k,
    hasDensity_zero_aliquot_squarefree_disagreement_of_injOn hmap hinj k⟩

example : disagreement 0 = ∅ := by
  ext n
  simp [disagreement]

example (Y k : ℕ) : 0 ∈ aliquotOrbitVisits k (largeSquareMultiples Y) ∧ 0 ∉ disagreement k := by
  refine ⟨⟨0, Nat.zero_le _, Y + 1, Nat.lt_succ_self _, dvd_zero _⟩, ?_⟩
  rintro ⟨j, _, hne⟩
  exact hne (by rw [Function.iterate_fixed (show s 0 = 0 by decide) j])

private theorem squarefree_ten : Squarefree 10 := by decide +kernel

-- Of the starts 4 and 10, only 4 already has a square factor of base greater
-- than one. The orbit of 10 gains such a factor at the final step 10 → 8.
open scoped Classical in
example :
    (({4, 10} : Finset ℕ).filter (· ∈ aliquotOrbitVisits 0 (largeSquareMultiples 1))).card = 1 ∧
    (({4, 10} : Finset ℕ).filter (· ∈ aliquotOrbitVisits 1 (largeSquareMultiples 1))).card = 2 := by
  have h4 (k : ℕ) : 4 ∈ aliquotOrbitVisits k (largeSquareMultiples 1) :=
    ⟨0, Nat.zero_le _, 2, by decide, by decide⟩
  have h10 : 10 ∉ aliquotOrbitVisits 0 (largeSquareMultiples 1) := by
    rintro ⟨j, hj, d, hd, hdvd⟩
    obtain rfl := Nat.le_zero.mp hj
    change d ^ 2 ∣ 10 at hdvd
    rw [pow_two] at hdvd
    exact hd.ne' (Nat.isUnit_iff.mp (squarefree_ten d hdvd))
  have hlast : 10 ∈ aliquotOrbitVisits 1 (largeSquareMultiples 1) :=
    ⟨1, le_rfl, 2, by decide, by decide⟩
  simp [Finset.filter_insert, Finset.filter_singleton, h4, h10, hlast]

example : s 4 = 3 ∧ ¬ Squarefree 4 ∧ Squarefree (s 4) ∧ 4 ∈ statusChange 1 := by
  have h4 : ¬ Squarefree 4 := by decide
  have hs : Squarefree (s 4) := by decide +kernel
  exact ⟨by decide, h4, hs, 1, le_rfl, fun h => h4 (h.mp hs)⟩

example : s 10 = 8 ∧ Squarefree 10 ∧ ¬ Squarefree (s 10) ∧ 10 ∈ statusChange 1 := by
  have hs : ¬ Squarefree (s 10) := by decide
  exact ⟨by decide, squarefree_ten, hs, 1, le_rfl, fun h => hs (h.mpr squarefree_ten)⟩

-- Starting at 2, the final value at time two is zero and belongs to every tail.
example (Y : ℕ) : 2 ∈ aliquotOrbitVisits 2 (largeSquareMultiples Y) := by
  exact ⟨2, le_rfl, Y + 1, Nat.lt_succ_self _, by
    rw [show s^[2] 2 = 0 by decide]
    exact dvd_zero _⟩

private def pair : Set ℕ := {220, 284}

example (k : ℕ) : pair.Nonempty ∧ (∀ n ∈ pair, s^[2] n = n) ∧
    (pair ∩ disagreement k).HasDensity 0 ∧ (pair ∩ statusChange k).HasDensity 0 := by
  have cycle : s 220 = 284 ∧ s 284 = 220 := by decide +kernel
  have hmap : Set.MapsTo s pair pair := by
    rintro n (rfl | rfl : n = 220 ∨ n = 284) <;> simp [pair, cycle.1, cycle.2]
  have hinj : Set.InjOn s pair := Set.injOn_pair.mpr (by norm_num [cycle.1, cycle.2])
  refine ⟨⟨220, Or.inl rfl⟩, ?_, hasDensity_zero_aliquotSquareDivisorDisagreement_of_injOn hmap hinj k,
    hasDensity_zero_aliquot_squarefree_disagreement_of_injOn hmap hinj k⟩
  rintro n (rfl | rfl : n = 220 ∨ n = 284) <;>
    norm_num [Function.iterate_succ_apply', cycle.1, cycle.2]

#print axioms hasDensity_zero_aliquotSquareDivisorDisagreement_iff
#print axioms hasDensity_zero_aliquotSquareDivisorDisagreement
#print axioms hasDensity_zero_aliquotSquareDivisorDisagreement_of_injOn
#print axioms hasDensity_zero_aliquot_squarefree_disagreement
#print axioms hasDensity_zero_aliquot_squarefree_disagreement_of_injOn

end CheckSquareDivisorAgreement
