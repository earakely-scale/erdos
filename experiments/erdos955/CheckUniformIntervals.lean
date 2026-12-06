import ErdosSwarm

/-! Root-import checks for uniform aliquot residue frequencies on translated intervals. -/

namespace CheckUniformIntervals

open Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

-- The four hits in [4, 12) are 4, 5, 9 and 10, across a whole and a partial period.
example : intervalCount {n : ℕ | n % 5 = 0 ∨ n % 5 = 4} 4 8 = 4 := by decide
example : s 4 = 3 ∧ (s 4 : ZMod 5) ≠ -(4 : ZMod 5) := by decide +kernel

-- The right endpoint is excluded. Increasing the length from six to seven adds 19.
example : intervalCount {n : ℕ | n % 5 = 4} 13 6 = 1 ∧
    intervalCount {n : ℕ | n % 5 = 4} 13 7 = 2 := by decide

-- Both 14 and 19 start in residue 4. Only 19 follows the itinerary (4, 1).
example : s 14 = 10 ∧ s 19 = 1 := by decide +kernel
example : intervalCount {n : ℕ | n % 5 = 4 ∧ s n % 5 = 1} 13 6 = 0 ∧
    intervalCount {n : ℕ | n % 5 = 4 ∧ s n % 5 = 1} 13 7 = 1 := by decide +kernel

open scoped Classical

-- A whole number of periods has the exact expected count at every translate.
example {A : Set ℕ} {m : ℕ} {d : ℝ} (hm : 0 < m)
    (hA : Function.Periodic (· ∈ A) m) (hd : A.HasDensity d) (u q : ℕ) :
    (intervalCount A u (q * m) : ℝ) = (q * m : ℕ) * d := by
  simpa only [Nat.mul_mod_left, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] using
    abs_intervalCount_sub_mul_density_le_mod hm hA hd u (q * m)

example {A : Set ℕ} (hA : HasBuckDensityZero A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u : ℕ, (intervalCount A u L : ℝ) < ε * L :=
  hA.uniform_intervalCount hε

-- Both the interval start and the event can be chosen after the threshold for L.
example {m : ℕ} (hm : 0 < m) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (u : ℕ) (F : Set (Fin (k + 1) → ZMod m)),
      |(intervalCount {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}
          u L : ℝ) / L -
        ({a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}.ncard : ℝ) / m| < ε :=
  uniform_aliquot_itineraries hm k hε

-- At time zero the itinerary records just the initial residue.
example {m : ℕ} (hm : 0 < m) (a : ZMod m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u : ℕ,
      |(intervalCount {n : ℕ | (n : ZMod m) = a} u L : ℝ) / L - 1 / (m : ℝ)| < ε := by
  filter_upwards [uniform_aliquot_itineraries hm 0 hε] with L h
  intro u
  simpa using h u {f | f 0 = a}

-- Modulo one every orbit follows the unique itinerary, at every horizon.
example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u : ℕ,
      |(intervalCount {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod 1)) = 0}
          u L : ℝ) / L - 1| < ε := by
  have hstart : {a : ZMod 1 | (fun j : Fin (k + 1) => (-1) ^ j.val * a) = 0} = {0} := by
    ext a
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  filter_upwards [uniform_aliquot_itineraries (by decide : 0 < 1) k hε] with L h
  intro u
  simpa only [Set.mem_singleton_iff, hstart, Set.ncard_singleton, Nat.cast_one, div_one] using h u {0}

#print axioms abs_intervalCount_sub_mul_density_le_mod
#print axioms abs_intervalCount_residues_sub_le_mod
#print axioms HasBuckDensityZero.uniform_intervalCount
#print axioms uniform_aliquot_itineraries

end CheckUniformIntervals
