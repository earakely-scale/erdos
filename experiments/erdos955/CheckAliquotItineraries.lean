import ErdosSwarm

/-! Root-import checks for the joint residue law of finite aliquot orbits. -/

namespace CheckAliquotItineraries

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example {m : ℕ} (hm : 0 < m) (k : ℕ) :
    HasBuckDensityZero {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod m) ≠ (-1) ^ j * (n : ZMod m)} :=
  hasBuckDensityZero_aliquot_orbit_exceptions hm k

example {m : ℕ} (hm : 0 < m) (k : ℕ) (F : Set (Fin (k + 1) → ZMod m)) :
    {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}.HasDensity
      (({a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}.ncard : ℝ) / m) :=
  hasDensity_aliquot_itineraries hm k F

-- At time zero each choice of initial residue has density 1/m.
example {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    {n : ℕ | (n : ZMod m) = a}.HasDensity (1 / (m : ℝ)) := by
  simpa using hasDensity_aliquot_itineraries hm 0 {f | f 0 = a}

-- Modulo one there is only the all-zero itinerary at every horizon.
example (k : ℕ) :
    {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod 1)) = 0}.HasDensity 1 := by
  have hstart : {a : ZMod 1 | (fun j : Fin (k + 1) => (-1) ^ j.val * a) = 0} = {0} := by
    ext a
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simpa only [Set.mem_singleton_iff, hstart, Set.ncard_singleton, Nat.cast_one, div_one] using
    hasDensity_aliquot_itineraries (by decide : 0 < 1) k {0}

example : {n : ℕ | (fun j : Fin 3 => (s^[j.val] n : ZMod 5)) = ![2, 3, 2]}.HasDensity
    (1 / 5) := by
  have hstart : {a : ZMod 5 | (fun j : Fin 3 => (-1) ^ j.val * a) = ![2, 3, 2]} = {2} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    decide +revert
  simpa only [Set.mem_singleton_iff, hstart, Set.ncard_singleton, Nat.cast_one, Nat.cast_ofNat]
    using hasDensity_aliquot_itineraries (by decide : 0 < 5) 2 {![2, 3, 2]}

example : {n : ℕ | (fun j : Fin 3 => (s^[j.val] n : ZMod 5)) = ![2, 2, 2]}.HasDensity 0 := by
  have hstart : {a : ZMod 5 | (fun j : Fin 3 => (-1) ^ j.val * a) = ![2, 2, 2]} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, funext_iff]
    decide +revert
  simpa only [Set.mem_singleton_iff, hstart, Set.ncard_empty, Nat.cast_zero, zero_div] using
    hasDensity_aliquot_itineraries (by decide : 0 < 5) 2 {![2, 2, 2]}

-- The density-zero itinerary (2, 2, 2) occurs along this orbit modulo five.
example : s 1287 = 897 ∧ s 897 = 447 := by decide +kernel

#print axioms card_filter_zmod_val_eq_count
#print axioms hasDensity_natCast_residues
#print axioms hasBuckDensityZero_aliquot_orbit_exceptions
#print axioms hasDensity_aliquot_itineraries

end CheckAliquotItineraries
