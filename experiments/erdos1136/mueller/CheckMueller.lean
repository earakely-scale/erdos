import ErdosSwarm

/-! # Checking the Erdős #1136 module (Müller's set and upper bound) -/

open ErdosSwarm.Erdos1136

/-- Müller's set is the set of `2^i (4q+3)`. -/
example : 3 ∈ _root_.Erdos1136.muellerSet := mem_muellerSet_iff.2 ⟨0, 0, rfl⟩
example : 6 ∈ _root_.Erdos1136.muellerSet := mem_muellerSet_iff.2 ⟨1, 0, rfl⟩
example : 7 ∈ _root_.Erdos1136.muellerSet := mem_muellerSet_iff.2 ⟨0, 1, rfl⟩
example : 12 ∈ _root_.Erdos1136.muellerSet := mem_muellerSet_iff.2 ⟨2, 0, rfl⟩

/-- `1 = 2^0 · 1` and `5 = 2^0 · 5` are not in it (odd part `≡ 1 mod 4`). -/
example : 1 ∉ _root_.Erdos1136.muellerSet := by
  rintro ⟨i, hi⟩
  have := not_dvd_of_modEq hi
  obtain ⟨q, hq⟩ := modEq_iff.1 hi
  have : 3 ≤ 2 ^ i * (4 * q + 3) := le_mul_of_one_le_of_le Nat.one_le_two_pow (by omega)
  omega

example : 5 ∉ _root_.Erdos1136.muellerSet := by
  rintro ⟨i, hi⟩
  obtain ⟨q, hq⟩ := modEq_iff.1 hi
  rcases i with _ | _ | i
  · omega
  · omega
  · have : 4 ∣ 5 := ⟨2 ^ i * (4 * q + 3), by rw [hq]; ring⟩
    omega

/-- The property is not trivial: `1 + 3 = 2^2`. -/
example : ¬ _root_.Erdos1136.AvoidsPowersOfTwo {1, 3} := fun h =>
  h 1 (by simp) 3 (by simp) 2 rfl

open Classical in
/-- Müller's counting bound at `2^4 = 16`: at most `8` elements of `A` in `[0, 16]`. -/
example {A : Set ℕ} (hA : _root_.Erdos1136.AvoidsPowersOfTwo A) :
    ((Finset.range 17).filter (· ∈ A)).card ≤ 8 := by
  have := card_le_of_avoids hA 4
  norm_num at this
  omega

/-- Müller's set has lower density exactly `1/2` (upper bound + density). -/
example : _root_.Erdos1136.muellerSet.lowerDensity = 1 / 2 :=
  le_antisymm (upper_bound _ avoidsPowersOfTwo_muellerSet) hasDensity_muellerSet.liminf_eq.ge

/-- The exported theorems, by `type_of%`. -/
example : type_of% @_root_.Erdos1136.erdos_1136 := ErdosSwarm.Results.erdos_1136_main
example : type_of% @_root_.Erdos1136.erdos_1136.variants.multiples_of_three :=
  ErdosSwarm.Results.erdos_1136_three
example : type_of% @_root_.Erdos1136.erdos_1136.variants.mueller :=
  ErdosSwarm.Results.erdos_1136_variants_mueller
example : type_of% @_root_.Erdos1136.erdos_1136.variants.upper_bound :=
  ErdosSwarm.Results.erdos_1136_upper

#print axioms ErdosSwarm.Results.erdos_1136_main
#print axioms ErdosSwarm.Results.erdos_1136_three
#print axioms ErdosSwarm.Results.erdos_1136_variants_mueller
#print axioms ErdosSwarm.Results.erdos_1136_upper
