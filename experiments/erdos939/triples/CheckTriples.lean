import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos939.triples` (Formal Conjectures `erdos_939.variants.triples`,
Nitaj 1995). Run with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos939

/-- The export, via `type_of%`. -/
example : type_of% @_root_.Erdos939.erdos_939.variants.triples :=
  ErdosSwarm.Results.erdos_939_variants_triples

/-- The export, written out token for token as in FC `939.lean`. -/
example :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite :=
  ErdosSwarm.Results.erdos_939_variants_triples

/-- Nitaj's example `2³ · 3⁵ · 73³ + 271³ = 919³` is a member of the FC set. -/
example : (2 ^ 3 * 3 ^ 5 * 73 ^ 3, 271 ^ 3, 919 ^ 3) ∈
    {(a, b, c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c} := by
  have h := mem_triples_of_nitajPair nitajPair_example
  rwa [show 2 ^ 3 * 3 ^ 5 * 73 ^ 3 + 271 ^ 3 = 919 ^ 3 by norm_num] at h

/-- The polynomial identity behind the step, on numbers. -/
example : 1 * (3 * 1 + 2 * 1) ^ 3 + (2 * 1 + 1) * 1 ^ 3 = (1 + 1) * (3 * 1 + 1) ^ 3 := by
  norm_num

/-- One step from Nitaj's pair (with `a = 271³` the smaller summand) gives a new pair. -/
example : NitajPair (271 ^ 3 * (3 * 271 ^ 3 + 2 * (2 ^ 3 * 3 ^ 5 * 73 ^ 3 - 271 ^ 3)) ^ 3)
    ((2 * 271 ^ 3 + (2 ^ 3 * 3 ^ 5 * 73 ^ 3 - 271 ^ 3)) *
      (2 ^ 3 * 3 ^ 5 * 73 ^ 3 - 271 ^ 3) ^ 3) := by
  apply nitajPair_step
  rw [show 271 ^ 3 + (2 ^ 3 * 3 ^ 5 * 73 ^ 3 - 271 ^ 3) = 2 ^ 3 * 3 ^ 5 * 73 ^ 3 by norm_num]
  exact nitajPair_example.symm

/-- Arbitrarily large Nitaj pairs. -/
example : ∃ a b, NitajPair a b ∧ 10 ^ 100 ≤ a + b := exists_nitajPair_ge _

/-- A member of the FC set whose summands add up to at least `10¹⁰⁰`. -/
example : ∃ a b, (a, b, a + b) ∈
    {(a, b, c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c} ∧ 10 ^ 100 ≤ a + b := by
  obtain ⟨a, b, h, hle⟩ := exists_nitajPair_ge (10 ^ 100)
  exact ⟨a, b, mem_triples_of_nitajPair h, hle⟩

-- `erdos_939.variants.seven` and `.eight` follow from the accepted `infinite_of_six_le`.

example : type_of% @_root_.Erdos939.erdos_939.variants.seven :=
  ErdosSwarm.Results.erdos_939_variants_seven

example : type_of% @_root_.Erdos939.erdos_939.variants.eight :=
  ErdosSwarm.Results.erdos_939_variants_eight

section Literal

open _root_.Erdos939

/-- `seven`, token for token as in FC `939.lean`. -/
example : (Erdos939Sums 7).Nonempty := ErdosSwarm.Results.erdos_939_variants_seven

/-- `eight`, token for token as in FC `939.lean`. -/
example : (Erdos939Sums 8).Nonempty := ErdosSwarm.Results.erdos_939_variants_eight

/-- The `seven` and `eight` witnesses come from an infinite set, so there are infinitely many. -/
example : (Erdos939Sums 7).Infinite ∧ (Erdos939Sums 8).Infinite :=
  ⟨ErdosSwarm.Erdos939.infinite_of_six_le 7 (by norm_num),
    ErdosSwarm.Erdos939.infinite_of_six_le 8 (by norm_num)⟩

end Literal

#print axioms ErdosSwarm.Results.erdos_939_variants_triples
#print axioms ErdosSwarm.Erdos939.triples
#print axioms ErdosSwarm.Results.erdos_939_variants_seven
#print axioms ErdosSwarm.Results.erdos_939_variants_eight
