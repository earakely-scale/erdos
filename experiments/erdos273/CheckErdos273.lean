import ErdosSwarm

/-! # Checking Erdős Problem 273, `variants.three` (a covering system with moduli `p − 1`) -/

open Pointwise ErdosSwarm.Erdos273

/-- The FC statement (FC 273.lean:41-42), restated token for token, proved by the module
theorem. -/
example : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  ErdosSwarm.Erdos273.three

/-- The same literal statement, proved by the Results export. -/
example : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  ErdosSwarm.Results.erdos_273_variants_three

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos273.erdos_273.variants.three := ErdosSwarm.Erdos273.three
example : type_of% @_root_.Erdos273.erdos_273.variants.three :=
  ErdosSwarm.Results.erdos_273_variants_three

/- ## The witness -/

/-- The moduli, residues and primes of the table. -/
example : m = ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] := rfl
example : r = ![0, 1, 3, 7, 11, 1, 1, 7, 23, 19, 67, 175] := rfl
example : p = ![3, 5, 7, 11, 13, 19, 31, 37, 41, 61, 73, 181] := rfl

/-- The covering's index type, residues and moduli are the table's. -/
example : covering.ι = Fin 12 := rfl
example (i : Fin 12) : covering.residue i = r i := rfl
example (i : Fin 12) : covering.moduli i = Ideal.span {m i} := rfl

/-- `90` and `20` divide `360` but are not `p − 1`: `91 = 7 · 13` and `21 = 3 · 7`. -/
example : ¬ (91 : ℕ).Prime ∧ ¬ (21 : ℕ).Prime := by norm_num

/-- The table is irredundant: dropping any one class leaves a residue mod `360` uncovered
(`wit j` is covered only by class `j`). -/
def wit : Fin 12 → ℕ := ![0, 5, 3, 247, 11, 55, 31, 43, 103, 319, 283, 175]

example : ∀ j i : Fin 12, (wit j % m i = r i ↔ i = j) := by decide

/- ## The lemmas on instances -/

/-- `cover_mod` at `359`: only the class `11 mod 12` contains it. -/
example : ∃ i, 359 % m i = r i := cover_mod 359
example : ∀ i : Fin 12, (359 % m i = r i ↔ i = 4) := by decide

/-- `idx_spec` picks the first class: `1` lies in `1 mod 4`, `1 mod 18` and `1 mod 30`. -/
example : idx 1 = 1 := by decide
example : idx 175 = 11 := by decide

/-- `mem_coset_iff`: `359 = 11 + 12 · 29` lies in `{11} + span {12}`. -/
example : (359 : ℕ) ∈ ({11} : Set ℕ) + (Ideal.span {12} : Set ℕ) :=
  (mem_coset_iff 11 12 359).mpr ⟨29, rfl⟩

/-- In `ℕ` a coset only runs upwards: `3 ≡ 43 (mod 40)`, yet `3 ∉ {43} + span {40}`. -/
example : (3 : ℕ) ∉ ({43} : Set ℕ) + (Ideal.span {40} : Set ℕ) := by
  rw [mem_coset_iff]
  rintro ⟨k, hk⟩
  omega

/-- `span_injective`: in `ℕ`, `span {2} ≠ span {4}`. -/
example : Ideal.span ({2} : Set ℕ) ≠ Ideal.span {4} := fun h =>
  absurd (span_injective h) (by decide)

/-- Every natural number is covered by the system (unfolding `unionCovers`). -/
example (n : ℕ) : ∃ i, n ∈ ({covering.residue i} : Set ℕ) + (covering.moduli i : Set ℕ) :=
  Set.mem_iUnion.mp (covering.unionCovers ▸ Set.mem_univ n)

/- ## Axioms -/

/-- info: 'ErdosSwarm.Erdos273.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.three

/--
info: 'ErdosSwarm.Results.erdos_273_variants_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_273_variants_three

/--
info: 'ErdosSwarm.Erdos273.covering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.covering

/-- info: 'ErdosSwarm.Erdos273.idx_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.idx_spec

/--
info: 'ErdosSwarm.Erdos273.cover_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.cover_mod

/-- info: 'ErdosSwarm.Erdos273.mem_coset_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.mem_coset_iff

/-- info: 'ErdosSwarm.Erdos273.span_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos273.span_injective
