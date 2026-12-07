import ErdosSwarm

/-!
Fixture for Erdős #1205, `erdos_1205.variants.upper_bound` (`F(x) ≤ H_x + 1`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1205.erdos_1205.variants.upper_bound :=
  ErdosSwarm.Results.erdos_1205_variants_upper_bound

/-- The same statement, written out literally. -/
example (x : ℕ) : (Erdos1205.F x : ℝ) ≤ (harmonic x : ℝ) + 1 :=
  ErdosSwarm.Results.erdos_1205_variants_upper_bound x

/-- `F` is the FC `Nat.findGreatest`, unchanged. -/
example (x : ℕ) : Erdos1205.F x =
    open scoped Classical in Nat.findGreatest (Erdos1205.IsCovering x) x := rfl

/-- With Mathlib's `harmonic_le_one_add_log`: `F(x) ≤ log x + 2`. -/
example (x : ℕ) : (Erdos1205.F x : ℝ) ≤ Real.log x + 2 := by
  have h := ErdosSwarm.Erdos1205.F_le_harmonic_add_one x
  have h2 := harmonic_le_one_add_log x
  linarith

/-- The residue-class count (`a_n = n - 1`): modulo `2`, residue `1` holds
`⌊5/2⌋ + 1 = 3` of `{1, …, 5}`. -/
example : (open scoped Classical in
    #{m | Erdos1205.Covers (x := 5) (fun i => ⟨i.1, by omega⟩) m 1}) ≤ 3 := by
  classical
  exact ErdosSwarm.Erdos1205.card_covers_le
    (x := 5) (fun i => ⟨i.1, by omega⟩) 1

/-- The `+1` is needed: `F(3) = 2 > H_3 = 11/6`. Residues `0 mod 1`, `1 mod 2`, `2 mod 3` cover
each of `1, 2, 3` twice (`a_n = n - 1`), and the bound gives `F(3) ≤ 11/6 + 1 < 3`. -/
example : Erdos1205.F 3 = 2 := by
  classical
  have hup : (Erdos1205.F 3 : ℝ) ≤ (harmonic 3 : ℝ) + 1 :=
    ErdosSwarm.Erdos1205.F_le_harmonic_add_one 3
  have hH : (harmonic 3 : ℝ) = 11 / 6 := by
    rw [harmonic]
    norm_num [sum_range_succ]
  rw [hH] at hup
  have hle : Erdos1205.F 3 ≤ 2 := by
    have : (Erdos1205.F 3 : ℝ) < 3 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  let a : Erdos1205.Assignment 3 := fun i => ⟨i.1, Nat.lt_succ_self _⟩
  have ha : ∀ m : Fin 3, 2 ≤ Erdos1205.coverage a m := by
    intro m
    unfold Erdos1205.coverage
    fin_cases m
    · calc 2 = #({0, 1} : Finset (Fin 3)) := by decide
        _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, rfl⟩
    · calc 2 = #({0, 2} : Finset (Fin 3)) := by decide
        _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, rfl⟩
    · calc 2 = #({0, 1} : Finset (Fin 3)) := by decide
        _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, rfl⟩
  have hge : 2 ≤ Erdos1205.F 3 := by
    unfold Erdos1205.F
    exact Nat.le_findGreatest (by norm_num) ⟨by norm_num, a, ha⟩
  omega

#print axioms ErdosSwarm.Results.erdos_1205_variants_upper_bound
#print axioms ErdosSwarm.Erdos1205.le_harmonic_add_one
