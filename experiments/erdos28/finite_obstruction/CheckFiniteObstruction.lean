import ErdosSwarm

/-! # Finite representation constraints and obstructions for Erdős #28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (P : ℕ → ℕ → Prop) :
    (∃ A : Set ℕ, ∀ n, P n (sumRep A n)) ↔
      ∀ N, ∃ S ⊆ range (N + 1), ∀ n ≤ N, P n (sumRep (S : Set ℕ) n) :=
  exists_sumRep_iff_finite P

example (B : ℕ) : (∀ H, ∃ N ≥ H, ¬ FeasibleWindow H B N) ↔
    ∀ A : Set ℕ, (A + A)ᶜ.Finite → (B : ℕ∞) < limsup (fun n => (sumRep A n : ℕ∞)) atTop :=
  finite_obstructions_iff_lt_limsup B

example : (type_of% @_root_.Erdos28.erdos_28) ↔
    ∀ H B : ℕ, ∃ N ≥ H, ¬ FeasibleWindow H B N :=
  erdos_28_iff_finite_obstructions

example :
    (∀ A : Set ℕ, (A + A)ᶜ.Finite →
      limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤) ↔
    ∀ H B : ℕ, ∃ N ≥ H, ¬ ∃ S ⊆ range (N + 1), ∀ n ≤ N, H ≤ n →
      1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ B :=
  erdos_28_iff_finite_obstructions

example (H : ℕ) : ∃ N ≥ H, ¬ FeasibleWindow H 3 N :=
  exists_not_feasibleWindow_three H

example (H B N : ℕ) (h : N < H) : FeasibleWindow H B N :=
  ⟨∅, empty_subset _, fun _ hn hH => by omega⟩

example (S : Set ℕ) : sumRep S 0 ≤ 1 := by
  classical
  rw [sumRep_def]
  exact (card_filter_le ..).trans (by simp)

-- At cutoff zero the singleton {0} contributes exactly its diagonal pair.
example (B : ℕ) : FeasibleWindow 0 B 0 ↔ 1 ≤ B := by
  constructor
  · rintro ⟨S, _, h⟩
    exact (h 0 le_rfl le_rfl).1.trans (h 0 le_rfl le_rfl).2
  · intro hB
    refine ⟨{0}, by decide, fun n hn _ => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have hzero : sumRep (({0} : Finset ℕ) : Set ℕ) 0 = 1 := by
      simp [filter_singleton]
    simpa only [hzero, le_refl, true_and] using hB

-- An odd target cannot have exactly one ordered representation.
example : ¬ FeasibleWindow 0 1 1 := by
  rintro ⟨S, _, h⟩
  obtain ⟨hl, hu⟩ := h 1 le_rfl (Nat.zero_le _)
  have hone : sumRep (S : Set ℕ) 1 = 1 := hu.antisymm hl
  have hodd : Odd (sumRep (S : Set ℕ) 1) := by rw [hone]; exact odd_one
  simpa using ((sumRep_odd_iff _ _).mp hodd).1

/-- info: 'ErdosSwarm.Erdos28.exists_sumRep_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.exists_sumRep_iff_finite

/-- info: 'ErdosSwarm.Erdos28.finite_obstructions_iff_lt_limsup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.finite_obstructions_iff_lt_limsup

/-- info: 'ErdosSwarm.Erdos28.erdos_28_iff_finite_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.erdos_28_iff_finite_obstructions

/-- info: 'ErdosSwarm.Erdos28.exists_not_feasibleWindow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.exists_not_feasibleWindow_three
