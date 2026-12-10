import ErdosSwarm.Erdos28Four
import ErdosSwarm.Erdos28MomentComparison
import FormalConjectures.ErdosProblems.«28»
import Mathlib.Combinatorics.Compactness

/-!
# Finite representation windows for Erdős Problem 28

The ordered representation count at `n` depends only on membership in `[0,n]`.
Rado's selection lemma can therefore realize an entire sequence of representation
constraints whenever every initial segment has a witness.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- Membership through the target determines every pair on its antidiagonal. -/
theorem sumRep_congr_Iic {A C : Set ℕ} {n : ℕ}
    (h : ∀ x ≤ n, x ∈ A ↔ x ∈ C) : sumRep A n = sumRep C n := by
  classical
  rw [sumRep_def, sumRep_def]
  apply congrArg card
  apply filter_congr
  rintro ⟨a, b⟩ hp
  have hab : a + b = n := mem_antidiagonal.mp hp
  exact and_congr (h a (by omega)) (h b (by omega))

/-- A sequence of ordered representation constraints has a global witness
exactly when it has a finite witness through every cutoff. -/
theorem exists_sumRep_iff_finite (P : ℕ → ℕ → Prop) :
    (∃ A : Set ℕ, ∀ n, P n (sumRep A n)) ↔
      ∀ N, ∃ S ⊆ range (N + 1), ∀ n ≤ N, P n (sumRep (S : Set ℕ) n) := by
  classical
  constructor
  · rintro ⟨A, hA⟩ N
    let S := (range (N + 1)).filter (· ∈ A)
    refine ⟨S, filter_subset _ _, fun n hn => ?_⟩
    have hagree (x : ℕ) (hx : x ≤ n) : x ∈ (S : Set ℕ) ↔ x ∈ A := by
      simp [S, hx.trans hn]
    rw [sumRep_congr_Iic hagree]
    exact hA n
  · intro h
    choose S _ hS using h
    -- Index each local choice by a finite set whose cardinality is its cutoff.
    obtain ⟨f, hf⟩ := Finset.rado_selection (β := fun _ : ℕ => Bool)
      (fun t x => decide (x ∈ S t.card))
    refine ⟨{x | f x = true}, fun n => ?_⟩
    obtain ⟨t, hsub, hmatch⟩ := hf (range (n + 1))
    have hcard : n + 1 ≤ t.card := by simpa using card_le_card hsub
    have hagree (x : ℕ) (hx : x ≤ n) : x ∈ {y | f y = true} ↔ x ∈ (S t.card : Set ℕ) := by
      change f x = true ↔ x ∈ S t.card
      rw [hmatch x (mem_range.mpr (by omega)), decide_eq_true_eq]
    rw [sumRep_congr_Iic hagree]
    exact hS t.card n (by omega)

/-- A subset of `[0,N]` represents every target in `[H,N]` at least once and
at most `B` times, counting ordered pairs. -/
def FeasibleWindow (H B N : ℕ) : Prop :=
  ∃ S ⊆ range (N + 1), ∀ n ≤ N, H ≤ n →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ B

/-- All finite windows at fixed `H,B` are feasible exactly when one set realizes
these bounds at every target from `H` onwards. -/
theorem forall_feasibleWindow_iff (H B : ℕ) :
    (∀ N, FeasibleWindow H B N) ↔
      ∃ A : Set ℕ, ∀ n ≥ H, 1 ≤ sumRep A n ∧ sumRep A n ≤ B :=
  (exists_sumRep_iff_finite (fun n r => H ≤ n → 1 ≤ r ∧ r ≤ B)).symm

private theorem finite_compl_add_iff (A : Set ℕ) :
    (A + A)ᶜ.Finite ↔ ∀ᶠ n in atTop, 1 ≤ sumRep A n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  simp only [Nat.not_le, Nat.lt_one_iff, sumRep_eq_zero_iff_not_mem_add]
  rfl

/-- A fixed cap fails on some finite window above every starting point precisely
when the representation limsup of every cofinite additive basis exceeds it. -/
theorem finite_obstructions_iff_lt_limsup (B : ℕ) :
    (∀ H, ∃ N ≥ H, ¬ FeasibleWindow H B N) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (B : ℕ∞) < limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  constructor
  · intro h A hA
    by_contra! hle
    have hlt : (B : ℕ∞) < ((B + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self B
    have hbound : ∀ᶠ n in atTop, sumRep A n ≤ B := by
      filter_upwards [eventually_lt_of_limsup_lt (hle.trans_lt hlt)] with n hn
      exact Nat.le_of_lt_succ (by exact_mod_cast hn)
    obtain ⟨H, hH⟩ := eventually_atTop.mp (((finite_compl_add_iff A).mp hA).and hbound)
    obtain ⟨N, _, hN⟩ := h H
    exact hN ((forall_feasibleWindow_iff H B).mpr ⟨A, hH⟩ N)
  · intro h H
    by_contra! hN
    have hfeas (N : ℕ) : FeasibleWindow H B N := by
      by_cases hHN : H ≤ N
      · exact hN N hHN
      · exact ⟨∅, empty_subset _, fun n hn hH => by omega⟩
    obtain ⟨A, hA⟩ := (forall_feasibleWindow_iff H B).mp hfeas
    have htail := eventually_atTop.mpr ⟨H, hA⟩
    have hcof := (finite_compl_add_iff A).mpr (htail.mono fun _ hn => hn.1)
    exact (h A hcof).not_ge (limsup_le_of_le (by isBoundedDefault)
      (htail.mono fun n hn => by exact_mod_cast hn.2))

/-- Finite obstruction criterion for the exact Formal Conjectures statement of
Erdős #28. The universal assertion on the right is the open part. -/
theorem erdos_28_iff_finite_obstructions :
    (type_of% @_root_.Erdos28.erdos_28) ↔ ∀ H B : ℕ, ∃ N ≥ H, ¬ FeasibleWindow H B N := by
  constructor
  · intro h H B
    apply (finite_obstructions_iff_lt_limsup B).mpr _ H
    intro A hA
    rw [h A hA]
    exact WithTop.coe_lt_top B
  · intro h A hA
    exact ENat.eq_top_iff_forall_gt.mpr fun B =>
      (finite_obstructions_iff_lt_limsup B).mp (fun H => h H B) A hA

/-- The proved lower bound of four gives a finite obstruction for cap three
at every starting point. -/
theorem exists_not_feasibleWindow_three (H : ℕ) : ∃ N ≥ H, ¬ FeasibleWindow H 3 N :=
  (finite_obstructions_iff_lt_limsup 3).mpr (fun A hA =>
    lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4) (four_le_limsup_sumRep A hA)) H

end ErdosSwarm.Erdos28
