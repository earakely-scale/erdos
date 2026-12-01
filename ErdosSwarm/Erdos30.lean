import FormalConjectures.ErdosProblems.«30»
import ErdosSwarm.Erdos329

/-!
# Erdős Problem 30: basic facts about `h N`, the largest Sidon subset size of `[1, N]`
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

theorem card_le_h {F : Finset ℕ} {N : ℕ} (hS : IsSidon (F : Set ℕ)) (hF : F ⊆ Finset.Icc 1 N) :
    F.card ≤ h N := by
  classical
  unfold _root_.Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hS⟩)

theorem exists_eq_h (N : ℕ) : ∃ F ⊆ Finset.Icc 1 N, IsSidon (F : Set ℕ) ∧ F.card = h N := by
  classical
  unfold _root_.Erdos30.h Finset.maxSidonSubsetCard
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsSidon]⟩⟩
  obtain ⟨F, hF, hc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hF
  exact ⟨F, Finset.mem_powerset.mp h1, h2, hc.symm⟩

theorem h_mono : Monotone h := by
  intro M N hMN
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h M
  rw [← hc]
  exact card_le_h hS (hF.trans (Finset.Icc_subset_Icc_right hMN))

theorem h_le_two_sqrt (N : ℕ) : (h N : ℝ) ≤ 2 * Real.sqrt N := by
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h N
  have hsq := ErdosSwarm.Erdos329.sidon_card_sq hS (fun x hx => hF hx)
  rw [← hc]
  have hk : (F.card : ℝ) * F.card ≤ 4 * N := by exact_mod_cast (by omega : F.card * F.card ≤ 4 * N)
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  have hk0 : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  nlinarith
