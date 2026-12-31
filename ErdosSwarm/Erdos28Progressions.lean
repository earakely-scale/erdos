import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Symmetric subsets and arithmetic progressions in Erdős Problem 28

The first coordinates of the representations of `n` form the largest subset
of `A` in `[0,n]` closed under reflection about `n / 2`. A finite arithmetic
progression has this symmetry when `n` is the sum of its endpoints.
This gives a reformulation of Erdős #28. The case of cofinite additive bases
with bounded progression length remains open.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- At least `k` ordered representations of `n` are equivalent to a subset of
size at least `k` closed under reflection about `n / 2`. -/
theorem le_sumRep_iff_symmetric (A : Set ℕ) (n k : ℕ) :
    k ≤ sumRep A n ↔ ∃ S : Finset ℕ, k ≤ #S ∧ (S : Set ℕ) ⊆ A ∧
      ∀ s ∈ S, s ≤ n ∧ n - s ∈ S := by
  classical
  rw [sumRep_def, Finset.Nat.antidiagonal_eq_map, filter_map, card_map]
  let T := (range (n + 1)).filter (fun s => s ∈ A ∧ n - s ∈ A)
  change k ≤ #T ↔ _
  have mem (s : ℕ) : s ∈ T ↔ s ≤ n ∧ s ∈ A ∧ n - s ∈ A := by
    simp [T]
  constructor
  · intro hk
    refine ⟨T, hk, fun s hs => ((mem s).mp hs).2.1, fun s hs => ?_⟩
    obtain ⟨hle, ha, hb⟩ := (mem s).mp hs
    refine ⟨hle, (mem _).mpr ⟨Nat.sub_le _ _, hb, ?_⟩⟩
    rwa [Nat.sub_sub_self hle]
  · rintro ⟨S, hk, hA, hS⟩
    refine hk.trans (card_le_card ?_)
    intro s hs
    exact (mem s).mpr ⟨(hS s hs).1, hA hs, hA (hS s hs).2⟩

/-- The representation limsup is infinite exactly when `A` contains arbitrarily
large finite symmetric subsets. -/
theorem limsup_sumRep_eq_top_iff_symmetric (A : Set ℕ) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ ↔
      ∀ k : ℕ, ∃ n : ℕ, ∃ S : Finset ℕ, k ≤ #S ∧ (S : Set ℕ) ⊆ A ∧
        ∀ s ∈ S, s ≤ n ∧ n - s ∈ S := by
  simp only [← le_sumRep_iff_symmetric]
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := (frequently_lt_of_lt_limsup
      (h := ENat.eq_top_iff_forall_gt.mp h k)).exists
    exact ⟨n, by exact_mod_cast hn.le⟩
  · intro h
    refine ENat.eq_top_iff_forall_ge.mpr fun k => le_limsup_of_frequently_le' ?_
    refine frequently_atTop.mpr fun N => ?_
    -- A large count forces a late target, since the antidiagonal has size n + 1.
    obtain ⟨n, hn⟩ := h (k + N + 1)
    have hcard : sumRep A n ≤ n + 1 := by
      classical
      rw [sumRep_def, ← Finset.Nat.card_antidiagonal n]
      exact card_filter_le _ _
    exact ⟨n, by omega, by exact_mod_cast (show k ≤ sumRep A n by omega)⟩

/-- Arbitrarily long arithmetic progressions of positive step suffice for an
infinite representation limsup. -/
theorem limsup_sumRep_eq_top_of_progressions {A : Set ℕ}
    (h : ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  refine (limsup_sumRep_eq_top_iff_symmetric A).mpr fun k => ?_
  obtain ⟨a, d, hd, ha⟩ := h (k + 1)
  let f (i : ℕ) := a + i * d
  have hf : Function.Injective f := fun _ _ he => Nat.mul_right_cancel hd (Nat.add_left_cancel he)
  refine ⟨2 * a + k * d, (range (k + 1)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_range]
    exact Nat.le_succ k
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact ha i (mem_range.mp hi)
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    have hik := Nat.le_of_lt_succ (mem_range.mp hi)
    have hsum : f i + f (k - i) = 2 * a + k * d := by
      unfold f
      rw [add_add_add_comm, ← Nat.add_mul, Nat.add_sub_of_le hik, two_mul]
    rw [← hsum, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, mem_image_of_mem _ (mem_range.mpr (by omega))⟩

/-- It suffices in Erdős #28 to consider bases missing some progression length. -/
theorem erdos_28_iff_progression_free :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (∃ k : ℕ, ∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  refine ⟨fun h A hA _ => h A hA, fun h A hA => ?_⟩
  by_cases hp : ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A
  · exact limsup_sumRep_eq_top_of_progressions hp
  · push Not at hp
    exact h A hA hp

end ErdosSwarm.Erdos28
