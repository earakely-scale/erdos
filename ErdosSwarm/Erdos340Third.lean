import ErdosSwarm.Erdos39
import FormalConjectures.ErdosProblems.«340»
import FormalConjectures.ErdosProblems.«156»

/-! # The greedy Sidon sequence of Formal Conjectures grows at least like `n ^ (1/3)`

Erdős #340 (`erdos_340.variants.third`) and #156 (`erdos_156.variants.greedy_lower_bound`). -/

namespace ErdosSwarm.Erdos340

open Finset

/-- Stage `k` of FC's greedy Sidon construction: the first `k + 1` terms. -/
abbrev stage (k : ℕ) : Finset ℕ := (greedySidon.aux k).1.1

theorem stage_zero : stage 0 = {1} := rfl

theorem greedySidon_zero' : greedySidon 0 = 1 := rfl

theorem stage_succ (k : ℕ) : stage (k + 1) = stage k ∪ {greedySidon (k + 1)} := rfl

theorem greedySidon_succ (k : ℕ) : greedySidon (k + 1) =
    (greedySidon.go (stage k) (greedySidon.aux k).1.2
      (if h : (stage k).Nonempty then (stage k).max' h + 1 else (greedySidon.aux k).2)).1 := rfl

theorem greedySidon_mem_stage (k : ℕ) : greedySidon k ∈ stage k := by
  cases k with
  | zero => simp [stage_zero, greedySidon_zero']
  | succ k => rw [stage_succ]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem stage_nonempty (k : ℕ) : (stage k).Nonempty := ⟨_, greedySidon_mem_stage k⟩

/-- The next term is at least one more than the largest earlier term. -/
theorem max'_lt_greedySidon_succ (k : ℕ) :
    (stage k).max' (stage_nonempty k) < greedySidon (k + 1) := by
  have h := (greedySidon.go (stage k) (greedySidon.aux k).1.2
      (if h : (stage k).Nonempty then (stage k).max' h + 1 else (greedySidon.aux k).2)).2.1
  rw [dif_pos (stage_nonempty k)] at h
  rw [greedySidon_succ, dif_pos (stage_nonempty k)]
  omega

theorem greedySidon_lt_succ (k : ℕ) : greedySidon k < greedySidon (k + 1) :=
  lt_of_le_of_lt ((stage k).le_max' _ (greedySidon_mem_stage k)) (max'_lt_greedySidon_succ k)

theorem greedySidon_strictMono : StrictMono greedySidon :=
  strictMono_nat_of_lt_succ greedySidon_lt_succ

theorem le_greedySidon_of_mem_stage (k : ℕ) : ∀ a ∈ stage k, a ≤ greedySidon k := by
  induction k with
  | zero => intro a ha; simp [stage_zero] at ha; simp [ha, greedySidon_zero']
  | succ k ih =>
    intro a ha
    rw [stage_succ, Finset.mem_union, Finset.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact (ih a ha).trans (greedySidon_lt_succ k).le
    · exact le_rfl

theorem stage_mono : Monotone stage :=
  monotone_nat_of_le_succ fun k => by rw [stage_succ]; exact Finset.subset_union_left

theorem succ_le_greedySidon (k : ℕ) : k + 1 ≤ greedySidon k := by
  induction k with
  | zero => simp [greedySidon_zero']
  | succ k ih => have := greedySidon_lt_succ k; omega

/-- No number strictly between two consecutive terms can join the earlier stage. -/
theorem not_isSidon_of_gap {k m : ℕ} (h₁ : greedySidon k < m) (h₂ : m < greedySidon (k + 1)) :
    ¬ IsSidon (↑(stage k ∪ {m}) : Set ℕ) := by
  intro hS
  have hmax : (stage k).max' (stage_nonempty k) ≤ greedySidon k :=
    le_greedySidon_of_mem_stage k _ ((stage k).max'_mem _)
  have hnot : m ∉ stage k := fun hm => by
    have := le_greedySidon_of_mem_stage k m hm; omega
  rw [greedySidon_succ] at h₂
  unfold greedySidon.go at h₂
  simp only [dif_pos (stage_nonempty k)] at h₂
  exact Nat.find_min _ h₂ ⟨by omega, hnot, hS⟩

/-- Every positive number up to the current term is either taken or blocked. -/
theorem not_isSidon_of_skipped (k : ℕ) {m : ℕ} (h₁ : 1 ≤ m) (h₂ : m ≤ greedySidon k)
    (h₃ : m ∉ stage k) : ¬ IsSidon (↑(stage k ∪ {m}) : Set ℕ) := by
  induction k with
  | zero =>
    rw [greedySidon_zero'] at h₂
    exact absurd (by rw [stage_zero]; simp; omega) h₃
  | succ k ih =>
    have hsub : (↑(stage k ∪ {m}) : Set ℕ) ⊆ ↑(stage (k + 1) ∪ {m}) := by
      exact_mod_cast Finset.union_subset_union (stage_mono (Nat.le_succ k)) le_rfl
    have hk : m ∉ stage k := fun h => h₃ (stage_mono (Nat.le_succ k) h)
    have hne : m ≠ greedySidon (k + 1) := fun h => h₃ (h ▸ greedySidon_mem_stage _)
    intro hS
    by_cases hm : m ≤ greedySidon k
    · exact ih hm hk (Set.IsSidon.subset hS hsub)
    · exact not_isSidon_of_gap (by omega) (lt_of_le_of_ne h₂ hne) (Set.IsSidon.subset hS hsub)

theorem card_stage (k : ℕ) : (stage k).card = k + 1 := by
  induction k with
  | zero => simp [stage_zero]
  | succ k ih =>
    have hnot : greedySidon (k + 1) ∉ stage k := fun h => by
      have := le_greedySidon_of_mem_stage k _ h
      have := greedySidon_lt_succ k
      omega
    rw [stage_succ, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot), ih]
    simp

/-- The `k`-th greedy Sidon term is at most `(k+1) + (k+1)^2 + (k+1)^3`. -/
theorem greedySidon_le (k : ℕ) :
    greedySidon k ≤ (k + 1) + (k + 1) ^ 2 + (k + 1) ^ 3 := by
  let S := stage k
  obtain ⟨hfinite, hcard⟩ :=
    ErdosSwarm.Erdos39.forbiddenExtensions_finite_ncard_le (greedySidon.aux k).1.2
  have hcover : Set.Icc 1 (greedySidon k) ⊆
      (S : Set ℕ) ∪ ErdosSwarm.Erdos39.forbiddenExtensions S := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    · refine Or.inr ⟨hx.1, h, ?_⟩
      have := not_isSidon_of_skipped k hx.1 hx.2 h
      rwa [Finset.coe_union, Finset.coe_singleton, Set.union_singleton] at this
  have hS : S.card = k + 1 := card_stage k
  calc
    greedySidon k = (Set.Icc 1 (greedySidon k)).ncard := by simp
    _ ≤ ((S : Set ℕ) ∪ ErdosSwarm.Erdos39.forbiddenExtensions S).ncard :=
      Set.ncard_le_ncard hcover (S.finite_toSet.union hfinite)
    _ ≤ (S : Set ℕ).ncard + (ErdosSwarm.Erdos39.forbiddenExtensions S).ncard :=
      Set.ncard_union_le _ _
    _ ≤ S.card + (S.card ^ 3 + S.card ^ 2) := by
      rw [Set.ncard_coe_finset]; exact Nat.add_le_add_left hcard _
    _ = (k + 1) + (k + 1) ^ 2 + (k + 1) ^ 3 := by rw [hS]; ring

/-- Up to `n`, the greedy Sidon sequence has `c` terms with `n < greedySidon c`. -/
theorem lt_greedySidon_ncard (n : ℕ) :
    n < greedySidon (Set.range greedySidon ∩ Set.Icc 1 n).ncard := by
  by_contra hle
  rw [not_lt] at hle
  have hsub : greedySidon '' Set.Iic (Set.range greedySidon ∩ Set.Icc 1 n).ncard ⊆
      Set.range greedySidon ∩ Set.Icc 1 n := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨⟨j, rfl⟩, ?_, ?_⟩
    · have := succ_le_greedySidon j; omega
    · exact (greedySidon_strictMono.monotone hj).trans hle
  have hfin : (Set.range greedySidon ∩ Set.Icc 1 n).Finite :=
    (Set.finite_Icc 1 n).subset Set.inter_subset_right
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ greedySidon_strictMono.injective] at this
  simp at this

theorem one_le_ncard {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (Set.range greedySidon ∩ Set.Icc 1 n).ncard := by
  have hfin : (Set.range greedySidon ∩ Set.Icc 1 n).Finite :=
    (Set.finite_Icc 1 n).subset Set.inter_subset_right
  have hmem : 1 ∈ Set.range greedySidon ∩ Set.Icc 1 n :=
    ⟨⟨0, greedySidon_zero'⟩, le_rfl, hn⟩
  exact (Set.ncard_pos hfin).mpr ⟨1, hmem⟩

theorem le_cube_of_lt_greedySidon {n c : ℕ} (h1 : n < greedySidon c) (hc : 1 ≤ c) :
    n ≤ 27 * c ^ 3 := by
  have h2 := greedySidon_le c
  have h3 : c + 1 ≤ 2 * c := by omega
  have h4 : (c + 1) ^ 3 ≤ (2 * c) ^ 3 := Nat.pow_le_pow_left h3 3
  have h5 : (c + 1) ^ 2 ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : (c + 1) ^ 1 ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have : (2 * c) ^ 3 = 8 * c ^ 3 := by ring
  rw [pow_one] at h6
  omega

open Filter Asymptotics

theorem rpow_third_le {n c : ℕ} (h : n ≤ 27 * c ^ 3) :
    (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 * (c : ℝ) := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ (3 * (c : ℝ)) ^ (3 : ℕ) := by
    have : (n : ℝ) ≤ 27 * (c : ℝ) ^ 3 := by exact_mod_cast h
    nlinarith
  calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((3 * (c : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hn' (by norm_num)
    _ = 3 * c := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num

theorem isBigO_rpow_third :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact rpow_third_le (le_cube_of_lt_greedySidon (lt_greedySidon_ncard n) (one_le_ncard hn))

/-- Erdős #340, `variants.third`. -/
theorem erdos_340_third (ε : ℝ) (_hε : ε > 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) :=
  isBigO_rpow_third

theorem ncard_le_card_greedySidonBelow (N : ℕ) :
    (Set.range greedySidon ∩ Set.Icc 1 N).ncard ≤ (greedySidonBelow N).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro _ ⟨⟨j, rfl⟩, -, hj⟩
  have hjN : j ≤ N := by have := succ_le_greedySidon j; omega
  simp only [greedySidonBelow, Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨stage_mono hjN (greedySidon_mem_stage j), hj⟩

/-- Erdős #156, `variants.greedy_lower_bound`. -/
theorem erdos_156_greedy_lower_bound :
    (fun N : ℕ ↦ (N : ℝ) ^ (1 / 3 : ℝ)) =O[atTop]
      fun N : ℕ ↦ ((Finset.greedySidonBelow N).card : ℝ) := by
  refine (isBigO_rpow_third).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  refine Eventually.of_forall fun N => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast ncard_le_card_greedySidonBelow N

end ErdosSwarm.Erdos340
