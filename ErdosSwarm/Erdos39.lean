import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Set.Nat

/-! # Forbidden extensions and greedy Sidon stages for Erdős Problem 39 -/

namespace ErdosSwarm.Erdos39

/-- The positive new elements whose insertion destroys the Sidon property. -/
def forbiddenExtensions (S : Finset ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∉ S ∧ ¬ IsSidon (insert x (S : Set ℕ))}

/-- A finite Sidon set has at most `S.card ^ 3 + S.card ^ 2`
forbidden extensions. -/
theorem forbiddenExtensions_finite_ncard_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) :
    (forbiddenExtensions S).Finite ∧
      (forbiddenExtensions S).ncard ≤ S.card ^ 3 + S.card ^ 2 := by
  let triples := (S ×ˢ (S ×ˢ S)).image fun (a, b, c) => b + c - a
  let pairs := (S ×ˢ S).image fun (b, c) => (b + c) / 2
  have hsubset : forbiddenExtensions S ⊆ (↑(triples ∪ pairs) : Set ℕ) := by
    intro x hx
    obtain ⟨_, _, hbad⟩ := hx
    by_contra houtside
    have ruleOutSingle {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
        (heq : x + a = b + c) : False := by
      apply houtside
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(a, b, c), by simp [ha, hb, hc], ?_⟩
      change b + c - a = x
      omega
    have ruleOutDouble {b c : ℕ} (hb : b ∈ S) (hc : c ∈ S) (heq : x + x = b + c) : False := by
      apply houtside
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(b, c), by simp [hb, hc], ?_⟩
      change (b + c) / 2 = x
      omega
    apply hbad
    intro a ha b hb c hc d hd heq
    rcases Set.mem_insert_iff.mp ha with hax | ha <;>
      rcases Set.mem_insert_iff.mp hb with hbx | hb <;>
      rcases Set.mem_insert_iff.mp hc with hcx | hc <;>
      rcases Set.mem_insert_iff.mp hd with hdx | hd
    -- All-old sums use hS, and a shared x cancels. Otherwise use the images above.
    all_goals
      try subst a
      try subst b
      try subst c
      try subst d
      first
      | exact hS a ha b hb c hc d hd heq
      | omega
      | exfalso; apply ruleOutDouble hb hd; omega
      | exfalso; apply ruleOutDouble ha hc; omega
      | exfalso; apply ruleOutSingle ha hb hd; omega
      | exfalso; apply ruleOutSingle hc hb hd; omega
      | exfalso; apply ruleOutSingle hb ha hc; omega
      | exfalso; apply ruleOutSingle hd ha hc; omega
  refine ⟨(triples ∪ pairs).finite_toSet.subset hsubset, ?_⟩
  calc
    (forbiddenExtensions S).ncard ≤ (triples ∪ pairs).card := by
      simpa only [Set.ncard_coe_finset] using
        Set.ncard_le_ncard hsubset (triples ∪ pairs).finite_toSet
    _ ≤ triples.card + pairs.card := Finset.card_union_le _ _
    _ ≤ (S ×ˢ (S ×ˢ S)).card + (S ×ˢ S).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = S.card ^ 3 + S.card ^ 2 := by simp [pow_succ, Nat.mul_assoc]

/-- Scan the positive integers in order, inserting a candidate whenever the result is Sidon. -/
noncomputable def greedySidonStage : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => by
      classical
      exact if IsSidon (↑(insert (n + 1) (greedySidonStage n)) : Set ℕ) then
        insert (n + 1) (greedySidonStage n)
      else greedySidonStage n

theorem greedySidonStage_subset_Icc (n : ℕ) : greedySidonStage n ⊆ Finset.Icc 1 n := by
  induction n with
  | zero => simp [greedySidonStage]
  | succ n ih =>
      intro x hx
      rw [greedySidonStage] at hx
      split at hx
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp (ih hx)
          exact Finset.mem_Icc.mpr ⟨hx₁, by omega⟩
      · obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp (ih hx)
        exact Finset.mem_Icc.mpr ⟨hx₁, by omega⟩

theorem greedySidonStage_isSidon (n : ℕ) : IsSidon (↑(greedySidonStage n) : Set ℕ) := by
  induction n with
  | zero => simp [greedySidonStage, IsSidon]
  | succ n ih =>
      rw [greedySidonStage]
      split
      · assumption
      · exact ih

theorem greedySidonStage_mono : Monotone greedySidonStage := by
  apply monotone_nat_of_le_succ
  intro n
  show greedySidonStage n ⊆ greedySidonStage (n + 1)
  rw [greedySidonStage]
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem mem_greedySidonStage_succ_iff {n x : ℕ} (hx : x ≤ n) :
    x ∈ greedySidonStage (n + 1) ↔ x ∈ greedySidonStage n := by
  rw [greedySidonStage]
  split
  · simp [Finset.mem_insert, show x ≠ n + 1 by omega]
  · rfl

/-- Later stages agree with stage `m` on the entire interval already scanned at stage `m`. -/
theorem greedySidonStage_restrict {m n : ℕ} (hmn : m ≤ n) :
    greedySidonStage m = greedySidonStage n ∩ Finset.Icc 1 m := by
  induction n with
  | zero =>
      have : m = 0 := by omega
      subst m
      exact (Finset.inter_eq_left.mpr (greedySidonStage_subset_Icc 0)).symm
  | succ n ih =>
      by_cases h : m ≤ n
      · ext x
        rw [ih h, Finset.mem_inter, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hxIcc⟩
          exact ⟨greedySidonStage_mono (Nat.le_succ n) hx, hxIcc⟩
        · rintro ⟨hx, hxIcc⟩
          have hxn : x ≤ n := ((Finset.mem_Icc.mp hxIcc).2).trans h
          exact ⟨(mem_greedySidonStage_succ_iff hxn).mp hx, hxIcc⟩
      · have : m = n + 1 := by omega
        subst m
        exact (Finset.inter_eq_left.mpr (greedySidonStage_subset_Icc (n + 1))).symm

/-- Every skipped candidate still produces a non-Sidon set if inserted at a later stage. -/
theorem greedySidonStage_skipped {n x : ℕ} (hx : x ∈ Finset.Icc 1 n)
    (hskip : x ∉ greedySidonStage n) :
    ¬ IsSidon (insert x (greedySidonStage n : Set ℕ)) := by
  obtain ⟨hx₁, hxn⟩ := Finset.mem_Icc.mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have hstage : ¬ IsSidon (↑(insert (k + 1) (greedySidonStage k)) : Set ℕ) := by
    intro h
    apply hskip
    apply greedySidonStage_mono hxn
    rw [greedySidonStage, if_pos h]
    exact Finset.mem_insert_self _ _
  intro hs
  rw [← Finset.coe_insert] at hs
  apply hstage
  have hsubset : insert (k + 1) (greedySidonStage k) ⊆
      insert (k + 1) (greedySidonStage n) :=
    Finset.insert_subset_insert _ (greedySidonStage_mono (by omega : k ≤ n))
  -- A collision at stage `k` uses the same four entries at stage `n`.
  intro a ha b hb c hc d hd heq
  exact hs a (hsubset ha) b (hsubset hb) c (hsubset hc) d (hsubset hd) heq

/-- Every positive candidate skipped through stage `n` is a forbidden extension of that stage. -/
theorem greedySidonStage_mem_forbiddenExtensions {n x : ℕ} (hx : x ∈ Finset.Icc 1 n)
    (hskip : x ∉ greedySidonStage n) :
    x ∈ forbiddenExtensions (greedySidonStage n) :=
  ⟨(Finset.mem_Icc.mp hx).1, hskip, greedySidonStage_skipped hx hskip⟩

/-- The set of all positive integers accepted by the greedy Sidon construction. -/
def greedySidonSet : Set ℕ := ⋃ n, (greedySidonStage n : Set ℕ)

theorem greedySidonSet_isSidon : IsSidon greedySidonSet := by
  intro a ha b hb c hc d hd heq
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hd
  exact greedySidonStage_isSidon (max (max i j) (max k l))
    a (greedySidonStage_mono (le_trans (le_max_left i j) (le_max_left _ _)) hi)
    b (greedySidonStage_mono (le_trans (le_max_right i j) (le_max_left _ _)) hj)
    c (greedySidonStage_mono (le_trans (le_max_left k l) (le_max_right _ _)) hk)
    d (greedySidonStage_mono (le_trans (le_max_right k l) (le_max_right _ _)) hl) heq

theorem greedySidonSet_count (n : ℕ) :
    (Set.Icc 1 n ∩ greedySidonSet).ncard = (greedySidonStage n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hmem⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    change x ∈ greedySidonStage m at hm
    change x ∈ greedySidonStage n
    by_cases h : m ≤ n
    · exact greedySidonStage_mono h hm
    · rw [greedySidonStage_restrict (Nat.le_of_not_ge h)]
      exact Finset.mem_inter.mpr ⟨hm, Finset.mem_Icc.mpr hx⟩
  · intro hx
    exact ⟨Finset.mem_Icc.mp (greedySidonStage_subset_Icc n hx), Set.mem_iUnion.mpr ⟨n, hx⟩⟩

theorem greedySidonStage_card_bound (n : ℕ) :
    n ≤ (greedySidonStage n).card + (greedySidonStage n).card ^ 2 +
      (greedySidonStage n).card ^ 3 := by
  let S := greedySidonStage n
  obtain ⟨hfinite, hcard⟩ := forbiddenExtensions_finite_ncard_le (greedySidonStage_isSidon n)
  have hcover : Set.Icc 1 n ⊆ (S : Set ℕ) ∪ forbiddenExtensions S := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr (greedySidonStage_mem_forbiddenExtensions (Finset.mem_Icc.mpr hx) h)
  calc
    n = (Set.Icc 1 n).ncard := by simp
    _ ≤ ((S : Set ℕ) ∪ forbiddenExtensions S).ncard :=
      Set.ncard_le_ncard hcover (S.finite_toSet.union hfinite)
    _ ≤ (S : Set ℕ).ncard + (forbiddenExtensions S).ncard := Set.ncard_union_le _ _
    _ ≤ S.card + S.card ^ 2 + S.card ^ 3 := by
      rw [Set.ncard_coe_finset, Nat.add_assoc, Nat.add_comm (S.card ^ 2)]
      exact Nat.add_le_add_left hcard _

theorem greedySidonStage_card_cube_bound (n : ℕ) : n ≤ 3 * (greedySidonStage n).card ^ 3 := by
  set k := (greedySidonStage n).card
  apply (greedySidonStage_card_bound n).trans
  change k + k ^ 2 + k ^ 3 ≤ 3 * k ^ 3
  by_cases hk : k = 0
  · simp [hk]
  · have hk₁ : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have h₁ : k ≤ k ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left k hk₁
    have h₂ : k ^ 2 ≤ k ^ 3 := by
      rw [pow_succ k 2]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k ^ 2) hk₁
    omega

theorem greedySidonSet_infinite : greedySidonSet.Infinite := by
  intro hfinite
  let n := 3 * greedySidonSet.ncard ^ 3 + 1
  have hcard : (greedySidonStage n).card ≤ greedySidonSet.ncard := by
    rw [← greedySidonSet_count]
    exact Set.ncard_le_ncard Set.inter_subset_right hfinite
  have h := (greedySidonStage_card_cube_bound n).trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hcard 3))
  omega

open Filter Asymptotics

/-- The greedy Sidon set has at least `(n / 3)^(1/3)` elements in `[1, n]`. -/
theorem greedySidonSet_count_lower_bound (n : ℕ) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤
      (3 : ℝ) ^ (1 / 3 : ℝ) * ((Set.Icc 1 n ∩ greedySidonSet).ncard : ℝ) := by
  rw [greedySidonSet_count]
  let k : ℝ := (greedySidonStage n).card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hn : (n : ℝ) ≤ 3 * k ^ (3 : ℕ) := by
    dsimp [k]
    exact_mod_cast greedySidonStage_card_cube_bound n
  calc
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (3 * k ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by norm_num)
    _ = (3 : ℝ) ^ (1 / 3 : ℝ) * k := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hk _), ← Real.rpow_natCast_mul hk]
      norm_num

theorem exists_infinite_sidon_cube_root :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop]
        fun n => (((Set.Icc 1 n) ∩ A).ncard : ℝ) := by
  refine ⟨greedySidonSet, greedySidonSet_infinite, greedySidonSet_isSidon,
    Asymptotics.isBigO_iff.mpr ⟨(3 : ℝ) ^ (1 / 3 : ℝ), Eventually.of_forall ?_⟩⟩
  intro n
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact greedySidonSet_count_lower_bound n

end ErdosSwarm.Erdos39
