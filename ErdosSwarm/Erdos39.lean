import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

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

end ErdosSwarm.Erdos39
