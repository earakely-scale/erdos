import ErdosSwarm.Erdos39
import Mathlib.Order.KonigLemma

/-!
# Simultaneous finite prefix conditions for a Sidon set

The admissible prefixes at each cutoff form a finite level. Restriction takes a
prefix on a higher level to one on a lower level because every witness satisfies
the tests at all smaller cutoffs. Kőnig's infinity lemma selects compatible
prefixes. Their limit is Sidon since any four elements occur in one prefix.
-/

namespace ErdosSwarm.Erdos39

open Finset

/-- The members of `A` in the positive closed interval `[1,n]`. -/
noncomputable def positivePrefix (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact (Icc 1 n).filter (· ∈ A)

@[simp] theorem mem_positivePrefix {A : Set ℕ} {n x : ℕ} :
    x ∈ positivePrefix A n ↔ x ∈ Icc 1 n ∧ x ∈ A := by
  classical exact mem_filter

theorem card_positivePrefix (A : Set ℕ) (n : ℕ) :
    (positivePrefix A n).card = (Set.Icc 1 n ∩ A).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private lemma restrict_twice (S : Finset ℕ) {n M : ℕ} (h : n ≤ M) :
    (S ∩ Icc 1 M) ∩ Icc 1 n = S ∩ Icc 1 n := by
  rw [inter_assoc, inter_eq_right.mpr (Icc_subset_Icc_right h)]

@[ext] private structure PrefixLevel (P : ℕ → Finset ℕ → Prop) (M : ℕ) where
  points : Finset ℕ
  subset_Icc : points ⊆ Icc 1 M
  sidon : IsSidon (points : Set ℕ)
  passes : ∀ n ≤ M, P n (points ∩ Icc 1 n)

private instance (P : ℕ → Finset ℕ → Prop) (M : ℕ) : Finite (PrefixLevel P M) :=
  Finite.of_injective
    (fun s : PrefixLevel P M => (⟨s.points, mem_powerset.mpr s.subset_Icc⟩ : (Icc 1 M).powerset))
    (fun _ _ h => PrefixLevel.ext (congrArg (fun t : (Icc 1 M).powerset => t.val) h))

private def restrictLevel {P : ℕ → Finset ℕ → Prop} {n M : ℕ} (h : n ≤ M)
    (s : PrefixLevel P M) : PrefixLevel P n :=
  ⟨s.points ∩ Icc 1 n, inter_subset_right, Set.IsSidon.subset s.sidon inter_subset_left,
    fun k hk => (restrict_twice s.points hk).symm ▸ s.passes k (hk.trans h)⟩

/-- A single Sidon set passes every prefix test exactly when every cutoff has
a finite Sidon witness passing all tests through that cutoff. -/
theorem exists_isSidon_prefix_iff (P : ℕ → Finset ℕ → Prop) :
    (∃ A : Set ℕ, IsSidon A ∧ ∀ n, P n (positivePrefix A n)) ↔
      ∀ M, ∃ S ⊆ Icc 1 M, IsSidon (S : Set ℕ) ∧ ∀ n ≤ M, P n (S ∩ Icc 1 n) := by
  constructor
  · rintro ⟨A, hA, hP⟩ M
    refine ⟨positivePrefix A M, fun _ hx => (mem_positivePrefix.mp hx).1,
      Set.IsSidon.subset hA (fun _ hx => (mem_positivePrefix.mp hx).2), ?_⟩
    intro n hn
    have heq : positivePrefix A M ∩ Icc 1 n = positivePrefix A n := by
      ext x
      simp only [mem_inter, mem_positivePrefix]
      exact ⟨fun ⟨⟨_, ha⟩, ht⟩ => ⟨ht, ha⟩,
        fun ⟨ht, ha⟩ => ⟨⟨Icc_subset_Icc_right hn ht, ha⟩, ht⟩⟩
    exact heq ▸ hP n
  · intro h
    have (M : ℕ) : Nonempty (PrefixLevel P M) := by
      obtain ⟨S, hSM, hS, hP⟩ := h M
      exact ⟨⟨S, hSM, hS, hP⟩⟩
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := PrefixLevel P) restrictLevel
      (fun _ s => PrefixLevel.ext (inter_eq_left.mpr s.subset_Icc))
      (fun _ _ _ hij _ s => PrefixLevel.ext (restrict_twice s.points hij))
      (fun _ _ => Set.toFinite _)
    let A : Set ℕ := {x | x ∈ (f x).points}
    have agrees {x n : ℕ} (hxn : x ≤ n) : x ∈ A ↔ x ∈ (f n).points := by
      have heq : (f n).points ∩ Icc 1 x = (f x).points := congrArg PrefixLevel.points (hf hxn)
      change x ∈ (f x).points ↔ _
      rw [← heq, mem_inter]
      exact and_iff_left_of_imp fun hx => mem_Icc.mpr ⟨(mem_Icc.mp ((f n).subset_Icc hx)).1, le_rfl⟩
    refine ⟨A, ?_, ?_⟩
    · intro a ha b hb c hc d hd heq
      apply (f (a + b + c + d)).sidon a ?_ b ?_ c ?_ d ?_ heq <;>
        exact (agrees (by omega)).mp (by assumption)
    · intro n
      have heq : positivePrefix A n = (f n).points := by
        ext x
        rw [mem_positivePrefix]
        exact ⟨fun ⟨ht, ha⟩ => (agrees (mem_Icc.mp ht).2).mp ha, fun hx =>
          have ht := (f n).subset_Icc hx
          ⟨ht, (agrees (mem_Icc.mp ht).2).mpr hx⟩⟩
      simpa only [heq, inter_eq_left.mpr (f n).subset_Icc] using (f n).passes n le_rfl

/-- Compactness for simultaneous lower bounds on the positive prefix counts in
the normalization of Formal Conjectures' Erdős #39. -/
theorem exists_isSidon_ncard_ge_iff (b : ℕ → ℕ) :
    (∃ A : Set ℕ, IsSidon A ∧ ∀ n, b n ≤ (Set.Icc 1 n ∩ A).ncard) ↔
      ∀ M, ∃ S ⊆ Icc 1 M, IsSidon (S : Set ℕ) ∧ ∀ n ≤ M, b n ≤ (S ∩ Icc 1 n).card := by
  simpa only [card_positivePrefix] using exists_isSidon_prefix_iff (fun n S => b n ≤ S.card)

end ErdosSwarm.Erdos39
