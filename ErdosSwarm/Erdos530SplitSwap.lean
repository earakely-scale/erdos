import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset

/-!
# The split-swap inequality for Erdős #530

Lemma C in `experiments/erdos530/upper-marginal-sharp/alpha2/NOTES.md` §2
(task t-20fcb0df8f) extends the edge argument of Lemma E in
`upper-marginal-sharp/oddcycle/NOTES.md` (task t-581992d587).
If each choice meets a fixed set `C` at most once, the mean number of common
pivots in `C` over the splits of a pattern is at most one. A split with two
such pivots gives a distinct split with none by exchanging those two vertices.
-/

namespace ErdosSwarm.Erdos530SplitSwap

open Finset

variable {V : Type*} [DecidableEq V]

/-- A choice lies in its input and survives every restriction retaining the choice. -/
def IsConsistent (f : Finset V → Finset V) : Prop :=
  (∀ Y, f Y ⊆ Y) ∧ ∀ Y Z, f Y ⊆ Z → Z ⊆ Y → f Z = f Y

/-- Take the first listed set contained in the input, with the empty set as fallback. -/
def priorityRule : List (Finset V) → Finset V → Finset V
  | [], _ => ∅
  | A :: L, Y => if A ⊆ Y then A else priorityRule L Y

/-- Restricting an input around its first eligible set preserves that set's priority. -/
theorem priorityRule_consistent (L : List (Finset V)) : IsConsistent (priorityRule L) := by
  induction L with
  | nil => exact ⟨fun _ => empty_subset _, fun _ _ _ _ => rfl⟩
  | cons A L ih =>
    constructor
    · intro Y
      by_cases h : A ⊆ Y
      · simp [priorityRule, h]
      · simpa [priorityRule, h] using ih.1 Y
    · intro Y Z hkeep hZY
      by_cases h : A ⊆ Y
      · have hZ : A ⊆ Z := by simpa [priorityRule, h] using hkeep
        simp [priorityRule, h, hZ]
      · have hZ : ¬ A ⊆ Z := fun hAZ => h (hAZ.trans hZY)
        simp only [priorityRule, if_neg h, if_neg hZ] at hkeep ⊢
        exact ih.2 Y Z hkeep hZY

variable {f : Finset V → Finset V} {C : Finset V}

private theorem choice_eq_singleton (hC : ∀ Y, (f Y ∩ C).card ≤ 1)
    {v : V} {Y : Finset V} (hv : v ∈ f Y ∩ C) : f Y ∩ C = {v} :=
  eq_singleton_iff_unique_mem.mpr ⟨hv, fun _ hx => card_le_one_iff.mp (hC Y) hx hv⟩

-- Delete a vertex of C when the enlarged input already chose a different one.
private theorem erase_choice (hf : IsConsistent f) {Y : Finset V} {s t : V}
    (hs : s ∈ C) (hst : s ≠ t) (hY : f Y ∩ C = {t}) : f (Y.erase s) = f Y := by
  have hsY : s ∉ f Y := fun h => hst (mem_singleton.mp (hY ▸ mem_inter.mpr ⟨h, hs⟩))
  apply hf.2 Y (Y.erase s) _ (erase_subset _ _)
  intro v hv
  exact mem_erase.mpr ⟨fun h => hsY (h ▸ hv), hf.1 Y hv⟩

variable [Fintype V]

/-- The pivots of an input are the vertices chosen when inserted into it. -/
def pv (f : Finset V → Finset V) (Y : Finset V) : Finset V :=
  univ.filter fun v => v ∈ f (insert v Y)

-- For a split S disjoint from I the two inputs are I ∪ S and Sᶜ.
private def splitPivots (f : Finset V → Finset V) (C I S : Finset V) : Finset V :=
  pv f (I ∪ S) ∩ pv f Sᶜ ∩ C

private theorem mem_splitPivots {I S : Finset V} {v : V} :
    v ∈ splitPivots f C I S ↔
      v ∈ f (insert v (I ∪ S)) ∩ C ∧ v ∈ f (insert v Sᶜ) ∩ C := by
  simp only [splitPivots, pv, mem_inter, mem_filter, mem_univ, true_and]
  tauto

private theorem splitPivots_subset (I S : Finset V) :
    splitPivots f C I S ⊆ (f (I ∪ S) ∩ C) ∪ (f Sᶜ ∩ C) := by
  intro v hv
  obtain ⟨hL, hR⟩ := mem_splitPivots.mp hv
  by_cases h : v ∈ S
  · exact mem_union_left _ (by simpa only [insert_eq_of_mem (mem_union_right I h)] using hL)
  · exact mem_union_right _ (by simpa only [insert_eq_of_mem (mem_compl.mpr h)] using hR)

-- At a double split these two intersections are the singletons to exchange.
private def swapChoices (f : Finset V → Finset V) (C I S : Finset V) : Finset V :=
  (S \ (f (I ∪ S) ∩ C)) ∪ (f Sᶜ ∩ C)

private theorem swap_double (hf : IsConsistent f) (hC : ∀ Y, (f Y ∩ C).card ≤ 1)
    {I S : Finset V} (hS : S ⊆ univ \ I) (hTwo : (splitPivots f C I S).card = 2) :
    let U := swapChoices f C I S
    U ⊆ univ \ I ∧ (splitPivots f C I U).card = 0 ∧ swapChoices f C I U = S := by
  -- Each side misses at least one of the two pivots in its choice.
  have hbig : 1 < (splitPivots f C I S).card := by omega
  obtain ⟨s, hs, hsMiss⟩ := exists_mem_notMem_of_card_lt_card ((hC Sᶜ).trans_lt hbig)
  obtain ⟨t, ht, htMiss⟩ := exists_mem_notMem_of_card_lt_card ((hC (I ∪ S)).trans_lt hbig)
  obtain ⟨hsL, hsR⟩ := mem_splitPivots.mp hs
  obtain ⟨htL, htR⟩ := mem_splitPivots.mp ht
  have hsS : s ∈ S := by
    by_contra h
    exact hsMiss (by simpa only [insert_eq_of_mem (mem_compl.mpr h)] using hsR)
  have htLout : t ∉ I ∪ S := fun h => htMiss (by simpa only [insert_eq_of_mem h] using htL)
  have hsI := (mem_sdiff.mp (hS hsS)).2
  have htI : t ∉ I := fun h => htLout (mem_union_left _ h)
  have htS : t ∉ S := fun h => htLout (mem_union_right _ h)
  have hst : s ≠ t := fun h => htS (h ▸ hsS)
  have hsLeft := mem_union_right I hsS
  have htRight := mem_compl.mpr htS
  have hOldL : f (I ∪ S) ∩ C = {s} := choice_eq_singleton hC
    (by simpa only [insert_eq_of_mem hsLeft] using hsL)
  have hOldR : f Sᶜ ∩ C = {t} := choice_eq_singleton hC
    (by simpa only [insert_eq_of_mem htRight] using htR)
  have hAugL := choice_eq_singleton hC htL
  have hAugR := choice_eq_singleton hC hsR
  let U := swapChoices f C I S
  have hU : U = insert t (S.erase s) := by
    simp [U, swapChoices, hOldL, hOldR, sdiff_singleton_eq_erase]
  have hLeft : I ∪ U = (insert t (I ∪ S)).erase s := by
    ext v
    simp only [hU, mem_union, mem_erase, mem_insert]
    grind
  have hRight : Uᶜ = (insert s Sᶜ).erase t := by
    ext v
    simp only [hU, mem_compl, mem_erase, mem_insert]
    grind
  have hNewL : f (I ∪ U) ∩ C = {t} := by
    rw [hLeft, erase_choice hf (mem_inter.mp hsL).2 hst hAugL, hAugL]
  have hNewR : f Uᶜ ∩ C = {s} := by
    rw [hRight, erase_choice hf (mem_inter.mp htR).2 hst.symm hAugR, hAugR]
  change U ⊆ univ \ I ∧ (splitPivots f C I U).card = 0 ∧ swapChoices f C I U = S
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]
    exact insert_subset (mem_sdiff.mpr ⟨mem_univ _, htI⟩) ((erase_subset _ _).trans hS)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := splitPivots_subset I U hv
    simp only [hNewL, hNewR, mem_union, mem_singleton] at h
    obtain ⟨hvL, hvR⟩ := mem_splitPivots.mp hv
    rcases h with h | h <;> subst v
    · rw [hRight, insert_erase (mem_insert_of_mem htRight), hAugR, mem_singleton] at hvR
      exact hst hvR.symm
    · rw [hLeft, insert_erase (mem_insert_of_mem hsLeft), hAugL, mem_singleton] at hvL
      exact hst hvL
  · rw [swapChoices, hNewL, hNewR, hU]
    ext v
    simp only [mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]
    grind

-- For weights in {0,1,2}, a zero can pay for each two.
private theorem sum_le_card_of_twos_le_zeros {α : Type*} (P : Finset α) (w : α → ℕ)
    (hb : ∀ a ∈ P, w a ≤ 2)
    (hcount : (P.filter fun a => w a = 2).card ≤ (P.filter fun a => w a = 0).card) :
    ∑ a ∈ P, w a ≤ P.card := by
  have h : (∑ a ∈ P, w a) + (P.filter fun a => w a = 0).card =
      P.card + (P.filter fun a => w a = 2).card := by
    rw [card_filter, card_filter, card_eq_sum_ones P, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have := hb a ha
    split_ifs <;> omega
  omega

/-- Lemma C. The total number of common pivots in `C`, across all splits, is at most
the number of splits whenever each choice meets `C` at most once. -/
theorem split_sum_le (hf : IsConsistent f) (hC : ∀ Y, (f Y ∩ C).card ≤ 1) (I : Finset V) :
    ∑ S ∈ (univ \ I).powerset,
      (pv f (I ∪ S) ∩ pv f (I ∪ ((univ \ I) \ S)) ∩ C).card ≤ 2 ^ (univ \ I).card := by
  let P := (univ \ I).powerset
  let w (S : Finset V) := (splitPivots f C I S).card
  let swap := swapChoices f C I
  have hswap {S} (h : S ∈ P.filter fun S => w S = 2) :
      swap S ∈ P.filter (fun S => w S = 0) ∧ swap (swap S) = S := by
    obtain ⟨hS, hTwo⟩ := mem_filter.mp h
    obtain ⟨hU, hZero, hBack⟩ := swap_double hf hC (mem_powerset.mp hS) hTwo
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr hU, hZero⟩, hBack⟩
  calc
    _ = ∑ S ∈ P, w S := by
      apply sum_congr rfl
      intro S hS
      have hOther : I ∪ ((univ \ I) \ S) = Sᶜ := by
        ext v
        have hSI : v ∈ S → v ∉ I := fun hv => (mem_sdiff.mp ((mem_powerset.mp hS) hv)).2
        simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_compl]
        tauto
      rw [hOther]
      rfl
    _ ≤ P.card := by
      apply sum_le_card_of_twos_le_zeros
      · intro S _
        exact (card_le_card (splitPivots_subset I S)).trans
          ((card_union_le _ _).trans (Nat.add_le_add (hC _) (hC _)))
      · apply card_le_card_of_injOn swap (fun _ h => (hswap h).1)
        intro S hS T hT heq
        exact (hswap hS).2.symm.trans ((congrArg swap heq).trans (hswap hT).2)
    _ = _ := card_powerset _

/-- The split-sum bound for the first eligible member of a priority list. -/
theorem priorityRule_split_sum_le (L : List (Finset V))
    (hC : ∀ Y, (priorityRule L Y ∩ C).card ≤ 1) (I : Finset V) :
    ∑ S ∈ (univ \ I).powerset,
      (pv (priorityRule L) (I ∪ S) ∩ pv (priorityRule L) (I ∪ ((univ \ I) \ S)) ∩ C).card
        ≤ 2 ^ (univ \ I).card :=
  split_sum_le (priorityRule_consistent L) hC I

end ErdosSwarm.Erdos530SplitSwap
