import ErdosSwarm.Erdos91EightCert
import Mathlib.Data.Finset.Sort

/-!
# Covering five-element sets of distance profiles

Starting with the empty list, prepend smaller indices to enumerate sorted lists. On adding
`i`, discard a candidate if its suffix contains all the remaining indices of a refutation
starting with `i`. Every subset of a set avoiding the refutations survives its own level.
-/

namespace ErdosSwarm.Erdos91.ThreeDistance.Replay
open Cert

private def tailsAt (bad : List (List ℕ)) (i : ℕ) : List (List ℕ) :=
  bad.filterMap fun
    | [] => none
    | j :: rest => if i = j then some rest else none

private theorem cons_mem_of_mem_tailsAt {bad : List (List ℕ)} {i : ℕ}
    {rest : List ℕ} (h : rest ∈ tailsAt bad i) : i :: rest ∈ bad := by
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp h
  cases t with
  | nil => simp at he
  | cons j t =>
    by_cases hij : i = j
    · subst j
      simp at he
      exact he ▸ ht
    · simp [hij] at he

/-- Surviving increasing lists of a given length, pruned by the supplied refutations. -/
def survivors (bad : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    let prev := survivors bad n
    (List.range 27).flatMap fun i =>
      let forbidden := tailsAt bad i
      (prev.filter fun rest =>
        (rest.all fun j => decide (i < j)) &&
        !(forbidden.any fun t => t.all fun j => rest.contains j)).map (i :: ·)

private theorem mem_survivors {bad : List (List ℕ)} {l : List ℕ}
    (hs : l.Pairwise (· < ·)) (hb : ∀ i ∈ l, i < 27) (ha : ∀ t ∈ bad, ¬ t ⊆ l) :
    l ∈ survivors bad l.length := by
  induction l with
  | nil => simp [survivors]
  | cons i l ih =>
    obtain ⟨hl, htl⟩ := List.pairwise_cons.mp hs
    have hprev := ih htl (fun j hj => hb j (List.mem_cons_of_mem _ hj))
      fun t ht h => ha t ht (List.Subset.trans h (List.subset_cons_self ..))
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr (hb i List.mem_cons_self), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
    refine List.mem_filter.mpr ⟨hprev, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · simpa using hl
    · simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true, List.contains_iff_mem]
      intro t ht
      by_contra! hall
      apply ha (i :: t) (cons_mem_of_mem_tailsAt ht)
      exact List.cons_subset_cons _ hall

/-- An empty fifth level certifies that every set of at least five indices contains an
entire refuted list. Only this implication is needed from the enumeration. -/
theorem exists_refutation_of_empty {refs : List Ref}
    (hempty : survivors (refs.map Ref.P) 5 = []) {S : Finset (Fin 27)} (hS : 5 ≤ S.card) :
    ∃ r ∈ refs, ∀ i ∈ r.P, ∃ q ∈ S, (q : ℕ) = i := by
  have hcard : 5 ≤ (S.image Fin.val).card := by
    rwa [Finset.card_image_of_injective _ Fin.val_injective]
  obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq hcard
  have hmem (i : ℕ) (hi : i ∈ U.sort) : ∃ q ∈ S, (q : ℕ) = i :=
    Finset.mem_image.mp (hUS ((Finset.mem_sort _).mp hi))
  by_contra hnone
  have hm := mem_survivors (bad := refs.map Ref.P) U.sortedLT_sort.pairwise
    (fun i hi => by obtain ⟨q, _, rfl⟩ := hmem i hi; exact q.isLt) (by
      intro t ht h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact hnone ⟨r, hr, fun i hi => hmem i (h hi)⟩)
  rw [Finset.length_sort, hU, hempty] at hm
  exact List.not_mem_nil hm

/-- Combine the kernel-checked arithmetic and the empty fifth level for one base label. -/
theorem not_equations_of_empty {refs : List Ref} {x y : ℝ} {base : ℕ} (hL : Labels x y base)
    (hc : refs.all (checkRef base) = true) (hempty : survivors (refs.map Ref.P) 5 = [])
    {S : Finset (Fin 27)} (hS : 5 ≤ S.card) : ¬ Equations x y (lab x y base) S := by
  obtain ⟨r, hr, hT⟩ := exists_refutation_of_empty hempty hS
  exact not_equations_of_checkRef hL (List.all_eq_true.mp hc r hr) hT

end ErdosSwarm.Erdos91.ThreeDistance.Replay
