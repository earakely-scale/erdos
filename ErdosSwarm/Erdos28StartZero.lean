import ErdosSwarm.Erdos28SearchCriterion

/-!
# Erdős Problem 28 only needs sets with `A + A = ℕ`

Adding a finite set `F` to `A` raises every ordered representation count by at most `2 * |F|`.
A cofinite additive basis becomes an exact one after adding an initial segment, so Problem 28
holds if and only if every `A` with `A + A = ℕ` has unbounded representation counts. In the
finite obstruction criterion and in the search criterion it is therefore enough to start the
windows at `0`.

These are only reformulations: they give no new bound for the limsup.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- Adding a finite set `F` raises each ordered representation count by at most `2 * |F|`. -/
theorem sumRep_union_le (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    sumRep (A ∪ F) n ≤ sumRep A n + 2 * F.card := by
  classical
  rw [sumRep_def, sumRep_def]
  refine (card_le_card (t := (antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A) ∪
    (F.image (fun a => (a, n - a)) ∪ F.image (fun a => (n - a, a)))) ?_).trans ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, ha, hb⟩ := (@mem_filter _ _ (_) _ _).1 hp
    have hab' : a + b = n := mem_antidiagonal.1 hab
    simp only [mem_union, mem_filter, mem_image, Prod.mk.injEq]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl ⟨hab, ha, hb⟩
      · exact Or.inr (Or.inr ⟨b, hb, by omega, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl, by omega⟩)
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have h2 := card_union_le (F.image fun a => (a, n - a)) (F.image fun a => (n - a, a))
  have h3 : (F.image fun a => (a, n - a)).card ≤ F.card := card_image_le
  have h4 : (F.image fun a => (n - a, a)).card ≤ F.card := card_image_le
  omega

/-- The windows starting at `0` are all feasible for the cap `B` if and only if some `A` with
`A + A = ℕ` has all its representation counts at most `B`. -/
theorem forall_feasibleWindow_zero_iff (B : ℕ) :
    (∀ N, FeasibleWindow 0 B N) ↔
      ∃ A : Set ℕ, A + A = Set.univ ∧ ∀ n, sumRep A n ≤ B := by
  rw [forall_feasibleWindow_iff]
  refine exists_congr fun A => ?_
  simp only [Nat.zero_le, ge_iff_le, true_implies, forall_and, Set.eq_univ_iff_forall]
  refine and_congr_left fun _ => forall_congr' fun n => ?_
  rw [Nat.one_le_iff_ne_zero, Ne, sumRep_eq_zero_iff_not_mem_add, not_not]

/-- A set that meets the bounds from `H` onwards gives one that meets them everywhere, at the
cost of raising the cap from `B` to `B + 3 * H`. -/
theorem feasibleWindow_zero_of_forall {H B : ℕ} (h : ∀ N, FeasibleWindow H B N) (N : ℕ) :
    FeasibleWindow 0 (B + 3 * H) N := by
  obtain ⟨A, hA⟩ := (forall_feasibleWindow_iff H B).1 h
  refine (forall_feasibleWindow_zero_iff _).2 ⟨A ∪ (range H : Finset ℕ), ?_, fun n => ?_⟩ N
  · refine Set.eq_univ_iff_forall.2 fun n => ?_
    rcases lt_or_ge n H with hn | hn
    · have h0 : (0 : ℕ) ∈ A ∪ (range H : Finset ℕ) := Or.inr (by simp; omega)
      exact ⟨0, h0, n, Or.inr (by simpa using hn), zero_add n⟩
    · have hmem : n ∈ A + A := by
        by_contra hcon
        have := (sumRep_eq_zero_iff_not_mem_add _ _).2 hcon
        have := (hA n hn).1
        omega
      exact Set.add_subset_add Set.subset_union_left Set.subset_union_left hmem
  · have hF := sumRep_union_le A (range H) n
    rw [card_range] at hF
    rcases lt_or_ge n H with hn | hn
    · have hle : sumRep A n ≤ n + 1 := by
        classical
        rw [sumRep_def, ← Nat.card_antidiagonal n]
        exact card_filter_le _ _
      omega
    · have := (hA n hn).2
      omega

/-- In the finite obstruction criterion for Problem 28 it is enough to start at `0`. The right
side is the open part. -/
theorem erdos_28_iff_finite_obstructions_zero :
    (type_of% @_root_.Erdos28.erdos_28) ↔ ∀ B : ℕ, ∃ N, ¬ FeasibleWindow 0 B N := by
  rw [erdos_28_iff_finite_obstructions]
  constructor
  · intro h B
    obtain ⟨N, _, hN⟩ := h 0 B
    exact ⟨N, hN⟩
  · intro h H B
    by_contra! hcon
    obtain ⟨N, hN⟩ := h (B + 3 * H)
    refine hN (feasibleWindow_zero_of_forall (fun M => ?_) N)
    rcases le_or_gt H M with hM | hM
    · exact hcon M hM
    · exact ⟨∅, empty_subset _, fun n hn hH => by omega⟩

/-- Problem 28 holds if and only if the verified search from `0` fails at some cutoff for every
cap. -/
theorem erdos_28_iff_search_zero :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ B : ℕ, ∃ N, Erdos28Windows.search 0 B N = false := by
  simp only [search_eq_false_iff]
  exact erdos_28_iff_finite_obstructions_zero

/-- Problem 28 holds if and only if every `A` with `A + A = ℕ` has unbounded representation
counts. -/
theorem erdos_28_iff_exact_bases :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, A + A = Set.univ → ∀ B : ℕ, ∃ n, B < sumRep A n := by
  rw [erdos_28_iff_finite_obstructions_zero]
  constructor
  · intro h A hA B
    by_contra! hcon
    obtain ⟨N, hN⟩ := h B
    exact hN ((forall_feasibleWindow_zero_iff B).2 ⟨A, hA, hcon⟩ N)
  · intro h B
    by_contra! hcon
    obtain ⟨A, hA, hle⟩ := (forall_feasibleWindow_zero_iff B).1 hcon
    obtain ⟨n, hn⟩ := h A hA B
    exact (hle n).not_gt hn

end ErdosSwarm.Erdos28
