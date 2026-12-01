import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card

/-!
# Counting for Erdős Problem 28

Each represented natural number up to `N` is the sum of an unordered pair, with repetition
allowed, from the initial segment of the basis. The parity of the number of ordered representations
is determined by the diagonal pair.
-/

open scoped Pointwise

namespace ErdosSwarm.Erdos28

/-- The initial segment of a cofinite additive basis has enough unordered pairs to cover all
integers up to `N`, after subtracting the total number of exceptions. -/
theorem initialSegment_choose_bound (A : Set ℕ) (h : (A + A)ᶜ.Finite) (N : ℕ) :
    N + 1 ≤ ((A ∩ Set.Iic N).ncard + 1).choose 2 + (A + A)ᶜ.ncard := by
  classical
  have hfinite : (A ∩ Set.Iic N).Finite := (Set.finite_Iic N).subset Set.inter_subset_right
  let segment := hfinite.toFinset
  let pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩
  have hcover : Finset.range (N + 1) ⊆ segment.sym2.image pairSum ∪ h.toFinset := by
    intro n hn
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    rw [Finset.mem_union]
    by_cases hmem : n ∈ A + A
    · obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hmem
      left
      apply Finset.mem_image.mpr
      refine ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hfinite.mem_toFinset.mpr ⟨ha, Nat.le_trans (Nat.le_add_right _ _) hnN⟩
      · exact hfinite.mem_toFinset.mpr ⟨hb, Nat.le_trans (Nat.le_add_left _ _) hnN⟩
    · exact Or.inr (h.mem_toFinset.mpr hmem)
  calc
    N + 1 = (Finset.range (N + 1)).card := (Finset.card_range _).symm
    _ ≤ (segment.sym2.image pairSum ∪ h.toFinset).card := Finset.card_le_card hcover
    _ ≤ (segment.sym2.image pairSum).card + h.toFinset.card := Finset.card_union_le _ _
    _ ≤ segment.sym2.card + h.toFinset.card := Nat.add_le_add_right Finset.card_image_le _
    _ = ((A ∩ Set.Iic N).ncard + 1).choose 2 + (A + A)ᶜ.ncard := by
      rw [Finset.card_sym2, Set.ncard_eq_toFinset_card _ hfinite, Set.ncard_eq_toFinset_card _ h]

/-- The square of the size of the initial segment plus the total number of exceptions bounds
the number of integers up to `N`. -/
theorem initialSegment_sq_bound (A : Set ℕ) (h : (A + A)ᶜ.Finite) (N : ℕ) :
    N + 1 ≤ (A ∩ Set.Iic N).ncard ^ 2 + (A + A)ᶜ.ncard := by
  have choose_le_sq (m : ℕ) : (m + 1).choose 2 ≤ m ^ 2 := by
    rcases m with _ | m
    · decide
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    rw [pow_two]
    calc
      (m + 1 + 1) * (m + 1) ≤ (2 * (m + 1)) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((m + 1) * (m + 1)) := by ac_rfl
  exact (initialSegment_choose_bound A h N).trans (Nat.add_le_add_right (choose_le_sq _) _)

open AdditiveCombinatorics Filter

/-- The swap of the two summands pairs off all ordered representations except the diagonal. -/
theorem sumRep_odd_iff (A : Set ℕ) (n : ℕ) :
    Odd (sumRep A n) ↔ Even n ∧ n / 2 ∈ A := by
  classical
  let reps := (Finset.antidiagonal n).filter (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let rising := reps.filter (fun p ↦ p.1 < p.2)
  let falling := reps.filter (fun p ↦ p.2 < p.1)
  let diagonal := reps.filter (fun p ↦ p.1 = p.2)
  have mem_reps (p : ℕ × ℕ) : p ∈ reps ↔ p.1 + p.2 = n ∧ p.1 ∈ A ∧ p.2 ∈ A := by
    simp [reps]
  have swap_mem (p : ℕ × ℕ) : p.swap ∈ reps ↔ p ∈ reps := by
    simp only [mem_reps, Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2, and_comm (a := p.2 ∈ A)]
  have hswap : rising.card = falling.card := by
    refine Finset.card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [falling, swap_mem] using (Finset.mem_filter.mp hp)
    · intro p hp
      simpa [rising, swap_mem] using (Finset.mem_filter.mp hp)
    · simp
    · simp
  have hsplit : (rising ∪ falling) ∪ diagonal = reps := by
    ext p
    simp only [Finset.mem_union, rising, falling, diagonal, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hp, hlt⟩)
      · exact Or.inr ⟨hp, heq⟩
      · exact Or.inl (Or.inr ⟨hp, hgt⟩)
  have hrf : Disjoint rising falling := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_filter.mp hp).2.not_gt (Finset.mem_filter.mp hq).2
  have hdiag : Disjoint (rising ∪ falling) diagonal := by
    rw [Finset.disjoint_left]
    intro p hp hd
    have heq := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_filter.mp hp).2.ne heq
    · exact (Finset.mem_filter.mp hp).2.ne heq.symm
  have hcard : sumRep A n = 2 * rising.card + diagonal.card := by
    rw [sumRep_def]
    change reps.card = _
    rw [← hsplit, Finset.card_union_of_disjoint hdiag,
      Finset.card_union_of_disjoint hrf, ← hswap]
    omega
  have mem_diagonal (p : ℕ × ℕ) :
      p ∈ diagonal ↔ (Even n ∧ n / 2 ∈ A) ∧ p = (n / 2, n / 2) := by
    rcases p with ⟨a, b⟩
    simp only [diagonal, Finset.mem_filter, mem_reps, Prod.mk.injEq, Nat.even_iff]
    constructor
    · rintro ⟨⟨hsum, ha, _⟩, heq⟩
      have hfst : a = n / 2 := by omega
      exact ⟨⟨by omega, hfst ▸ ha⟩, hfst, heq.symm.trans hfst⟩
    · rintro ⟨⟨heven, ha⟩, hfst, hsnd⟩
      exact ⟨⟨by omega, hfst.symm ▸ ha, hsnd.symm ▸ ha⟩, hfst.trans hsnd.symm⟩
  by_cases h : Even n ∧ n / 2 ∈ A
  · have hd : diagonal = {(n / 2, n / 2)} := by
      ext p
      simp [mem_diagonal, h]
    rw [hcard, hd, Finset.card_singleton]
    exact iff_of_true (odd_two_mul_add_one _) h
  · have hd : diagonal = ∅ := by
      ext p
      simp [mem_diagonal, h]
    rw [hcard, hd, Finset.card_empty, Nat.add_zero]
    exact iff_of_false (Nat.not_odd_iff_even.mpr (even_two_mul _)) h

/-- Every sufficiently large odd integer has at least two ordered representations. -/
theorem two_le_limsup_sumRep (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    2 ≤ limsup (fun n : ℕ ↦ (sumRep A n : ℕ∞)) atTop := by
  classical
  obtain ⟨B, hB⟩ := h.bddAbove
  apply le_limsup_of_frequently_le'
  rw [frequently_atTop]
  intro N
  let n := 2 * (max B N) + 1
  have hBn : B < n := by
    have := le_max_left B N
    dsimp [n]
    omega
  refine ⟨n, ?_, ?_⟩
  · have := le_max_right B N
    dsimp [n]
    omega
  have hn : n ∈ A + A := by
    by_contra hn
    exact hBn.not_ge (hB hn)
  have hpos : 0 < sumRep A n := by
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hn
    rw [sumRep_def, Finset.card_pos]
    exact ⟨(a, b), by simp [hab, ha, hb]⟩
  have heven : Even (sumRep A n) := by
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hnEven := ((sumRep_odd_iff A n).mp hodd).1
    rw [Nat.even_iff] at hnEven
    dsimp [n] at hnEven
    omega
  exact_mod_cast (show 2 ≤ sumRep A n by
    obtain ⟨k, hk⟩ := heven
    omega)

end ErdosSwarm.Erdos28
