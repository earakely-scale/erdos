import Mathlib
import FormalConjectures.ErdosProblems.«36»

/-!
# Erdős #36: Erdős's lower bound `1/4` for the minimum overlap problem

FC `Erdos36.minimum_overlap.variants.lower.erdos_1955` (category `textbook`) states
`1/4 ≤ liminf M(N)/N`, where `M N` is the least possible maximum overlap
`max_k #{(a, b) ∈ A × B : a − b = k}` over all splittings of `{1, …, 2N}` into two halves `A`, `B`.

Erdős's counting argument: every difference `a − b` of `a ∈ A`, `b ∈ B ⊆ {1, …, 2N}` lies in
`[1 − 2N, 2N − 1]`, a set of `4N − 1` integers, and the `N²` pairs of `A × B` are split by their
difference. So some overlap is at least `N² / (4N − 1)`, hence `4 · MaxOverlap A B ≥ N`
(`le_four_mul_maxOverlap`) and `N ≤ 4 · M N` (`le_four_mul_M`). With `M N ≤ N`
(`M_le`, so the quotient is bounded and the `liminf` is not a junk value) this gives the FC
statement (`erdos_1955`).
-/

namespace ErdosSwarm.Erdos36

open Filter Finset _root_.Erdos36

/-- For a fixed difference the first coordinate determines the pair, so an overlap is at most
`|A|`. -/
theorem overlap_le_card (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  unfold Overlap
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (mem_product.mp (mem_filter.mp hp).1).1
  · have hpk := (mem_filter.mp hp).2
    have hqk := (mem_filter.mp hq).2
    exact Prod.ext h (by omega)

theorem bddAbove_range_overlap (A B : Finset ℤ) : BddAbove (Set.range (Overlap A B)) :=
  ⟨A.card, by rintro x ⟨k, rfl⟩; exact overlap_le_card A B k⟩

theorem overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B :=
  le_ciSup (bddAbove_range_overlap A B) k

theorem maxOverlap_le_card (A B : Finset ℤ) : MaxOverlap A B ≤ A.card :=
  ciSup_le fun k => overlap_le_card A B k

/-- The overlaps over all differences in a set `K` containing every `a − b` add up to
`|A| · |B|`. -/
theorem sum_overlap_eq (A B K : Finset ℤ) (hK : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ K) :
    ∑ k ∈ K, Overlap A B k = A.card * B.card := by
  rw [← card_product]
  unfold Overlap
  rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 - p.2) (t := K)]
  · rfl
  · intro p hp
    exact hK p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2

/-- Erdős's counting bound: if `A, B ⊆ {1, …, 2n}` both have `n` elements then
`n ≤ 4 · MaxOverlap A B`. -/
theorem le_four_mul_maxOverlap (n : ℕ) (A B : Finset ℤ) (hA : A ⊆ Icc (1 : ℤ) (2 * n))
    (hB : B ⊆ Icc (1 : ℤ) (2 * n)) (hAc : A.card = n) (hBc : B.card = n) :
    n ≤ 4 * MaxOverlap A B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set K : Finset ℤ := Icc (1 - 2 * (n : ℤ)) (2 * n - 1)
  have hK : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ K := by
    intro a ha b hb
    have h1 := mem_Icc.mp (hA ha)
    have h2 := mem_Icc.mp (hB hb)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum := sum_overlap_eq A B K hK
  have hle : ∑ k ∈ K, Overlap A B k ≤ ∑ _k ∈ K, MaxOverlap A B :=
    sum_le_sum fun k _ => overlap_le_maxOverlap A B k
  rw [hsum, sum_const, smul_eq_mul, hAc, hBc] at hle
  have hKc : K.card + 1 = 4 * n := by
    simp only [K, Int.card_Icc]
    omega
  -- `n * n ≤ (4n − 1) · m` forces `n ≤ 4m`.
  by_contra hlt
  push Not at hlt
  have h4 : (K.card + 1) * MaxOverlap A B < n * n := by
    rw [hKc]
    calc 4 * n * MaxOverlap A B = n * (4 * MaxOverlap A B) := by ring
      _ < n * n := Nat.mul_lt_mul_of_pos_left hlt hn
  have h5 : K.card * MaxOverlap A B ≤ (K.card + 1) * MaxOverlap A B :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- The splittings `M n` ranges over: `A` and `B` cover `{1, …, 2n}` disjointly with equal sizes,
so both are `n`-subsets of `{1, …, 2n}`. -/
theorem card_eq_of_split (n : ℕ) {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Icc (1 : ℤ) (2 * n)) (hc : A.card = B.card) : A.card = n ∧ B.card = n := by
  have := card_union_of_disjoint hd
  rw [hu, Int.card_Icc] at this
  omega

/-- `n ≤ 4 · M n` for every `n`. -/
theorem le_four_mul_M (n : ℕ) : n ≤ 4 * M n := by
  have hne : {x | ∃ (A : Finset ℤ) (B : Finset ℤ) (_ : Disjoint A B)
      (_ : A ∪ B = Icc (1 : ℤ) (2 * n)) (_ : A.card = B.card), MaxOverlap A B = x}.Nonempty := by
    refine ⟨_, Icc (1 : ℤ) n, Icc ((n : ℤ) + 1) (2 * n), ?_, ?_, ?_, rfl⟩
    · rw [disjoint_left]
      intro a ha hb
      have := mem_Icc.mp ha
      have := mem_Icc.mp hb
      omega
    · ext x
      simp only [mem_union, mem_Icc]
      omega
    · simp only [Int.card_Icc]
      omega
  have hmem := Nat.sInf_mem hne
  obtain ⟨A, B, hd, hu, hc, hAB⟩ := hmem
  unfold M
  rw [← hAB]
  obtain ⟨hAc, hBc⟩ := card_eq_of_split n hd hu hc
  exact le_four_mul_maxOverlap n A B (hu ▸ subset_union_left) (hu ▸ subset_union_right) hAc hBc

/-- `M n ≤ n`: the splitting `{1, …, n}`, `{n + 1, …, 2n}` has maximum overlap at most `n`. -/
theorem M_le (n : ℕ) : M n ≤ n := by
  unfold M
  refine (Nat.sInf_le (m := MaxOverlap (Icc (1 : ℤ) n) (Icc ((n : ℤ) + 1) (2 * n))) ?_).trans ?_
  · refine ⟨Icc (1 : ℤ) n, Icc ((n : ℤ) + 1) (2 * n), ?_, ?_, ?_, rfl⟩
    · rw [disjoint_left]
      intro a ha hb
      have := mem_Icc.mp ha
      have := mem_Icc.mp hb
      omega
    · ext x
      simp only [mem_union, mem_Icc]
      omega
    · simp only [Int.card_Icc]
      omega
  · refine (maxOverlap_le_card _ _).trans ?_
    simp only [Int.card_Icc]
    omega

/-- The quotient `M N / N` is at least `1/4` for every `N ≥ 1`. -/
theorem quarter_le_minOverlapQuotient {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) / 4 ≤ MinOverlapQuotient N := by
  unfold MinOverlapQuotient
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN']
  have := le_four_mul_M N
  have h : (N : ℝ) ≤ 4 * (M N : ℝ) := by exact_mod_cast this
  linarith

/-- The quotient `M N / N` is at most `1`. -/
theorem minOverlapQuotient_le_one (N : ℕ) : MinOverlapQuotient N ≤ 1 := by
  unfold MinOverlapQuotient
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_one hN']
    exact_mod_cast M_le N

/-- FC `Erdos36.minimum_overlap.variants.lower.erdos_1955`: `1/4 ≤ liminf M(N)/N`. -/
theorem erdos_1955 : type_of% @_root_.Erdos36.minimum_overlap.variants.lower.erdos_1955 := by
  refine le_liminf_of_le ?_ ?_
  · exact isCoboundedUnder_ge_of_le atTop (fun N => minOverlapQuotient_le_one N)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact quarter_le_minOverlapQuotient hN

end ErdosSwarm.Erdos36
