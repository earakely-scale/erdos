import FormalConjectures.ErdosProblems.«669»
import ErdosSwarm.Erdos588Monotone
import ErdosSwarm.Erdos669PairBound

/-!
# Erdős #669: the case `k = 2`, `f₂(n) = F₂(n) = n.choose 2`

The pinned Formal Conjectures file `ErdosProblems/669.lean` defines `Erdos669.maxLinesExactly k n`
(`f_k(n)`, lines with exactly `k` points) and `Erdos669.maxLinesAtLeast k n` (`F_k(n)`, lines with
at least `k` points), maximized over all `n`-point sets in `ℝ²` with no collinearity condition.
It states `erdos_669.variants.k_two : f₂(n) = n.choose 2 ∧ F₂(n) = n.choose 2`, which we prove here.

* **Upper bound, every set** (`ncard_linesWithAtLeastPointsFor_two_le`, `maxLinesAtLeast_two_le`).
  A line through at least two points of `S` is spanned by a pair of them, so there are at most
  `S.card.choose 2` of them. This is the accepted step-1 pair bound of
  `ErdosSwarm.Erdos669PairBound` (`choose_two_mul_ncard_linesWithAtLeastPointsFor_le`,
  `choose_two_mul_maxLinesAtLeast_le`) at `k = 2`.
* **General position** (`exists_finset_nonCollinearFor_three`). For every `n` there is an
  `n`-point set with no three collinear points. We add points one at a time, each on no line
  through two earlier points, using the accepted padding lemmas
  `ErdosSwarm.Erdos588.exists_notMem_forall_notMem_line` and `nonCollinearFor_insert`.
* **Lower bound** (`ncard_linesWithPointsFor_two`). With no three collinear points, the line
  through `p ≠ q` meets `S` in exactly `{p, q}` (`inter_eq_pair`). So every spanned line has exactly
  two points, and distinct pairs span distinct lines: there are exactly `S.card.choose 2` lines
  with exactly two points.

With the pinned, proved `exactly_le_atLeast` (`f_k(n) ≤ F_k(n)`) this gives
`n.choose 2 ≤ f₂(n) ≤ F₂(n) ≤ n.choose 2` (`k_two`), including `n = 0, 1`, where all are `0`.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos669.KTwo

/-- The affine span of a finite set of points; on a 2-element set `{p, q}` it is `line[ℝ, p, q]`. -/
noncomputable def spanOf (t : Finset ℝ²) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ (t : Set ℝ²)

theorem spanOf_pair (p q : ℝ²) [DecidableEq ℝ²] : spanOf {p, q} = line[ℝ, p, q] := by
  simp only [spanOf, Finset.coe_insert, Finset.coe_singleton]

/-- **Upper bound, every set.** At most `S.card.choose 2` lines contain two or more points of a
finite set `S ⊆ ℝ²`. This is the accepted step-1 pair bound
`ErdosSwarm.Erdos669.choose_two_mul_ncard_linesWithAtLeastPointsFor_le` at `k = 2`, where
`(2).choose 2 = 1`. -/
theorem ncard_linesWithAtLeastPointsFor_two_le (S : Finset ℝ²) :
    (_root_.Erdos669.linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard ≤ S.card.choose 2 := by
  simpa using ErdosSwarm.Erdos669.choose_two_mul_ncard_linesWithAtLeastPointsFor_le S 2

/-- **General position.** For every `n` there is an `n`-point set in `ℝ²` with no three collinear
points. Built by adding one point at a time, each on no line through two earlier points. -/
theorem exists_finset_nonCollinearFor_three (n : ℕ) :
    ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 3 (S : Set ℝ²) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, Finset.card_empty, ?_⟩
    intro A hA _ hcard _
    rw [Finset.coe_empty, Set.subset_empty_iff] at hA
    rw [hA, Set.ncard_empty] at hcard
    exact absurd hcard (by norm_num)
  | succ n ih =>
    obtain ⟨S, hS, hnc⟩ := ih
    obtain ⟨p, hpS, hp⟩ := ErdosSwarm.Erdos588.exists_notMem_forall_notMem_line S.finite_toSet
    refine ⟨insert p S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h ↦ hpS (Finset.mem_coe.2 h)), hS]
    · rw [Finset.coe_insert]
      exact ErdosSwarm.Erdos588.nonCollinearFor_insert le_rfl
        (fun a ha b hb _ ↦ hp a ha b hb) hnc

/-- With no three collinear points, the line through two distinct points `p, q` of `S` meets `S`
in exactly `{p, q}`. -/
theorem inter_eq_pair {S : Set ℝ²} (hS : NonCollinearFor 3 S) {p q : ℝ²} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) : (line[ℝ, p, q] : Set ℝ²) ∩ S = {p, q} := by
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    by_contra hne
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    refine hS {x, p, q} ?_ (Set.toFinite _) ?_
      (collinear_insert_of_mem_affineSpan_pair (SetLike.mem_coe.1 hx))
    · intro y hy
      rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hxS
      · exact hp
      · exact hq
    · rw [Set.ncard_insert_of_notMem (by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact hne), Set.ncard_pair hpq]
  · intro hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨SetLike.mem_coe.2 (left_mem_affineSpan_pair ℝ _ _), hp⟩
    · exact ⟨SetLike.mem_coe.2 (right_mem_affineSpan_pair ℝ _ _), hq⟩

/-- In a set with no three collinear points, a 2-element subset `t` is recovered from its span:
the span meets `S` in exactly `t`. -/
theorem spanOf_inter {S : Finset ℝ²} (hS : NonCollinearFor 3 (S : Set ℝ²)) {t : Finset ℝ²}
    (ht : t ∈ S.powersetCard 2) : (spanOf t : Set ℝ²) ∩ S = t := by
  classical
  rw [Finset.mem_powersetCard] at ht
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ht.2
  have hp : p ∈ S := ht.1 (by simp)
  have hq : q ∈ S := ht.1 (by simp)
  rw [spanOf_pair, Finset.coe_pair]
  exact inter_eq_pair hS (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq

/-- **Lower bound.** A finite set with no three collinear points has exactly `S.card.choose 2`
lines with exactly two of its points. -/
theorem ncard_linesWithPointsFor_two {S : Finset ℝ²} (hS : NonCollinearFor 3 (S : Set ℝ²)) :
    (linesWithPointsFor 2 (S : Set ℝ²)).ncard = S.card.choose 2 := by
  classical
  have heq : linesWithPointsFor 2 (S : Set ℝ²) =
      (((S.powersetCard 2).image spanOf : Finset (AffineSubspace ℝ ℝ²)) : Set _) := by
    ext L
    rw [Finset.coe_image]
    constructor
    · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
      refine ⟨{p, q}, ?_, spanOf_pair p q⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hpq⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.1 hp
      · exact Finset.mem_coe.1 hq
    · rintro ⟨t, ht, rfl⟩
      have ht' := Finset.mem_coe.1 ht
      rw [Finset.mem_powersetCard] at ht'
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ht'.2
      have hp : p ∈ S := ht'.1 (by simp)
      have hq : q ∈ S := ht'.1 (by simp)
      rw [spanOf_pair]
      refine ⟨⟨p, Finset.mem_coe.2 hp, q, Finset.mem_coe.2 hq, hpq, rfl⟩, ?_⟩
      rw [inter_eq_pair hS (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq, Set.ncard_pair hpq]
  have hinj : Set.InjOn spanOf (S.powersetCard 2 : Set (Finset ℝ²)) := by
    intro t ht u hu htu
    have h1 := spanOf_inter hS (Finset.mem_coe.1 ht)
    have h2 := spanOf_inter hS (Finset.mem_coe.1 hu)
    rw [htu, h2] at h1
    exact Finset.coe_injective h1.symm
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]

/-- `n.choose 2 ≤ f₂(n)`: take an `n`-point set in general position. -/
theorem choose_two_le_maxLinesExactly_two (n : ℕ) :
    n.choose 2 ≤ _root_.Erdos669.maxLinesExactly 2 n := by
  obtain ⟨S, hS, hnc⟩ := exists_finset_nonCollinearFor_three n
  refine le_csSup (_root_.Erdos669.lineCountsExactly_bddAbove 2 n) ⟨S, hS, ?_⟩
  rw [ncard_linesWithPointsFor_two hnc, hS]

/-- `F₂(n) ≤ n.choose 2`: the accepted step-1 bound
`ErdosSwarm.Erdos669.choose_two_mul_maxLinesAtLeast_le` at `k = 2`. -/
theorem maxLinesAtLeast_two_le (n : ℕ) : _root_.Erdos669.maxLinesAtLeast 2 n ≤ n.choose 2 := by
  simpa using ErdosSwarm.Erdos669.choose_two_mul_maxLinesAtLeast_le (le_refl 2) n

/-- **Erdős #669, `k = 2`.** `f₂(n) = F₂(n) = n.choose 2`, the statement of the pinned
`Erdos669.erdos_669.variants.k_two`. -/
theorem k_two (n : ℕ) :
    _root_.Erdos669.maxLinesExactly 2 n = n.choose 2 ∧
      _root_.Erdos669.maxLinesAtLeast 2 n = n.choose 2 := by
  have h1 := choose_two_le_maxLinesExactly_two n
  have h2 := maxLinesAtLeast_two_le n
  have h3 := _root_.Erdos669.erdos_669.variants.exactly_le_atLeast 2 n
  omega

end ErdosSwarm.Erdos669.KTwo
