import ErdosSwarm.Erdos91Hexagon
import ErdosSwarm.Erdos91Mono
import ErdosSwarm.Erdos91Plateau

/-!
# Sizes with non-similar minimizers of planar distinct distances

Write `g n` for the least number of distinct distances determined by `n` points in the
plane. The Lean proofs below use triangular-lattice hexagons to show `2 * g n < n`
for every `n ≥ 97`. The plateau theorem then forces a strict increase of `g` at each
such size with a unique minimizer up to similarity. Non-similar minimizers occur for
infinitely many sizes, and at most `N / 3 + √(3N) + 3` sizes in `[97, N]` have a
unique minimizer.

The module `Erdos91Density` combines the counting theorem below with the square
grid and the density-zero sieve for sums of two squares. It proves that the sizes
with a unique minimizer have natural density zero. The stronger square-grid
estimate `g n = O(n / √(log n))` is due to P. Erdős, *On sets of distances of n
points*, Amer. Math. Monthly 53 (1946), 248–250. The local Formal Conjectures
notes on Problems 89 and 91 give no reference for the density corollary itself.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry Filter Finset

private theorem between_hexagons {n : ℕ} (hn : 2 ≤ n) :
    ∃ t : ℕ, 3 * t * (t + 1) + 1 < n ∧ n ≤ 3 * (t + 1) * (t + 2) + 1 := by
  have hex : ∃ t : ℕ, n ≤ 3 * t * (t + 1) + 1 := ⟨n, by nlinarith⟩
  have hcover := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    simp [h] at hcover
    omega
  | succ t =>
    refine ⟨t, lt_of_not_ge (Nat.find_min hex (by omega : t < Nat.find hex)), ?_⟩
    simpa only [h] using hcover

/-- Every size from 97 on has a planar configuration with fewer than half as many
distinct distances as points. -/
theorem two_mul_lt_of_le {n : ℕ} (hn : 97 ≤ n) : 2 * minimalDistinctDistances ℝ² n < n := by
  obtain ⟨t, hlo, hhi⟩ := between_hexagons (show 2 ≤ n by omega)
  have hg := (minimalDistinctDistances_mono hhi).trans (minimalDistinctDistances_hexagon_le (t + 1))
  -- Hexagons of radius at most six determine at most 48 distances. At larger radii
  -- the preceding hexagon has at least twice the distance bound for the current one.
  by_cases ht : t + 1 ≤ 6
  · have hcap : (t + 1) ^ 2 + 2 * (t + 1) ≤ 6 ^ 2 + 2 * 6 := by gcongr
    omega
  · have hsq : 6 * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    nlinarith

/-- From size 97 on, uniqueness up to similarity forces a strict increase in the
distance minimum at the next size. -/
theorem lt_succ_of_uniqueMinimizer {n : ℕ} (hn : 97 ≤ n) (hu : UniqueMinimizer n) :
    minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1) := by
  apply lt_of_le_of_ne (minimalDistinctDistances_le_succ n)
  intro heq
  exact not_uniqueMinimizer_of_plateau (by omega) heq.symm (two_mul_lt_of_le hn) hu

/-- Infinitely many cardinalities admit two non-similar optimal planar point sets. -/
theorem frequently_not_uniqueMinimizer : ∃ᶠ n : ℕ in atTop, ¬UniqueMinimizer n := by
  intro hevent
  simp only [not_not] at hevent
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hevent.and (eventually_ge_atTop 97))
  have hlinear (k : ℕ) : k ≤ minimalDistinctDistances ℝ² (M + k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨hu, h97⟩ := hM (M + k) (by omega)
      exact ih.trans_lt (lt_succ_of_uniqueMinimizer h97 hu)
  -- Between M and 2M there would be M strict increases, although g (2M) < M.
  have hlower := hlinear M
  have hupper := two_mul_lt_of_le (hM (M + M) (by omega)).2
  omega

open Classical in
/-- Sending a unique size `n` to `g n` injects the counted sizes into `range (g (N+1))`. -/
theorem card_uniqueMinimizer_le_minimalDistinctDistances (N : ℕ) :
    ((Icc 97 N).filter UniqueMinimizer).card ≤ minimalDistinctDistances ℝ² (N + 1) := by
  let s := (Icc 97 N).filter UniqueMinimizer
  have step {n : ℕ} (hn : n ∈ s) :
      minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1) :=
    lt_succ_of_uniqueMinimizer (mem_Icc.mp (mem_filter.mp hn).1).1 (mem_filter.mp hn).2
  have hstrict : StrictMonoOn (minimalDistinctDistances ℝ²) (s : Set ℕ) := by
    intro i hi j _ hij
    exact (step hi).trans_le (minimalDistinctDistances_mono (Nat.succ_le_of_lt hij))
  rw [← card_range (minimalDistinctDistances ℝ² (N + 1))]
  refine card_le_card_of_injOn _ ?_ hstrict.injOn
  intro n hn
  have hnN := (mem_Icc.mp (mem_filter.mp hn).1).2
  exact mem_range.mpr ((step hn).trans_le (minimalDistinctDistances_mono (Nat.succ_le_succ hnN)))

open Classical in
/-- Bound the number of unique sizes in `[97, N]` using the first hexagon that contains
at least `N + 1` points. -/
theorem card_uniqueMinimizer_le (N : ℕ) :
    (((Icc 97 N).filter UniqueMinimizer).card : ℝ) ≤ N / 3 + Real.sqrt (3 * N) + 3 := by
  by_cases hN : N < 97
  · simp [Icc_eq_empty_of_lt hN]
    positivity
  obtain ⟨t, hlo, hhi⟩ := between_hexagons (show 2 ≤ N + 1 by omega)
  have hg := (minimalDistinctDistances_mono hhi).trans (minimalDistinctDistances_hexagon_le (t + 1))
  have hsize : 3 * (t : ℝ) * (t + 1) ≤ N := by
    exact_mod_cast (show 3 * t * (t + 1) ≤ N by omega)
  have hrad : 3 * (t : ℝ) ≤ Real.sqrt (3 * N) := Real.le_sqrt_of_sq_le (by nlinarith)
  calc
    _ ≤ ((t : ℝ) + 1) ^ 2 + 2 * (t + 1) := by
      exact_mod_cast (card_uniqueMinimizer_le_minimalDistinctDistances N).trans hg
    _ ≤ _ := by nlinarith

end ErdosSwarm.Erdos91
