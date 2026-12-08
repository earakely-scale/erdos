import ErdosSwarm.Erdos28Collisions
import ErdosSwarm.Erdos28Mesh
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Sums with four ordered representations in Erdős problem 28

Suppose the ordered representation counts of a cofinite additive basis are bounded by
`M`. In a prefix of size `m` below `N`, a repeated positive difference gives two
representations of one sum. If both are off the diagonal, that sum has at least four
ordered representations. Comparisons involving a diagonal contribute at most `M * m`
after doubling the collision inequality.

The four-block prefix theorem gives arbitrarily large `N` with `m > (3/2)√N`.
At these cutoffs the linear error can be absorbed into `m²`, giving a positive
proportion of sums below `2N` with at least four ordered representations.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise

private theorem card_filter_range_eq_prefixCount (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((range N).filter p).card = prefixCount {s | p s} N := by
  rw [prefixCount, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [and_comm]

/-- Every ordered pair from the prefix has a sum below `2N`, and each such sum
accounts for at most `M` pairs. -/
theorem prefixCount_sq_le_of_sumRep_le (A : Set ℕ) (M N : ℕ)
    (hM : ∀ s < 2 * N, sumRep A s ≤ M) : (prefixCount A N) ^ 2 ≤ 2 * N * M := by
  let S := (range N).filter (· ∈ A)
  let total := fun p : ℕ × ℕ => p.1 + p.2
  have hc : S.card = prefixCount A N := card_filter_range_eq_prefixCount (· ∈ A) N
  have hmaps : Set.MapsTo total ↑(S ×ˢ S) ↑(range (2 * N)) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have haN := mem_range.mp (mem_filter.mp ha).1
    have hbN := mem_range.mp (mem_filter.mp hb).1
    exact mem_range.mpr (show a + b < 2 * N by omega)
  calc
    (prefixCount A N) ^ 2 = (S ×ˢ S).card := by rw [← hc, sq, card_product]
    _ = ∑ s ∈ range (2 * N), ((S ×ˢ S).filter (fun p => total p = s)).card :=
      card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _s ∈ range (2 * N), M := by
      apply sum_le_sum
      intro s hs
      refine le_trans ?_ (hM s (mem_range.mp hs))
      rw [sumRep_def]
      apply card_le_card
      rintro ⟨a, b⟩ hp
      obtain ⟨hab, heq⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr heq, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    _ = 2 * N * M := by simp

private theorem sq_eq_twice_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  have h : (k : ℚ) ^ 2 = 2 * (k.choose 2 : ℚ) + k := by
    rw [Nat.cast_choose_two]
    ring
  exact_mod_cast h

/-- Bound the off-diagonal collisions by the number of sums with at least four
representations, and the diagonal collisions by the size of the prefix. -/
private theorem prefix_collision_bound (A : Set ℕ) (M N : ℕ)
    (hM : ∀ s < 2 * N, sumRep A s ≤ M) :
    (prefixCount A N) ^ 2 ≤ 2 * N + (M + 1) * prefixCount A N +
      M ^ 2 * ((range (2 * N)).filter (fun s => 4 ≤ sumRep A s)).card := by
  let S := (range N).filter (· ∈ A)
  have hc : S.card = prefixCount A N := card_filter_range_eq_prefixCount (· ∈ A) N
  have hSN : S ⊆ range N := filter_subset _ _
  have hSA : (S : Set ℕ) ⊆ A := fun _ ha => (mem_filter.mp ha).2
  have hu (s : ℕ) : 2 * strictSumCount S s ≤ sumRep A s := by
    calc
      _ ≤ sumRep (S : Set ℕ) s := by
        rw [sumRep_eq_twice_strictSumCount]
        exact Nat.le_add_right _ _
      _ ≤ sumRep A s := by
        rw [sumRep_def, sumRep_def]
        apply card_le_card
        intro p hp
        simp only [mem_filter] at hp ⊢
        exact ⟨hp.1, hSA hp.2.1, hSA hp.2.2⟩
  have hoff : 4 * (∑ s ∈ range (2 * N), (strictSumCount S s).choose 2) ≤
      M ^ 2 * ((range (2 * N)).filter (fun s => 4 ≤ sumRep A s)).card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ s ∈ range (2 * N), (if 4 ≤ sumRep A s then M ^ 2 else 0) := by
        apply sum_le_sum
        intro s hs
        split_ifs with hfour
        · have hcap := Nat.pow_le_pow_left ((hu s).trans (hM s (mem_range.mp hs))) 2
          nlinarith only [hcap, sq_eq_twice_choose_add (strictSumCount S s)]
        · have hlt : strictSumCount S s < 2 := by
            have := hu s
            omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]
      _ = _ := by
        rw [← sum_filter]
        simp [Nat.mul_comm]
  have hdiag : 2 * (∑ a ∈ S, strictSumCount S (2 * a)) ≤ M * S.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _a ∈ S, M := by
        apply sum_le_sum
        intro a ha
        have haN := mem_range.mp (hSN ha)
        exact (hu (2 * a)).trans (hM _ (by omega))
      _ = _ := by simp [Nat.mul_comm]
  have hcollision := choose_card_le_sum_collisions hSN
  rw [← hc, sq_eq_twice_choose_add, Nat.add_mul, one_mul]
  omega

/-- For a prefix with `9N ≤ 4m²`, once `N ≥ (8(M+1))²` the cutoff `2N` already gives
the density bound. Only sums strictly below `2N` need to satisfy the cap. -/
theorem four_le_sumRep_count_of_dense_prefix (A : Set ℕ) (M N : ℕ)
    (hM : ∀ s < 2 * N, sumRep A s ≤ M) (hN : (8 * (M + 1)) ^ 2 ≤ N)
    (hdense : 9 * N ≤ 4 * (prefixCount A N) ^ 2) :
    2 * N ≤ 32 * (M + 1) ^ 2 * ((range (2 * N)).filter (fun s => 4 ≤ sumRep A s)).card := by
  let m := prefixCount A N
  let H := ((range (2 * N)).filter (fun s => 4 ≤ sumRep A s)).card
  change 9 * N ≤ 4 * m ^ 2 at hdense
  have hm : 12 * (M + 1) ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [hN, hdense]
  have hbound : m ^ 2 ≤ 2 * N + (M + 1) * m + M ^ 2 * H := prefix_collision_bound A M N hM
  calc
    2 * N ≤ 32 * M ^ 2 * H := by
      nlinarith only [hdense, hbound, Nat.mul_le_mul_right m hm]
    _ ≤ 32 * (M + 1) ^ 2 * H := by
      gcongr
      omega

/-- A bounded cofinite basis has arbitrarily large cutoffs at which at least one
in `32(M+1)²` sums has four or more ordered representations. -/
theorem frequently_four_le_sumRep_count (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    ∃ᶠ X : ℕ in atTop,
      X ≤ 32 * (M + 1) ^ 2 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card := by
  rw [frequently_atTop]
  intro B
  obtain ⟨N, hN, hm⟩ := frequently_atTop.mp
    (frequently_three_halves_sqrt_lt_prefixCount A hA) (max B ((8 * (M + 1)) ^ 2))
  have hBN := (le_max_left _ _).trans hN
  refine ⟨2 * N, by omega, four_le_sumRep_count_of_dense_prefix A M N (fun s _ => hM s)
    ((le_max_right _ _).trans hN) ?_⟩
  have hsquare := pow_le_pow_left₀ (by positivity) hm.le 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsquare
  have : (9 : ℝ) * N ≤ 4 * (prefixCount A N : ℝ) ^ 2 := by linarith
  exact_mod_cast this

/-- The upper natural density of sums with at least four ordered representations
is at least `1/(32(M+1)²)` for a cofinite additive basis with representation cap `M`. -/
theorem one_div_le_upperDensity_four_le_sumRep (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    1 / (32 * ((M : ℝ) + 1) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.upperDensity := by
  let B : Set ℕ := {s | 4 ≤ sumRep A s}
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of ⟨1, B.partialDensity_le_one Set.univ⟩)
  refine ((frequently_four_le_sumRep_count A hA M hM).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro X ⟨hcount, hX⟩
  rw [card_filter_range_eq_prefixCount] at hcount
  change 1 / _ ≤ B.partialDensity Set.univ X
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  change 1 / _ ≤ (prefixCount B X : ℝ) / X
  apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hX)).mpr
  rw [one_mul, mul_comm (prefixCount B X : ℝ)]
  exact_mod_cast hcount

end ErdosSwarm.Erdos28
