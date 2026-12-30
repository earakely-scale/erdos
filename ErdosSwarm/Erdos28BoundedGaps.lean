import FormalConjectures.ErdosProblems.«28»

/-!
# Erdős Problem 28 for sets whose sumset has bounded gaps

In Problem 28 it suffices to assume that `A + A` has bounded gaps. Replace `A` by the set `A'`
of all `a + i` with `a ∈ A` and `i < L`. If every large `n` has an element of `A + A` in
`(n - L, n]`, then `A' + A'` contains every large `n`. Summing the ordered representation
counts of `A` over at most `L ^ 2` pairs of shifts gives an upper bound for the count of `A'`
at `n`. Different shifts can give the same pair in `A' × A'`.

This reformulation leaves Problem 28 open and gives no new bound for the limsup.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- The numbers `a + i` with `a ∈ A` and `i < L`. -/
def thicken (L : ℕ) (A : Set ℕ) : Set ℕ := {x | ∃ a ∈ A, ∃ i < L, a + i = x}

/-- If `A + A` contains `m ≤ n` with `n - m < L`, then `thicken L A` represents `n`. -/
theorem mem_thicken_add {L : ℕ} {A : Set ℕ} {n m : ℕ} (hm : m ∈ A + A) (hmn : m ≤ n)
    (hnm : n < m + L) : n ∈ thicken L A + thicken L A := by
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 hm
  exact Set.mem_add.2 ⟨a + (n - m), ⟨a, ha, n - m, by omega, rfl⟩, b, ⟨b, hb, 0, by omega, rfl⟩,
    by omega⟩

/-- If the counts of `A` are at most `B` for every `m ≤ n` with `n - m < 2 * L`, then `n` has
at most `L * L * B` ordered representations by `thicken L A`. -/
theorem sumRep_thicken_le {L B n : ℕ} {A : Set ℕ}
    (hB : ∀ m ≤ n, n < m + 2 * L → sumRep A m ≤ B) : sumRep (thicken L A) n ≤ L * L * B := by
  classical
  -- Each pair comes from some shifts `i, j` and a representation of `n - (i + j)` by `A`.
  have hsub : (antidiagonal n).filter (fun p => p.1 ∈ thicken L A ∧ p.2 ∈ thicken L A) ⊆
      ((range L ×ˢ range L).filter fun q => q.1 + q.2 ≤ n).biUnion fun q =>
        ((antidiagonal (n - (q.1 + q.2))).filter fun p => p.1 ∈ A ∧ p.2 ∈ A).image
          fun p => (p.1 + q.1, p.2 + q.2) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hxy, ⟨a, ha, i, hi, rfl⟩, ⟨b, hb, j, hj, rfl⟩⟩ := mem_filter.1 hp
    have hsum : a + i + (b + j) = n := mem_antidiagonal.1 hxy
    refine mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩,
      by dsimp only; omega⟩, mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_antidiagonal.2 ?_, ha, hb⟩,
        rfl⟩⟩
    dsimp only
    omega
  rw [sumRep_def]
  calc _ ≤ _ := card_le_card (by convert hsub)
    _ ≤ ((range L ×ˢ range L).filter fun q => q.1 + q.2 ≤ n).card * B := by
      refine card_biUnion_le_card_mul _ _ _ fun q hq => card_image_le.trans ?_
      obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
      have h1 := mem_range.1 (mem_product.1 hq1).1
      have h2 := mem_range.1 (mem_product.1 hq1).2
      refine le_trans (le_of_eq ?_) (hB (n - (q.1 + q.2)) (by omega) (by omega))
      rw [sumRep_def]
    _ ≤ L * L * B := Nat.mul_le_mul_right B ((card_filter_le _ _).trans_eq (by simp))

/-- **Bounded gaps.** Problem 28 holds if and only if the representation counts are unbounded for
every set `A` such that `A + A` has bounded gaps, that is, for some `L` every large `n` has an
element of `A + A` in `(n - L, n]`. The right side is the open part. -/
theorem erdos_28_iff_bounded_gaps :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (∃ L : ℕ, ∀ᶠ n in atTop, ∃ m ∈ A + A, m ≤ n ∧ n < m + L) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  constructor
  · rintro h A ⟨L, hL⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hL
    have h1 := h (thicken L A) ((Set.finite_Iio N).subset fun n hn => by
      by_contra hlt
      obtain ⟨m, hm, hmn, hnm⟩ := hN n (not_lt.1 hlt)
      exact hn (mem_thicken_add hm hmn hnm))
    by_contra htop
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 htop
    have hlt : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ((b + 1 : ℕ) : ℕ∞) := by
      rw [← hb]
      exact_mod_cast Nat.lt_succ_self b
    obtain ⟨H, hH⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
    have h2 : limsup (fun n : ℕ => (sumRep (thicken L A) n : ℕ∞)) atTop ≤
        ((L * L * b : ℕ) : ℕ∞) := by
      refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨H + 2 * L, fun n hn => ?_⟩)
      refine Nat.cast_le.2 (sumRep_thicken_le fun m _ hnm => ?_)
      have h3 : sumRep A m < b + 1 := by exact_mod_cast hH m (by omega)
      omega
    rw [h1] at h2
    exact (ENat.natCast_lt_top _).not_ge h2
  · refine fun h A hA => h A ⟨1, ?_⟩
    obtain ⟨N, hN⟩ := hA.bddAbove
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ⟨n, ?_, le_rfl, by omega⟩⟩
    by_contra hmem
    have := hN hmem
    omega

end ErdosSwarm.Erdos28
