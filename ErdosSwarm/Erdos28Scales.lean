import ErdosSwarm.Erdos28

/-!
# Erdős Problem 28: a counterexample has many elements at every scale

Suppose `A + A` misses `E` natural numbers and every ordered representation count is at most
`B > 0`. Counting ordered pairs gives at most `√(B (2 N + 1))` elements of `A` up to `N`.
Each represented target in `(N / 2, N]` needs a summand above `N / 4`. Together these facts
force at least `√(N / (12 B))` elements of `A` in `(N / 4, N]` whenever `N > 12 E + 1`.
Thus Problem 28 holds for sets that are thin at infinitely many scales.

This settles only such sets. It gives no new bound for the limsup of a general `A`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- If all ordered representation counts are at most `B`, then `A` has at most `√(B (2 N + 1))`
elements up to `N`. -/
theorem ncard_Iic_sq_le {A : Set ℕ} {B : ℕ} (hB : ∀ n, sumRep A n ≤ B) (N : ℕ) :
    (A ∩ Set.Iic N).ncard ^ 2 ≤ B * (2 * N + 1) := by
  classical
  have hS : A ∩ Set.Iic N = ((range (N + 1)).filter (· ∈ A) : Finset ℕ) := by
    ext x
    simp [and_comm]
  rw [hS, Set.ncard_coe_finset, sq, ← card_product]
  refine (card_le_mul_card_image_of_maps_to (f := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (2 * N + 1)) (fun p hp => ?_) B fun n _ => ?_).trans_eq (by rw [card_range])
  · simp only [mem_product, mem_filter, mem_range] at hp ⊢
    omega
  · refine le_trans (card_le_card fun p hp => ?_) ((sumRep_def A n).symm.trans_le (hB n))
    simp only [mem_filter, mem_product, mem_antidiagonal] at hp ⊢
    exact ⟨hp.2, hp.1.1.2, hp.1.2.2⟩

/-- Every target in `(2 M, N]` that is a sum needs a summand in `(M, N]`. -/
theorem le_two_mul_add_ncard_Ioc_mul (A : Set ℕ) (h : (A + A)ᶜ.Finite) (M N : ℕ) :
    N ≤ 2 * M + (A ∩ Set.Ioc M N).ncard * (A ∩ Set.Iic N).ncard + (A + A)ᶜ.ncard := by
  classical
  have hS : A ∩ Set.Iic N = ((range (N + 1)).filter (· ∈ A) : Finset ℕ) := by
    ext x
    simp [and_comm]
  have hT : A ∩ Set.Ioc M N = ((Ioc M N).filter (· ∈ A) : Finset ℕ) := by
    ext x
    simp [and_comm]
  rw [hS, hT, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ h,
    ← card_product]
  have hsub : Ioc (2 * M) N ⊆ (((Ioc M N).filter (· ∈ A)) ×ˢ ((range (N + 1)).filter (· ∈ A))).image
      (fun p : ℕ × ℕ => p.1 + p.2) ∪ h.toFinset := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
    by_cases hmem : n ∈ A + A
    · obtain ⟨a, ha, b, hb, hab⟩ := hmem
      dsimp only at hab
      refine mem_union_left _ (mem_image.2 ?_)
      rcases le_total b a with hle | hle
      · exact ⟨(a, b), by simp only [mem_product, mem_filter, mem_Ioc, mem_range]; grind, hab⟩
      · exact ⟨(b, a), by simp only [mem_product, mem_filter, mem_Ioc, mem_range]; grind,
          (add_comm b a).trans hab⟩
    · exact mem_union_right _ (h.mem_toFinset.2 hmem)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_right card_image_le _)
  rw [Nat.card_Ioc] at h2
  omega

/-- **Many elements at every scale.** If `A + A` misses `E` naturals and all representation counts
are at most `B`, then `A` has at least `√(N / (12 B))` elements in `(N / 4, N]` for every
`N > 12 E + 1`. -/
theorem le_twelve_mul_ncard_Ioc_sq {A : Set ℕ} {B : ℕ} (h : (A + A)ᶜ.Finite)
    (hB : ∀ n, sumRep A n ≤ B) {N : ℕ} (hN : 12 * (A + A)ᶜ.ncard + 1 < N) :
    N ≤ 12 * B * (A ∩ Set.Ioc (N / 4) N).ncard ^ 2 := by
  have h1 := ncard_Iic_sq_le hB N
  have h2 := le_two_mul_add_ncard_Ioc_mul A h (N / 4) N
  set k := (A ∩ Set.Ioc (N / 4) N).ncard
  set s := (A ∩ Set.Iic N).ncard
  set E := (A + A)ᶜ.ncard
  by_contra! hlt
  have h3 : N ≤ 2 * (k * s + E) := by omega
  -- A small window count would give an upper bound on the product of the two counts.
  have h4 : 12 * (k * s) ^ 2 ≤ N * (2 * N + 1) :=
    calc 12 * (k * s) ^ 2 = 12 * k ^ 2 * s ^ 2 := by ring
      _ ≤ 12 * k ^ 2 * (B * (2 * N + 1)) := by gcongr
      _ = 12 * B * k ^ 2 * (2 * N + 1) := by ring
      _ ≤ _ := by gcongr
  -- But the covering bound gives 3 (N - 2 E)² ≤ 12 (k s)², and 3 (N - 2 E)² > N (2 N + 1).
  obtain ⟨t, ht⟩ : ∃ t, N = 2 * E + t := ⟨N - 2 * E, by omega⟩
  have h5 : t ≤ 2 * (k * s) := by omega
  have h6 : t ^ 2 ≤ 4 * (k * s) ^ 2 := by nlinarith
  have h7 : 10 * E + 1 < t := by omega
  rw [ht] at h4
  nlinarith

/-- **Problem 28 for sets that are thin at infinitely many scales.** If `A + A` misses only finitely
many naturals and, for every positive `B`, `A` has fewer than `√(N / B)` elements in `(N / 4, N]` for
arbitrarily large `N`, then the representation counts of `A` are unbounded. -/
theorem limsup_sumRep_eq_top_of_thin_scales (A : Set ℕ) (h : (A + A)ᶜ.Finite)
    (hthin : ∀ B : ℕ, ∃ᶠ N : ℕ in atTop, B * (A ∩ Set.Ioc (N / 4) N).ncard ^ 2 < N) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  by_contra htop
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 htop
  have hlt : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ((b + 1 : ℕ) : ℕ∞) := by
    rw [← hb]
    exact_mod_cast Nat.lt_succ_self b
  obtain ⟨H, hH⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
  have hB : ∀ n, sumRep A n ≤ b + H + 1 := by
    intro n
    rcases lt_or_ge n H with hn | hn
    · have : sumRep A n ≤ n + 1 := by
        classical
        rw [sumRep_def, ← Nat.card_antidiagonal n]
        exact card_filter_le _ _
      omega
    · have : sumRep A n < b + 1 := by exact_mod_cast hH n hn
      omega
  obtain ⟨N, hN, hE⟩ := ((hthin (12 * (b + H + 1))).and_eventually
    (eventually_gt_atTop (12 * (A + A)ᶜ.ncard + 1))).exists
  exact (le_twelve_mul_ncard_Ioc_sq h hB hE).not_gt hN

end ErdosSwarm.Erdos28
