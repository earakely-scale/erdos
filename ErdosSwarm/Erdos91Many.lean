import ErdosSwarm.Erdos91Density
import ErdosSwarm.Erdos91SimilarCount

/-!
# Polynomially many planar distinct-distance minimizers

Write `g n` for the minimum number of distances. At most `k * g (N + k)` starting
points below `N` satisfy `g n ≠ g (n + k)`. The sublinear bound from
`Erdos91Density` therefore gives density one for plateaus of each fixed length.

On a plateau, every `n`-point subset of an optimal `(n + k)`-point set is optimal.
There are `(n + k).choose k` such subsets. When `n ≥ 2`, each similarity class
contains at most `2 * (n + k) * (n + k - 1)` of them. Taking `k = d + 3` yields at least
`n ^ d` classes for `n ≥ 8 * k.factorial`.
-/

namespace ErdosSwarm.Erdos91

open EuclideanGeometry Filter Finset
open _root_.Erdos91 (IsOptimal DilationEquivSimilar)
open scoped Topology

/-- Each nonconstant window contributes at least one to the sum of the increments.
After cancellation only the last `k` terms of the shifted sum need to be bounded. -/
private lemma card_nonconstant_windows {g : ℕ → ℕ} (hg : Monotone g) (k N : ℕ) :
    ((range N).filter fun n => g n ≠ g (n + k)).card ≤ k * g (N + k) := by
  have hinc : ((range N).filter fun n => g n ≠ g (n + k)).card + ∑ n ∈ range N, g n ≤
      ∑ n ∈ range N, g (k + n) := by
    rw [card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [Nat.add_comm k n]
    have := hg (Nat.le_add_right n k)
    split_ifs <;> omega
  have hswap : (∑ i ∈ range k, g i) + ∑ i ∈ range N, g (k + i) =
      (∑ i ∈ range N, g i) + ∑ i ∈ range k, g (N + i) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm k N]
  have htail : ∑ i ∈ range k, g (N + i) ≤ k * g (N + k) := by
    calc
      _ ≤ ∑ _i ∈ range k, g (N + k) := sum_le_sum fun i hi =>
        hg (Nat.add_le_add_left (mem_range.mp hi).le N)
      _ = _ := by simp
  omega

/-- For each fixed `k`, the sizes at which the planar minimum stays constant
for the next `k` points have natural density one. -/
theorem hasDensity_one_plateau (k : ℕ) :
    {n : ℕ | minimalDistinctDistances ℝ² n = minimalDistinctDistances ℝ² (n + k)}.HasDensity 1 := by
  classical
  let g := minimalDistinctDistances ℝ²
  let E : Set ℕ := {n | g n ≠ g (n + k)}
  have hdouble : Tendsto (fun N : ℕ => (g (2 * N) : ℝ) / (2 * N : ℕ)) atTop (𝓝 0) :=
    tendsto_minimalDistinctDistances_div.comp
      (tendsto_atTop_mono (fun N => show N ≤ 2 * N by omega) tendsto_id)
  have hu : Tendsto (fun N : ℕ => (2 * (k : ℝ)) * ((g (2 * N) : ℝ) / (2 * N : ℕ)))
      atTop (𝓝 0) := by simpa using hdouble.const_mul (2 * (k : ℝ))
  have hE : E.HasDensity 0 := by
    apply tendsto_const_nhds.squeeze' hu (.of_forall fun _ => by positivity)
    filter_upwards [eventually_ge_atTop k] with N hN
    change E.partialDensity Set.univ N ≤ (2 * (k : ℝ)) * ((g (2 * N) : ℝ) / (2 * N : ℕ))
    rw [Erdos955.partialDensity_eq_filter]
    have hc := (card_nonconstant_windows minimalDistinctDistances_mono k N).trans
      (Nat.mul_le_mul_left k (minimalDistinctDistances_mono (show N + k ≤ 2 * N by omega)))
    calc
      _ ≤ ((k * g (2 * N) : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg N)
      _ = _ := by
        push_cast
        rw [← mul_div_assoc, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Erdos955.hasDensity_of_agree_off Set.HasDensity.univ hE
  intro n hn
  simpa [E, g] using hn

private def similaritySetoid : Setoid (Finset ℝ²) where
  r := DilationEquivSimilar
  iseqv := {
    refl := fun A => ⟨DilationEquiv.refl _, Set.image_id _⟩
    symm := by
      rintro A B ⟨f, hf⟩
      exact ⟨f.symm, hf ▸ f.toEquiv.symm_image_image _⟩
    trans := by
      rintro A B C ⟨f, hf⟩ ⟨g, hg⟩
      exact ⟨f.trans g, by rw [← hg, ← hf, Set.image_image]; rfl⟩ }

/-- When `k = d + 3`, the binomial number of subsets eventually dominates the
product of the quadratic class-size bound and the requested number of classes. -/
private lemma class_bound_mul_pow_le_choose (d n : ℕ)
    (hn : 8 * (d + 3).factorial ≤ n) :
    2 * (n + (d + 3)) * (n + (d + 3) - 1) * n ^ d ≤ (n + (d + 3)).choose (d + 3) := by
  let k := d + 3
  have hk : k ≤ n := by
    have := Nat.self_le_factorial k
    change 8 * k.factorial ≤ n at hn
    omega
  have hbin : n ^ k ≤ k.factorial * (n + k).choose k := calc
    n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    _ ≤ (n + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
    _ = _ := Nat.ascFactorial_eq_factorial_mul_choose n k
  change 2 * (n + k) * (n + k - 1) * n ^ d ≤ (n + k).choose k
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  calc
    _ ≤ k.factorial * (2 * (2 * n) * (2 * n) * n ^ d) := by
      gcongr <;> omega
    _ = (8 * k.factorial) * (n ^ d * n ^ 2) := by ring
    _ ≤ n * (n ^ d * n ^ 2) := Nat.mul_le_mul_right _ hn
    _ = n ^ k := by
      dsimp [k]
      rw [pow_add]
      ring
    _ ≤ _ := hbin

/-- Choose one representative of each similarity class among the `n`-subsets
of a finite host. Each fibre is contained in the set of similar subsets of the host. -/
private lemma subset_representatives (P : Finset ℝ²) {n : ℕ} (hn : 2 ≤ n) :
    ∃ F ⊆ P.powersetCard n,
      (F : Set (Finset ℝ²)).Pairwise (fun A B => ¬DilationEquivSimilar A B) ∧
      P.card.choose n ≤ 2 * P.card * (P.card - 1) * F.card := by
  classical
  let S := P.powersetCard n
  let q : Finset ℝ² → Quotient similaritySetoid := Quotient.mk _
  obtain ⟨F, hFS, hinj, himage⟩ := exists_subset_injOn_image_eq_of_surjOn
    (S : Set (Finset ℝ²)) (S.image q) (f := q) (by rw [coe_image]; exact Set.surjOn_image ..)
  refine ⟨F, hFS, fun A hA B hB hne hsim => hne (hinj hA hB (Quotient.sound hsim)), ?_⟩
  have hcount := card_le_mul_card_image (f := q) S (2 * P.card * (P.card - 1)) (by
    intro c hc
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hc
    have hsize : 2 ≤ A.card := hn.trans_eq (mem_powersetCard.mp hA).2.symm
    apply le_trans _ (card_similar_subsets_le A P hsize)
    apply card_le_card
    intro B hB
    obtain ⟨hBS, heq⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp hBS).1,
      Quotient.exact heq.symm⟩)
  rw [← himage, card_image_of_injOn hinj] at hcount
  simpa [S] using hcount

private lemma many_of_plateau (d n : ℕ) (hn : 8 * (d + 3).factorial ≤ n)
    (hflat : minimalDistinctDistances ℝ² n = minimalDistinctDistances ℝ² (n + (d + 3))) :
    ∃ F : Finset (Finset ℝ²), n ^ d ≤ F.card ∧ (∀ A ∈ F, IsOptimal A n) ∧
      (F : Set (Finset ℝ²)).Pairwise (fun A B => ¬DilationEquivSimilar A B) := by
  classical
  let k := d + 3
  have hn₂ : 2 ≤ n := by
    have := Nat.self_le_factorial (d + 3)
    omega
  obtain ⟨P, hP⟩ := exists_isOptimal (n + k)
  obtain ⟨F, hF, hpair, hcount⟩ := subset_representatives P hn₂
  rw [hP.1, Nat.choose_symm_add] at hcount
  have hpos : 0 < 2 * (n + k) * (n + k - 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  refine ⟨F, Nat.le_of_mul_le_mul_left ((class_bound_mul_pow_le_choose d n hn).trans hcount)
    hpos, ?_, hpair⟩
  intro A hA
  obtain ⟨hAP, hAn⟩ := mem_powersetCard.mp (hF hA)
  exact isOptimal_of_subset_of_plateau hP hflat.symm hAP hAn

/-- A property that contains all sufficiently large members of a density-one set
also has density one. -/
theorem hasDensity_one_of_eventually_imp {S T : Set ℕ} (hS : S.HasDensity 1)
    (h : ∀ᶠ n in atTop, n ∈ S → n ∈ T) : T.HasDensity 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have htail : (S ∩ Set.Ici M).HasDensity 1 := by
    apply Erdos955.hasDensity_of_agree_off hS (Nat.hasDensity_zero_of_finite (Set.finite_Iio M))
    intro n hn
    exact and_iff_left (show M ≤ n from le_of_not_gt hn)
  exact htail.squeeze tendsto_const_nhds
    (Erdos955.partialDensity_mono_nat fun n hn => hM n hn.2 hn.1) (Set.partialDensity_le_one T _)

/-- For every fixed `d`, almost every size `n` has at least `n ^ d` pairwise
non-similar minimizers of the number of distinct planar distances. -/
theorem hasDensity_many_minimizers (d : ℕ) :
    {n : ℕ | ∃ F : Finset (Finset ℝ²), n ^ d ≤ F.card ∧ (∀ A ∈ F, IsOptimal A n) ∧
      (F : Set (Finset ℝ²)).Pairwise (fun A B => ¬DilationEquivSimilar A B)}.HasDensity 1 := by
  apply hasDensity_one_of_eventually_imp (hasDensity_one_plateau (d + 3))
  filter_upwards [eventually_ge_atTop (8 * (d + 3).factorial)] with n hn
  exact many_of_plateau d n hn

end ErdosSwarm.Erdos91
