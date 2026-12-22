import ErdosSwarm.Erdos91

/-!
# Nonunique minimizers on plateaus of the planar distinct-distance minimum

Write `g(n)` for the minimum number of distances among `n` points in the plane. If
`g(m) = g(n)`, every `n`-point subset of an optimal `m`-point set is optimal. In particular,
when `g(n+1) = g(n)`, every one-point deletion is optimal and retains every distance.
If all deletions were similar, their common positive diameter would
force all the similarities to have scale one. Their squared pair-distance sums would agree,
putting all the original points on a circle about their centroid. Circle intersections then
give `n ≤ 2g(n)`. Thus a plateau with `2g(n) < n` gives two non-similar optimal deletions.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- If the minimum is the same at sizes `m` and `n`, every `n`-point subset of an optimal
`m`-point set is optimal. -/
theorem isOptimal_of_subset_of_plateau {A B : Finset ℝ²} {n m : ℕ} (hA : IsOptimal A m)
    (hflat : minimalDistinctDistances ℝ² m = minimalDistinctDistances ℝ² n)
    (hBA : B ⊆ A) (hB : B.card = n) : IsOptimal B n := by
  refine ⟨hB, le_antisymm ?_ (Nat.sInf_le ⟨B, hB, rfl⟩)⟩
  calc
    distinctDistances B ≤ distinctDistances A :=
      Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono hBA))
    _ = minimalDistinctDistances ℝ² n := hA.2.trans hflat

/-- On a plateau every deletion of an optimal set stays optimal and retains the full
distance set. -/
theorem erase_optimal_of_plateau {A : Finset ℝ²} {n : ℕ} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    {p : ℝ²} (hp : p ∈ A) :
    IsOptimal (A.erase p) n ∧ distanceSet (A.erase p) = distanceSet A := by
  classical
  have hcard : (A.erase p).card = n := by rw [Finset.card_erase_of_mem hp, hA.1, Nat.add_sub_cancel]
  have hsub := Finset.erase_subset p A
  have hopt := isOptimal_of_subset_of_plateau hA hflat hsub hcard
  refine ⟨hopt, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact Finset.image_subset_image (Finset.offDiag_mono hsub)
  · change distinctDistances A ≤ distinctDistances (A.erase p)
    rw [hA.2, hflat, hopt.2]

private lemma distinctDistancesFrom_eq_card_image (A : Finset ℝ²) (p : ℝ²) :
    distinctDistancesFrom A p = ((A.erase p).image fun q => dist q p).card := by
  unfold distinctDistancesFrom
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_image, Finset.mem_erase]

/-- From a point on a positive-radius circle, at most two other points lie at any given
distance. This bounds the number of other points by twice the number of distances from it. -/
theorem card_erase_le_two_mul_distinctDistancesFrom_of_subset_sphere {A : Finset ℝ²}
    {c p : ℝ²} {R : ℝ} (hR : 0 < R) (hA : (A : Set ℝ²) ⊆ Metric.sphere c R) (hp : p ∈ A) :
    (A.erase p).card ≤ 2 * distinctDistancesFrom A p := by
  classical
  have radius {q : ℝ²} (hq : q ∈ A) : dist q c = R := Metric.mem_sphere.mp (hA hq)
  have hpc : p ≠ c := dist_pos.mp ((radius hp).symm ▸ hR)
  rw [distinctDistancesFrom_eq_card_image]
  apply Finset.card_le_mul_card_image (f := fun q => dist q p) (A.erase p) 2
  intro d _
  by_contra! hthree
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hthree
  simp only [Finset.mem_filter, Finset.mem_erase] at hx hy hz
  have cases := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hpc.symm hxy (radius hx.1.2) (radius hy.1.2) (radius hz.1.2) hx.2 hy.2 hz.2
  exact cases.elim hxz.symm hyz.symm

/-- A planar circle supports at most `2d + 1` points that determine `d` distances. -/
theorem card_le_two_mul_distinctDistances_add_one_of_cospherical {A : Finset ℝ²}
    (hA : Cospherical (A : Set ℝ²)) : A.card ≤ 2 * distinctDistances A + 1 := by
  classical
  by_cases hcard : 1 < A.card
  · obtain ⟨c, r, hcircle⟩ := hA
    obtain ⟨p, hp, hpc⟩ := Finset.exists_mem_ne hcard c
    have hsub : ((A.erase p).image fun q => dist q p) ⊆ distanceSet A := by
      intro d hd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      exact dist_mem_distanceSet (Finset.mem_of_mem_erase hq) hp (Finset.mem_erase.mp hq).1
    have hr : 0 < r := hcircle p hp ▸ dist_pos.mpr hpc
    have hpin := card_erase_le_two_mul_distinctDistancesFrom_of_subset_sphere hr
      (fun q hq => Metric.mem_sphere.mpr (hcircle q hq)) hp
    rw [distinctDistancesFrom_eq_card_image] at hpin
    have h := hpin.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    rw [Finset.card_erase_of_mem hp] at h
    change A.card ≤ 2 * (distanceSet A).card + 1
    omega
  · omega

private lemma sum_sq_sub_difference {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x y : ℝ) :
    (∑ z ∈ s, (x - f z) ^ 2) - (∑ z ∈ s, (y - f z) ^ 2) =
      s.card * (x ^ 2 - y ^ 2) - 2 * (x - y) * ∑ z ∈ s, f z := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ z ∈ s, ((x ^ 2 - y ^ 2) - 2 * (x - y) * f z) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- Points of `B` with equal squared-distance sums to `A` lie on a circle about
the centroid of `A`. -/
theorem cospherical_subset_of_sum_sq_dist_eq {A B : Finset ℝ²} (hBA : B ⊆ A)
    (h : ∀ p ∈ B, ∀ q ∈ B, (∑ z ∈ A, dist p z ^ 2) = ∑ z ∈ A, dist q z ^ 2) :
    Cospherical (B : Set ℝ²) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp⟩
  obtain ⟨q, hq⟩ := hne
  let mean (i : Fin 2) := (∑ z ∈ A, z i) / A.card
  let c : ℝ² := !₂[mean 0, mean 1]
  have hk : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨q, hBA hq⟩)
  have hm (i : Fin 2) : (A.card : ℝ) * mean i = ∑ z ∈ A, z i := by
    dsimp [mean]
    field_simp
  refine ⟨c, dist q c, fun p hp => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  have hrow := h p hp q hq
  simp only [dist_sq_eq, Finset.sum_add_distrib] at hrow
  have hx := sum_sq_sub_difference A (fun z => z 0) (p 0) (q 0)
  have hy := sum_sq_sub_difference A (fun z => z 1) (p 1) (q 1)
  rw [← hm 0] at hx
  rw [← hm 1] at hy
  simp only [dist_sq_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply mul_left_cancel₀ hk
  linear_combination hrow - hx - hy

/-- If the sum of squared distances to the set is the same at every vertex, the points
lie on a circle centered at the arithmetic mean of their coordinates. -/
theorem cospherical_of_sum_sq_dist_eq {A : Finset ℝ²}
    (h : ∀ p ∈ A, ∀ q ∈ A, (∑ z ∈ A, dist p z ^ 2) = ∑ z ∈ A, dist q z ^ 2) :
    Cospherical (A : Set ℝ²) :=
  cospherical_subset_of_sum_sq_dist_eq (Finset.Subset.refl _) h

private lemma ratio_le_one_of_distanceSet_eq {A B : Finset ℝ²} (f : ℝ² ≃ᵈ ℝ²)
    (hf : f '' (A : Set ℝ²) = B) (hD : distanceSet A = distanceSet B)
    (hne : (distanceSet A).Nonempty) : (Dilation.ratio f : ℝ) ≤ 1 := by
  let m := (distanceSet A).max' hne
  have hm : m ∈ distanceSet A := Finset.max'_mem _ _
  obtain ⟨⟨p, q⟩, hpq, hd⟩ := Finset.mem_image.mp hm
  obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hpq
  have mem {x : ℝ²} (hx : x ∈ A) : f x ∈ B := by
    have hx' : f x ∈ f '' (A : Set ℝ²) := Set.mem_image_of_mem f hx
    rwa [hf] at hx'
  have hfm := dist_mem_distanceSet (mem hp) (mem hq) (f.injective.ne hpq)
  rw [← hD, Dilation.dist_eq, hd] at hfm
  have bound : (Dilation.ratio f : ℝ) * m ≤ m := Finset.le_max' _ _ hfm
  have hpos : 0 < m := hd ▸ dist_pos.mpr hpq
  exact (mul_le_mul_iff_left₀ hpos).mp (bound.trans_eq (one_mul m).symm)

/-- A similarity between finite sets with the same nonempty distance set has scale one. -/
theorem ratio_eq_one_of_distanceSet_eq {A B : Finset ℝ²} (f : ℝ² ≃ᵈ ℝ²)
    (hf : f '' (A : Set ℝ²) = B) (hD : distanceSet A = distanceSet B)
    (hne : (distanceSet A).Nonempty) : (Dilation.ratio f : ℝ) = 1 := by
  refine le_antisymm (ratio_le_one_of_distanceSet_eq f hf hD hne) ?_
  have hinv : f.symm '' (B : Set ℝ²) = A := by
    rw [← hf]
    exact f.toEquiv.symm_image_image _
  have h := ratio_le_one_of_distanceSet_eq f.symm hinv hD.symm (hD ▸ hne)
  have hpos : 0 < (Dilation.ratio f : ℝ) := by exact_mod_cast Dilation.ratio_pos f
  rwa [DilationEquiv.ratio_symm, NNReal.coe_inv, inv_le_one₀ hpos] at h

private noncomputable def pairSum (A : Finset ℝ²) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2

private lemma pairSum_eq_of_similar {A B : Finset ℝ²} (h : DilationEquivSimilar A B)
    (hD : distanceSet A = distanceSet B) (hne : (distanceSet A).Nonempty) :
    pairSum A = pairSum B := by
  obtain ⟨f, hf⟩ := h
  have hr := ratio_eq_one_of_distanceSet_eq f hf hD hne
  have heq : A.map f.toEquiv.toEmbedding = B := by
    apply Finset.coe_injective
    simpa only [Finset.coe_map, Equiv.coe_toEmbedding, DilationEquiv.coe_toEquiv] using hf
  rw [← heq]
  simp only [pairSum, Finset.sum_map, Equiv.coe_toEmbedding, DilationEquiv.coe_toEquiv,
    Dilation.dist_eq, hr, one_mul]

private lemma pairSum_erase {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A) :
    pairSum (A.erase p) + 2 * (∑ q ∈ A, dist p q ^ 2) = pairSum A := by
  classical
  unfold pairSum
  simp_rw [Finset.sum_erase_eq_sub hp]
  rw [Finset.sum_sub_distrib]
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [show (∑ q ∈ A, dist q p ^ 2) = ∑ q ∈ A, dist p q ^ 2 from
    Finset.sum_congr rfl fun q _ => by rw [dist_comm q p]]
  ring

/-- If deleting any point of `B` preserves the full distance set of `A` and yields
mutually similar erasures, then the deleted points are cospherical. -/
theorem cospherical_subset_of_similar_erasures {A B : Finset ℝ²} (hBA : B ⊆ A)
    (hc : 3 ≤ A.card) (hD : ∀ p ∈ B, distanceSet (A.erase p) = distanceSet A)
    (hall : ∀ p ∈ B, ∀ q ∈ B, DilationEquivSimilar (A.erase p) (A.erase q)) :
    Cospherical (B : Set ℝ²) := by
  classical
  apply cospherical_subset_of_sum_sq_dist_eq hBA
  intro p hp q hq
  have hsize : 1 < (A.erase p).card := by rw [Finset.card_erase_of_mem (hBA hp)]; omega
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hsize
  have hd := pairSum_eq_of_similar (hall p hp q hq) ((hD p hp).trans (hD q hq).symm)
    ⟨_, dist_mem_distanceSet hu hv huv⟩
  linarith [pairSum_erase (hBA hp), pairSum_erase (hBA hq)]

/-- At most `2 * distinctDistances A + 1` points can give mutually similar
one-point erasures retaining all the distances of `A`. -/
theorem card_le_of_similar_erasures {A B : Finset ℝ²} (hBA : B ⊆ A)
    (hc : 3 ≤ A.card) (hD : ∀ p ∈ B, distanceSet (A.erase p) = distanceSet A)
    (hall : ∀ p ∈ B, ∀ q ∈ B, DilationEquivSimilar (A.erase p) (A.erase q)) :
    B.card ≤ 2 * distinctDistances A + 1 := by
  have hcircle := cospherical_subset_of_similar_erasures hBA hc hD hall
  have hmono : distinctDistances B ≤ distinctDistances A :=
    Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono hBA))
  have hcard := card_le_two_mul_distinctDistances_add_one_of_cospherical hcircle
  omega

/-- If every deletion retains all distances and the deletions are mutually similar,
the original planar set lies on a circle. -/
theorem cospherical_of_similar_erasures {A : Finset ℝ²} (hc : 3 ≤ A.card)
    (hD : ∀ p ∈ A, distanceSet (A.erase p) = distanceSet A)
    (hall : ∀ p ∈ A, ∀ q ∈ A, DilationEquivSimilar (A.erase p) (A.erase q)) :
    Cospherical (A : Set ℝ²) :=
  cospherical_subset_of_similar_erasures (Finset.Subset.refl _) hc hD hall

/-- Every optimal set at the upper end of this plateau has two non-similar deletions. -/
theorem exists_nonsimilar_erasures_of_plateau {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²}
    (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    (hsmall : 2 * minimalDistinctDistances ℝ² n < n) :
    ∃ p ∈ A, ∃ q ∈ A, ¬ DilationEquivSimilar (A.erase p) (A.erase q) := by
  classical
  by_contra! hall
  have hcircle := cospherical_of_similar_erasures (by rw [hA.1]; omega : 3 ≤ A.card)
    (fun p hp => (erase_optimal_of_plateau hA hflat hp).2) hall
  have hbound := card_le_two_mul_distinctDistances_add_one_of_cospherical hcircle
  rw [hA.1, hA.2, hflat] at hbound
  omega

/-- If the minimum stays constant from `n` to `n+1` and is less than `n/2`, there
are two non-similar optimal `n`-point sets. -/
theorem not_uniqueMinimizer_of_plateau {n : ℕ} (hn : 2 ≤ n)
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    (hsmall : 2 * minimalDistinctDistances ℝ² n < n) : ¬ UniqueMinimizer n := by
  obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq ℝ² (n + 1)
  have hex : {m : ℕ | ∃ A : Finset ℝ², A.card = n + 1 ∧ distinctDistances A = m}.Nonempty :=
    ⟨_, B, hB, rfl⟩
  obtain ⟨A, hcard, hdist⟩ := Nat.sInf_mem hex
  have hA : IsOptimal A (n + 1) := ⟨hcard, hdist⟩
  obtain ⟨p, hp, q, hq, hne⟩ := exists_nonsimilar_erasures_of_plateau hn hA hflat hsmall
  exact fun hu => hne (hu _ _ (erase_optimal_of_plateau hA hflat hp).1
    (erase_optimal_of_plateau hA hflat hq).1)

end ErdosSwarm.Erdos91
