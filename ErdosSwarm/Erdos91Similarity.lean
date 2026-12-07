import ErdosSwarm.Erdos91

/-!
# Erdős #91: optimality is a similarity invariant

A dilation equivalence `f` of the plane multiplies every distance by its ratio `r > 0`.
So if `f '' A = B` for finite planar sets `A` and `B`, then `B` is the image of `A` under the
injective map `f`, hence `|B| = |A|`. The distance set of `B` is the image of the distance set
of `A` under the injective map `d ↦ r * d`, hence `A` and `B` determine the same number of
distances. Both parts of `Erdos91.IsOptimal` therefore pass from `A` to `B`.

These are supporting lemmas for Erdős #91, not progress on `erdos_91` itself.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- If `f '' A = B`, then `B` is the image of `A` under the embedding underlying `f`. -/
theorem map_eq_of_dilationEquiv_image_eq {A B : Finset ℝ²} {f : ℝ² ≃ᵈ ℝ²}
    (hf : f '' (A : Set ℝ²) = B) : A.map f.toEquiv.toEmbedding = B := by
  apply Finset.coe_injective
  simpa only [Finset.coe_map, Equiv.coe_toEmbedding, DilationEquiv.coe_toEquiv] using hf

/-- A dilation equivalence maps the distance set of `A` onto its image under `d ↦ r * d`,
where `r` is the ratio of the dilation. -/
theorem distanceSet_map_dilationEquiv (f : ℝ² ≃ᵈ ℝ²) (A : Finset ℝ²) :
    distanceSet (A.map f.toEquiv.toEmbedding) =
      (distanceSet A).map ⟨fun d => (Dilation.ratio f : ℝ) * d,
        mul_right_injective₀ (by exact_mod_cast Dilation.ratio_ne_zero f)⟩ := by
  ext d
  simp only [distanceSet, Finset.mem_map, Finset.mem_image, Finset.mem_offDiag,
    Function.Embedding.coeFn_mk, Prod.exists, DilationEquiv.coe_toEquiv]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy⟩, rfl⟩
    exact ⟨dist x y, ⟨x, y, ⟨hx, hy, fun h => hxy (h ▸ rfl)⟩, rfl⟩, (Dilation.dist_eq f x y).symm⟩
  · rintro ⟨_, ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩, rfl⟩
    exact ⟨f x, f y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, f.injective.ne hxy⟩, Dilation.dist_eq f x y⟩

/-- A dilation equivalence preserves the number of distinct distances. -/
theorem distinctDistances_map_dilationEquiv (f : ℝ² ≃ᵈ ℝ²) (A : Finset ℝ²) :
    distinctDistances (A.map f.toEquiv.toEmbedding) = distinctDistances A := by
  rw [distinctDistances, distanceSet_map_dilationEquiv, Finset.card_map, distinctDistances]

/-- Similar finite planar sets have the same number of points. -/
theorem card_eq_of_dilationEquivSimilar {A B : Finset ℝ²}
    (h : Erdos91.DilationEquivSimilar A B) : B.card = A.card := by
  obtain ⟨f, hf⟩ := h
  rw [← map_eq_of_dilationEquiv_image_eq hf, Finset.card_map]

/-- Similar finite planar sets determine the same number of distinct distances. -/
theorem distinctDistances_eq_of_dilationEquivSimilar {A B : Finset ℝ²}
    (h : Erdos91.DilationEquivSimilar A B) : distinctDistances B = distinctDistances A := by
  obtain ⟨f, hf⟩ := h
  rw [← map_eq_of_dilationEquiv_image_eq hf, distinctDistances_map_dilationEquiv]

/-- Optimality (`n` points with the minimum number of distinct distances) is a similarity
invariant. -/
theorem isOptimal_of_dilationEquivSimilar {A B : Finset ℝ²} {n : ℕ}
    (hA : Erdos91.IsOptimal A n) (h : Erdos91.DilationEquivSimilar A B) :
    Erdos91.IsOptimal B n :=
  ⟨(card_eq_of_dilationEquivSimilar h).trans hA.1,
    (distinctDistances_eq_of_dilationEquivSimilar h).trans hA.2⟩

end ErdosSwarm.Erdos91
