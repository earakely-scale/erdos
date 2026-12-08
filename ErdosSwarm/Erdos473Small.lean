import FormalConjectures.ErdosProblems.«473»

/-!
# Prime adjacent sums for Erdős #473

For each length from 2 through 20 we give an ordering as a vector of zero-based indices.
Adding one to each entry recovers the labels in Segal's question.
-/

namespace ErdosSwarm.Erdos473

/-- An injective ordering of `Fin n` is a permutation with the same adjacent sums. -/
theorem of_injective (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f)
    (hp : ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((f k).val + 1 + ((f ⟨k.val + 1, h⟩).val + 1)).Prime) :
    ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hp⟩

/-- Segal's finite prime-sum ordering for every length from 2 through 20. -/
theorem small : ∀ n : ℕ, 2 ≤ n → n ≤ 20 → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime := by
  intro n hlo hhi
  interval_cases n
  · exact of_injective 2 ![0, 1] (by decide) (by decide)
  · exact of_injective 3 ![0, 1, 2] (by decide) (by decide)
  · exact of_injective 4 ![0, 1, 2, 3] (by decide) (by decide)
  · exact of_injective 5 ![0, 3, 2, 1, 4] (by decide) (by decide)
  · exact of_injective 6 ![0, 3, 2, 1, 4, 5] (by decide) (by decide)
  · exact of_injective 7 ![0, 1, 2, 3, 6, 5, 4] (by decide) (by decide)
  · exact of_injective 8 ![0, 1, 2, 3, 6, 5, 4, 7] (by decide) (by decide)
  · exact of_injective 9 ![0, 1, 2, 3, 6, 5, 4, 7, 8] (by decide) (by decide)
  · exact of_injective 10 ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9] (by decide) (by decide)
  · exact of_injective 11 ![0, 1, 2, 3, 6, 9, 8, 7, 4, 5, 10] (by decide) (by decide)
  · exact of_injective 12 ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9] (by decide) (by decide)
  · exact of_injective 13 ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9, 12] (by decide) (by decide)
  · exact of_injective 14 ![0, 1, 2, 3, 6, 5, 12, 9, 8, 7, 10, 11, 4, 13] (by decide) (by decide)
  · exact of_injective 15 ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 14, 13, 8, 9, 12]
      (by decide) (by decide)
  · exact of_injective 16 ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9, 12, 15, 14, 13]
      (by decide) (by decide)
  · exact of_injective 17 ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 12, 15, 14, 13, 16, 11, 10]
      (by decide) (by decide)
  · exact of_injective 18 ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 12, 15, 14, 13, 16, 11, 10, 17]
      (by decide) (by decide)
  · exact of_injective 19 ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 12, 15, 14, 13, 16, 11, 10, 17, 18]
      (by decide) (by decide)
  · exact of_injective 20 ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 12, 15, 14, 13, 16, 11, 18, 17, 10, 19]
      (by decide) (by decide)

end ErdosSwarm.Erdos473
