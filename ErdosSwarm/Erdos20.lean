import FormalConjectures.ErdosProblems.«20»

/-!
# Erdős Problem 20 and the finite sunflower bound

The declaration header of `OAI.Combinatorics.Sunflower.erdosRadoSunflower` was read online
at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
[lean/OAI/Combinatorics/Sunflower/FixedBase.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L37-L41)

```lean
theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
```

The hypothesis below restates this signature at universe zero, the universe of ground types
in `Erdos20.f`. It binds the two theorem parameters with `∀` and implication. All operations
in the signature come from Lean and Mathlib. The upstream proof was not replayed here.
-/

open scoped Classical

namespace ErdosSwarm.Erdos20

/-- Positive `ncard` for the family and each member lets us represent the family by a finset
of finsets, preserving membership and cardinality. -/
private theorem exists_finset_family {α : Type} {F : Set (Set α)} {n : ℕ}
    (hn : 0 < n) (hF : 0 < F.ncard) (hu : ∀ A ∈ F, A.ncard = n) :
    ∃ T : Finset (Finset α), T.card = F.ncard ∧ ∀ A : Finset α, A ∈ T ↔ (A : Set α) ∈ F := by
  let P := ((↑) : Finset α → Set α) ⁻¹' F
  have hcard : P.ncard = F.ncard := by
    apply Set.ncard_preimage_of_injective_subset_range Finset.coe_injective
    intro A hA
    exact Finset.mem_range_coe_iff.mpr (Set.finite_of_ncard_pos (by rwa [hu A hA]))
  have hP : P.Finite := Set.finite_of_ncard_pos (by rwa [hcard])
  exact ⟨hP.toFinset, (Set.ncard_eq_toFinset_card P hP).symm.trans hcard,
    fun _ => hP.mem_toFinset⟩

/-- The fixed-petal bound on finite uniform families implies the strict exponential bound
for the minimum threshold in Formal Conjectures. -/
theorem erdos_20_of_finite_bound
    (h : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type) (F : Finset (Finset α)),
        (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
          ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) : type_of% @Erdos20.erdos_20 := by
  choose C _ hbound using fun k : ℕ => h (max k 3) (le_max_right _ _)
  refine ⟨fun k => C k + 2, fun n k hn => ?_⟩
  have hthreshold : _root_.Erdos20.f n k ≤ C k ^ n + 1 := by
    apply Nat.sInf_le
    intro α F ⟨hu, hF⟩
    obtain ⟨T, hcard, hmem⟩ := exists_finset_family hn (by omega : 0 < F.ncard) hu
    have hTu (A : Finset α) (hA : A ∈ T) : A.card = n := by
      simpa only [Set.ncard_coe_finset] using hu _ ((hmem A).mp hA)
    have hlarge : C k ^ n < T.card := by rwa [hcard]
    obtain ⟨G, hGT, hG, K, hK⟩ := hbound k n α T hTu hlarge
    obtain ⟨S, hSG, hS⟩ := Finset.exists_subset_card_eq (show k ≤ G.card by
      rw [hG]
      exact le_max_left _ _)
    refine ⟨((↑) : Finset α → Set α) '' (S : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact (hmem A).mp (hGT (hSG hA))
    · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hS]
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      rw [← Finset.coe_inter, hK A (hSG hA) B (hSG hB) (fun heq => hne (congrArg _ heq))]
  calc
    _root_.Erdos20.f n k ≤ C k ^ n + 1 := hthreshold
    _ ≤ (C k + 1) ^ n := by
      simpa only [one_pow] using pow_add_pow_le (Nat.zero_le (C k)) (Nat.zero_le 1) hn.ne'
    _ < (C k + 2) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hn.ne'

end ErdosSwarm.Erdos20
