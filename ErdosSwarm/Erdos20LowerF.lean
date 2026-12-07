import ErdosSwarm.Erdos20Lower
import ErdosSwarm.Erdos20Rado

/-!
# The transversal lower bound for the sunflower threshold

The transversal family gives a strict lower bound on the Formal Conjectures threshold
`Erdos20.f`. For singletons this bound and the Erdős–Rado upper bound determine its value.
-/

namespace ErdosSwarm.Erdos20

/-- The Erdős–Rado bound supplies a threshold in the set defining `Erdos20.f`. -/
private theorem exists_sunflower_of_factorial_lt {α : Type} {F : Set (Set α)} {n k : ℕ}
    (hn : 1 ≤ n) (hu : ∀ A ∈ F, A.ncard = n) (hF : k ^ n * n.factorial < F.ncard) :
    ∃ S ⊆ F, S.ncard = k + 1 ∧ IsSunflower S := by
  classical
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_family hn (by omega : 0 < F.ncard) hu
  have hTu (A : Finset α) (hA : A ∈ T) : A.card = n := by
    simpa only [Set.ncard_coe_finset] using hu _ ((hTmem A).mp hA)
  obtain ⟨G, hGT, hGcard, K, hK⟩ :=
    exists_sunflower_of_pow_mul_factorial_lt k n T hTu (by rwa [hTcard])
  refine ⟨((↑) : Finset α → Set α) '' (G : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · exact Set.image_subset_iff.mpr fun A hA => (hTmem A).mp (hGT hA)
  · rwa [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  · apply Set.Pairwise.image
    intro A hA B hB hne
    change (A : Set α) ∩ (B : Set α) = (K : Set α)
    rw [← Finset.coe_inter, hK A hA B hB hne]

/-- The `k ^ n` transversals of `n` blocks of size `k` witness this strict lower bound. -/
theorem pow_lt_f {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : k ^ n < _root_.Erdos20.f n (k + 1) := by
  classical
  change k ^ n + 1 ≤ sInf _
  apply le_csInf
  · refine ⟨k ^ n * n.factorial + 1, ?_⟩
    intro α F ⟨hu, hF⟩
    exact exists_sunflower_of_factorial_lt hn hu hF
  · intro m hm
    apply Nat.lt_of_not_ge
    intro hle
    obtain ⟨T, hTu, hTcard, hfree⟩ := exists_uniform_family_card_pow_no_sunflower k n hk
    let F := ((↑) : Finset (Fin n × Fin k) → Set (Fin n × Fin k)) '' (T : Set _)
    have hu : ∀ A ∈ F, A.ncard = n := by
      rintro _ ⟨A, hA, rfl⟩
      simpa only [Set.ncard_coe_finset] using hTu A hA
    have hF : m ≤ F.ncard := by
      rwa [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hTcard]
    obtain ⟨S, hSF, hScard, K, hK⟩ := hm F ⟨hu, hF⟩
    -- Pull the petals and their common intersection back to finsets of the finite ground type.
    obtain ⟨G, hGcard, hGmem⟩ := exists_finset_family hn (by omega : 0 < S.ncard)
      (fun A hA => hu A (hSF hA))
    apply hfree
    refine ⟨G, ?_, hGcard.trans hScard, K.toFinset, ?_⟩
    · intro A hA
      obtain ⟨B, hB, heq⟩ := hSF ((hGmem A).mp hA)
      exact Finset.coe_injective heq ▸ hB
    · intro A hA B hB hne
      apply Finset.coe_injective
      simpa only [Finset.coe_inter, Set.coe_toFinset] using
        hK ((hGmem A).mp hA) ((hGmem B).mp hB) (Finset.coe_injective.ne hne)

/-- The threshold for a sunflower with `k` singleton petals is exactly `k`. -/
theorem f_one {k : ℕ} (hk : 2 ≤ k) : _root_.Erdos20.f 1 k = k := by
  cases k with
  | zero => omega
  | succ k =>
    apply Nat.le_antisymm
    · simpa using f_le_pow_mul_factorial_add_one 1 (k + 1) (by decide) hk
    · apply Nat.succ_le_of_lt
      simpa only [pow_one] using pow_lt_f (n := 1) (k := k) (by decide) (by omega)

end ErdosSwarm.Erdos20
