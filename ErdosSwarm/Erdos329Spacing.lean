import ErdosSwarm.Erdos30Lower

/-!
# Spaced finite Sidon sets for Erdős problem 329

Each positive difference in a Sidon set occurs at most once. Deleting the lower
endpoints of pairs at distance less than `t` gives the spacing required by
`sidon_union`. For prime `p`, the Ruzsa bound supplies at least `p - 1` points
in `[1, (p - 1)²]` before deletion.
-/

namespace ErdosSwarm.Erdos329

open Finset

/-- Deleting at most `t - 1` points from a finite Sidon set leaves gaps of size at least `t`. -/
theorem exists_spaced_subset {F : Finset ℕ} (hF : IsSidon (F : Set ℕ)) (t : ℕ) :
    ∃ B ⊆ F, F.card ≤ B.card + (t - 1) ∧
      ∀ x ∈ B, ∀ y ∈ B, x = y ∨ x + t ≤ y ∨ y + t ≤ x := by
  let pairs := (F ×ˢ F).filter fun q => q.1 < q.2 ∧ q.2 < q.1 + t
  have mem_pairs {x y : ℕ} :
      (x, y) ∈ pairs ↔ x ∈ F ∧ y ∈ F ∧ x < y ∧ y < x + t := by
    simp [pairs, and_assoc]
  have hpairs : pairs.card ≤ (Ico 1 t).card := by
    apply card_le_card_of_injOn (fun q : ℕ × ℕ => q.2 - q.1)
    · rintro ⟨x, y⟩ hxy
      obtain ⟨_, _, hlt, hnear⟩ := mem_pairs.mp hxy
      exact mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv heq
      obtain ⟨hx, hy, hlt, _⟩ := mem_pairs.mp hxy
      obtain ⟨hu, hv, hlt', _⟩ := mem_pairs.mp huv
      obtain ⟨rfl, rfl⟩ := Finset.IsSidon.eq_of_tsub hF hy hx hv hu hlt hlt' heq
      rfl
  let removed := pairs.image Prod.fst
  have hremoved : removed.card ≤ t - 1 := by
    simpa only [Nat.card_Ico] using (card_image_le (f := Prod.fst)).trans hpairs
  have gap {x y : ℕ} (hx : x ∈ F \ removed) (hy : y ∈ F) (hxy : x < y) : x + t ≤ y := by
    by_contra! hnear
    exact (mem_sdiff.mp hx).2 (mem_image.mpr
      ⟨(x, y), mem_pairs.mpr ⟨sdiff_subset hx, hy, hxy, hnear⟩, rfl⟩)
  refine ⟨F \ removed, sdiff_subset,
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hremoved _), ?_⟩
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (Or.inl (gap hx (sdiff_subset hy) h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (gap hy (sdiff_subset hx) h))

/-- For prime `p`, imposing gaps of size `t` on a Sidon set in `[1, (p - 1)²]`
costs at most `t - 1` of the `p - 1` points supplied by the Ruzsa bound. -/
theorem exists_spaced_sidon_prime_sq (p : ℕ) (hp : p.Prime) (t : ℕ) :
    ∃ B ⊆ Icc 1 ((p - 1) ^ 2), IsSidon (B : Set ℕ) ∧ p - 1 ≤ B.card + (t - 1) ∧
      ∀ x ∈ B, ∀ y ∈ B, x = y ∨ x + t ≤ y ∨ y + t ≤ x := by
  obtain ⟨F, hFI, hF, hcard⟩ := Erdos30.exists_eq_h ((p - 1) ^ 2)
  obtain ⟨B, hBF, hsize, hgap⟩ := exists_spaced_subset hF t
  have hlower := Erdos30.pred_prime_le_h_sq p hp
  rw [← hcard] at hlower
  exact ⟨B, hBF.trans hFI, Set.IsSidon.subset hF hBF, hlower.trans hsize, hgap⟩

end ErdosSwarm.Erdos329
