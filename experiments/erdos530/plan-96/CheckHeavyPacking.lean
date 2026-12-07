import ErdosSwarm

/-!
# Equality cases for the heavy-isometry packing bound

The concrete example uses five outsiders, threshold `9/2` and common-hit bound `81/40`.
The translation by `-2` is heavy. Both this translation and its inverse hit the seed at
outsider `3`, so every valid exceptional set must contain that point.
-/

open Finset ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap96

-- All four properties in the brief, at equality and with the exact heavy subfamily.
example {S B : Finset ℕ} {H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hH : 1 ≤ H) (heq : 2 * (B.card : ℝ) * J = H ^ 2) :
    ∃ (T Λ : Finset (Bool × ℤ)) (Z : Finset ℕ),
      (∀ g, g ∈ T ↔ H ≤ ((hits S B g).card : ℝ)) ∧
      (T.card : ℝ) ≤ 2 * B.card / H ∧ T ⊆ Λ ∧ (∀ g ∈ Λ, isoInv g ∈ Λ) ∧
      (∀ g ∉ Λ, ((hits S B g).card : ℝ) < H) ∧ Z ⊆ B ∧
      (Z.card : ℝ) ≤ 8 * (B.card : ℝ) ^ 2 * J / H ^ 2 ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ k ∈ Λ, x ∈ hits S B g → x ∈ hits S B k → g = k := by
  classical
  obtain ⟨Λ, Z, hZ, hcard, -, hinv, hlight, huniq⟩ :=
    packed_heavy_list_of_common_hits hpair hH heq.le
  have hmem := mem_heavyIsometries (S := S) (B := B) (zero_lt_one.trans_le hH)
  refine ⟨heavyIsometries S B H, Λ, Z, hmem, heavyIsometries_card_le hpair hH heq.le, ?_,
    hinv, hlight, hZ, hcard, huniq⟩
  intro g hg
  by_contra h
  exact (not_lt_of_ge ((hmem g).mp hg)) (hlight g h)

private abbrev seed : Finset ℕ := {1, 2, 5, 11, 26}
private abbrev outsiders : Finset ℕ := {3, 4, 7, 13, 28}

private theorem seed_sidon : IsSidon (seed : Set ℕ) := by
  change ∀ a ∈ seed, ∀ b ∈ seed, ∀ c ∈ seed, ∀ d ∈ seed,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)
  decide

private theorem shift_hits : hits seed outsiders (false, -2) = outsiders := by
  apply Subset.antisymm (fun _ hx => (mem_hits.mp hx).1)
  intro x hx
  refine mem_hits.mpr ⟨hx, ?_⟩
  simp only [outsiders, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [seed, iso]

example : ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ),
    (false, -2) ∈ Λ ∧ (false, 2) ∈ Λ ∧ 3 ∈ Z ∧ Z ⊆ outsiders ∧
    (Λ.card : ℝ) ≤ 40 / 9 := by
  have hpair (g k : Bool × ℤ) (hne : g ≠ k) :
      ((hits seed outsiders g ∩ hits seed outsiders k).card : ℝ) ≤ 81 / 40 := by
    have h : ((hits seed outsiders g ∩ hits seed outsiders k).card : ℝ) ≤ 2 := by
      exact_mod_cast card_hits_inter_le_two seed_sidon hne
    exact h.trans (by norm_num)
  have heq : 2 * (outsiders.card : ℝ) * (81 / 40) = (9 / 2 : ℝ) ^ 2 := by
    norm_num [outsiders]
  obtain ⟨Λ, Z, hZ, -, hsize, hinv, hlight, huniq⟩ :=
    packed_heavy_list_of_common_hits hpair (by norm_num : 1 ≤ (9 / 2 : ℝ)) heq.le
  have hneg : (false, -2) ∈ Λ := by
    by_contra hc
    have h := hlight _ hc
    rw [shift_hits] at h
    norm_num [outsiders] at h
  have hpos : (false, 2) ∈ Λ := by simpa [isoInv] using hinv _ hneg
  refine ⟨Λ, Z, hneg, hpos, ?_, hZ, ?_⟩
  · by_contra h
    have habs := huniq 3 (mem_sdiff.mpr ⟨by decide, h⟩) _ hneg _ hpos
      (by rw [shift_hits]; decide) (mem_hits.mpr ⟨by decide, 5, by decide, by decide⟩)
    exact (by decide : (false, -2) ≠ ((false, 2) : Bool × ℤ)) habs
  · norm_num [outsiders] at hsize ⊢
    linarith

example (S : Finset ℕ) : heavyIsometries S ∅ 1 = ∅ := by
  ext g
  rw [mem_heavyIsometries (by norm_num)]
  simp [hits]

#print axioms mem_heavyIsometries
#print axioms heavyIsometries_card_le
#print axioms packed_heavy_list_of_common_hits
