import ErdosSwarm

/-!
# Erdős #530, 93/100 plan P4b: the choice discard of threshold Lemma 4

Imports only the library root. Restates `discard_choice` (a matched set after discarding the
eight charged classes and the unchosen incidences, with light-map term `2|B|LH`). Checks the
two degenerate cases: with an empty list nothing is unchosen and the bound has no unchosen
term, and with no outsiders nothing is discarded. Also checks that when every outsider has at
most one listed map and `gx` picks it, nothing is unchosen, so Gap96's `discard_core` setting is
recovered with `2H` in place of `4H`.
-/

open Finset ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap96 ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.ChoiceDiscard
open ErdosSwarm.Erdos530Gap94 (Matched)
open scoped Classical

-- The statement.
example {U S B : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H) (gx : ℕ → Bool × ℤ) :
    ∃ A : Finset (ℕ × ℕ), Matched S B A gx ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ B.card * L * (1 + 4 * J + 2 * H) +
          16 * (edgeFreeQuadruples G U).card + 3 * progCount U +
          (unchosen S B Λ gx).card :=
  discard_choice hSU hind hB hdiff hsum hdeg hinv hlight gx

-- The unchosen incidences, spelled out.
example (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (gx : ℕ → Bool × ℤ) (x a : ℕ) :
    (x, a) ∈ unchosen S B Λ gx ↔ (x ∈ B ∧ a ∈ S) ∧
      ∃ g ∈ Λ, g ≠ gx x ∧ x ∈ hits S B g ∧ ∃ y ∈ B, iso g a = (y : ℤ) := by
  simp [unchosen]

-- An empty list leaves nothing unchosen.
example (S B : Finset ℕ) (gx : ℕ → Bool × ℤ) : unchosen S B ∅ gx = ∅ := by
  simp [unchosen]

-- An empty list: every map is light, and the bound has no unchosen term.
example {U S B : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    (hlight : ∀ g, ((hits S B g).card : ℝ) < H) (gx : ℕ → Bool × ℤ) :
    ∃ A : Finset (ℕ × ℕ), Matched S B A gx ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ B.card * L * (1 + 4 * J + 2 * H) +
          16 * (edgeFreeQuadruples G U).card + 3 * progCount U := by
  obtain ⟨A, hA, hc⟩ := discard_choice (Λ := ∅) hSU hind hB hdiff hsum hdeg (by simp)
    (fun g _ => hlight g) gx
  have h0 : unchosen S B ∅ gx = ∅ := by simp [unchosen]
  rw [h0, card_empty, Nat.cast_zero, add_zero] at hc
  exact ⟨A, hA, hc⟩

-- With a unique listed map at every outsider, chosen by `gx`, nothing is unchosen.
example (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (gx : ℕ → Bool × ℤ)
    (hgx : ∀ x ∈ B, ∀ g ∈ Λ, x ∈ hits S B g → gx x = g) : unchosen S B Λ gx = ∅ := by
  ext ⟨x, a⟩
  simp only [unchosen, mem_filter, mem_product, notMem_empty, iff_false, not_and]
  rintro ⟨hx, -⟩ ⟨g, hg, hne, hxg, -⟩
  exact hne (hgx x hx g hg hxg).symm

-- No outsiders: nothing is discarded, for any list and any choice.
example {U S : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) (hH : 0 < H) (gx : ℕ → Bool × ℤ) :
    ∃ A : Finset (ℕ × ℕ), Matched S ∅ A gx ∧ (((∅ ×ˢ S) \ A).card : ℝ) = 0 := by
  obtain ⟨A, hA, -⟩ := discard_choice (B := ∅) (Λ := ∅) (H := H) hSU hind (empty_subset _)
    hdiff hsum hdeg (by simp) (fun g _ => by simpa [hits] using hH) gx
  exact ⟨A, hA, by simp⟩

/--
info: 'ErdosSwarm.Erdos530Gap93.ChoiceDiscard.discard_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms discard_choice

/--
info: 'ErdosSwarm.Erdos530Gap93.ChoiceDiscard.partner_of_not_charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partner_of_not_charged
