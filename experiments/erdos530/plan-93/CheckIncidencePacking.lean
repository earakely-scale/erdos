import ErdosSwarm

/-!
# Erdős #530, 93/100 plan P4: the incidence packing of threshold Lemma 4

Imports only the library root. Restates `incidence_packing` token for token from `Plan.lean`,
unfolds `IncidencePacking` and checks its use in Plan's assemblies. Restates P4c's bound on the
unchosen incidences of the maximal-weight choice, `2|X| ≤ J |Λ| ∑_Λ w`, with `∑_Λ w` bounded by
the total number of hits of an inverse-closed list. With no outsiders the loss is `48P + 100Q`.
-/

open Finset ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap96 ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.PackingProof
open ErdosSwarm.Erdos530Gap94 (RepBound Matched)
open scoped Classical

-- Plan.lean's statement.
theorem incidence_packing' : IncidencePacking := incidence_packing

-- The same statement, unfolded.
example {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {K J H : ℝ}
    (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) (hrep : RepBound S J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) (hK : 1 < K) (hH : 1 ≤ H)
    (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤
        loss4 B.card L K J H (progCount U) (edgeFreeQuadruples G U).card :=
  incidence_packing hSU hind hB hrep hdeg hK hH hsep

-- Its use in Plan.lean's `outer_cover` (C1 with the proved G2, G2′ and C0).
example : FirstLeafSize :=
  first_leaf_size incidence_packing group_window group_exclusion first_error

-- The unchosen incidences of the maximal-weight choice.
example (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) {J : ℝ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J) :
    2 * ((ChoiceDiscard.unchosen S B Λ (choice S B Λ)).card : ℝ) ≤
      J * Λ.card * ∑ g ∈ Λ, (wt S B g : ℝ) :=
  card_unchosen_choice_le S B Λ hdiff hsum

-- The weights of an inverse-closed list are paid for by its hits.
example (S B : Finset ℕ) {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) :
    (∑ g ∈ Λ, (wt S B g : ℝ)) ≤ ∑ g ∈ Λ, ((hits S B g).card : ℝ) :=
  sum_wt_le S B hinv

-- The chosen map at an outsider with a listed map is listed there and of largest weight.
example {S B : Finset ℕ} {Λ : Finset (Bool × ℤ)} {x : ℕ}
    (h : (Λ.filter fun g => x ∈ hits S B g).Nonempty) :
    choice S B Λ x ∈ Λ ∧ x ∈ hits S B (choice S B Λ x) ∧
      ∀ g ∈ Λ, x ∈ hits S B g → wt S B g ≤ wt S B (choice S B Λ x) := by
  obtain ⟨hc, hmax⟩ := choice_spec (Λ := Λ) h
  exact ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2,
    fun g hg hx => hmax g (mem_filter.mpr ⟨hg, hx⟩)⟩

-- With an empty list nothing is unchosen.
example (S B : Finset ℕ) (gx : ℕ → Bool × ℤ) : ChoiceDiscard.unchosen S B ∅ gx = ∅ := by
  simp [ChoiceDiscard.unchosen]

-- No outsiders: the loss is only the progression and quadruple terms.
example {U S : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {K J H : ℝ}
    (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hrep : RepBound S J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) (hK : 1 < K) (hH : 1 ≤ H) :
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S ∅ A g ∧
      (((∅ ×ˢ S) \ A).card : ℝ) ≤
        48 * progCount U + 100 * (edgeFreeQuadruples G U).card := by
  obtain ⟨A, g, hA, hb⟩ := incidence_packing hSU hind (empty_subset _) hrep hdeg hK hH
    (by simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div]; positivity)
  refine ⟨A, g, hA, hb.trans_eq ?_⟩
  simp [loss4]

/--
info: 'ErdosSwarm.Erdos530Gap93.incidence_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms incidence_packing

/--
info: 'ErdosSwarm.Erdos530Gap93.PackingProof.card_unchosen_choice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_unchosen_choice_le

/--
info: 'ErdosSwarm.Erdos530Gap93.PackingProof.sum_wt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_wt_le
