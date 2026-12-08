import ErdosSwarm

/-!
# Seed difference graph checks for Erdős #530

The last example checks both orientations of an edge against the additive
energy of two explicit two-point sets.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (adjacentPairs)

example {M : ℕ} (hm : LargeHost M) : (2 : ℝ) ^ 14 ≤ w M ∧ w M ^ 16 = m M :=
  scale_facts hm

example : SeedFacts := seed_facts

example {T I : Finset ℕ} (hT : T ⊆ I) (hI : IsSidon (I : Set ℕ)) :
    (seedGraph T).IsIndepSet ((I \ T : Finset ℕ) : Set ℕ) :=
  seed_facts.independent hT hI

example {M : ℕ} {T U : Finset ℕ} (hT : T ⊆ host M) (hs : IsSidon (T : Set ℕ))
    (hU : U ⊆ host M \ T) :
    (T.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 ≤
      2 * M * ((T.card : ℝ) * U.card + (adjacentPairs (seedGraph T) U).card) :=
  seed_facts.collisions hT hs hU

example {M : ℕ} {T U : Finset ℕ} (hM : 0 < M) (hu : U.Nonempty)
    (hT : T ⊆ host M) (hs : IsSidon (T : Set ℕ)) (hU : U ⊆ host M \ T)
    (hcut : 4 * (M : ℝ) ≤ (T.card : ℝ) * U.card) :
    (T.card : ℝ) ^ 2 * U.card / (4 * M) ≤ (adjacentPairs (seedGraph T) U).card / (U.card : ℝ) :=
  seed_average_degree_lower (by exact_mod_cast hM) (by exact_mod_cast hu.card_pos) hcut
    (seed_facts.collisions hT hs hU)

-- At the cutoff both sides of the degree estimate equal 6.
example : (6 : ℝ) ^ 2 * 16 / (4 * 24) ≤ 96 / 16 :=
  seed_average_degree_lower (M := 24) (h := 6) (u := 16) (a := 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private abbrev seed : Finset ℕ := {1, 3}
private abbrev vertices : Finset ℕ := {4, 6}

-- The repeated sum 1 + 6 = 3 + 4 gives both orientations of a single edge.
example : (adjacentPairs (seedGraph seed) vertices).card = 2 := by
  have hs : IsSidon (seed : Set ℕ) := by
    change ∀ a ∈ seed, ∀ b ∈ seed, ∀ c ∈ seed, ∀ d ∈ seed,
      a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)
    decide
  have h := addEnergy_eq_card_add_adjacentPairs hs vertices
  rw [show seed.addEnergy vertices = 6 by decide,
    show seed.card * vertices.card = 4 by decide] at h
  omega

#print axioms scale_facts
#print axioms addEnergy_eq_card_add_adjacentPairs
#print axioms seed_facts
#print axioms seed_average_degree_lower
