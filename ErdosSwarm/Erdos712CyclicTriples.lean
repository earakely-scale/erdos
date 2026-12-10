import ErdosSwarm.Erdos712Limit
import Mathlib.Data.Finset.Sum

/-!
# A cyclic construction for the tetrahedron problem (Erdős #712)

Partition `3m` vertices into three classes of size `m`. Turán's construction takes the triples
meeting every class, and those with two vertices in one class and one in the next cyclic class.
This gives `m³ + 3·C(m,2)·m` edges. To find a missing triple among four vertices, take three
from one class if possible. Otherwise some class contains a pair and its cyclic predecessor
contains a vertex, and these three form a missing triple.
-/

namespace ErdosSwarm.Erdos712

open Finset

private abbrev Classes (m : ℕ) := Fin m ⊕ (Fin m ⊕ Fin m)

private def labelClasses (m : ℕ) : Classes m ≃ Fin (3 * m) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private abbrev Profile := ℕ × ℕ × ℕ

private def cyclicProfiles : Finset Profile := {(1, 1, 1), (2, 1, 0), (0, 2, 1), (1, 0, 2)}

private def profile {m : ℕ} (s : Finset (Classes m)) : Profile :=
  (s.toLeft.card, s.toRight.toLeft.card, s.toRight.toRight.card)

private def splitClasses (m : ℕ) : Finset (Classes m) ≃
    Finset (Fin m) × Finset (Fin m) × Finset (Fin m) :=
  sumEquiv.toEquiv.trans (Equiv.prodCongr (Equiv.refl _) sumEquiv.toEquiv)

private def setsOfProfile (m : ℕ) (p : Profile) : Finset (Finset (Classes m)) :=
  ((univ.powersetCard p.1) ×ˢ ((univ.powersetCard p.2.1) ×ˢ (univ.powersetCard p.2.2))).map
    (splitClasses m).symm.toEmbedding

private lemma mem_setsOfProfile {m : ℕ} {p : Profile} {s : Finset (Classes m)} :
    s ∈ setsOfProfile m p ↔ profile s = p := by
  rcases p with ⟨a, b, c⟩
  rw [setsOfProfile, mem_map_equiv]
  simp [splitClasses, profile, mem_powersetCard, Prod.ext_iff]

private lemma card_setsOfProfile (m : ℕ) (p : Profile) :
    (setsOfProfile m p).card = m.choose p.1 * (m.choose p.2.1 * m.choose p.2.2) := by
  simp [setsOfProfile, card_product, card_powersetCard]

private def classTriples (m : ℕ) : Finset (Finset (Classes m)) :=
  cyclicProfiles.biUnion (setsOfProfile m)

private lemma mem_classTriples {m : ℕ} {s : Finset (Classes m)} :
    s ∈ classTriples m ↔ profile s ∈ cyclicProfiles := by
  simp [classTriples, mem_setsOfProfile]

private lemma card_classTriples (m : ℕ) :
    (classTriples m).card = m ^ 3 + 3 * m.choose 2 * m := by
  have hd : (cyclicProfiles : Set Profile).PairwiseDisjoint (setsOfProfile m) := by
    intro p _ q _ hpq
    apply disjoint_left.mpr
    intro s hsp hsq
    exact hpq ((mem_setsOfProfile.mp hsp).symm.trans (mem_setsOfProfile.mp hsq))
  rw [classTriples, card_biUnion hd]
  simp [card_setsOfProfile, cyclicProfiles]
  ring

private lemma sum_profile {m : ℕ} (s : Finset (Classes m)) :
    (profile s).1 + (profile s).2.1 + (profile s).2.2 = s.card := by
  simp only [profile, add_assoc, card_toLeft_add_card_toRight]

private lemma classTriple_card {m : ℕ} {s : Finset (Classes m)} (hs : s ∈ classTriples m) :
    s.card = 3 := by
  have hp := mem_classTriples.mp hs
  simp only [cyclicProfiles, mem_insert, mem_singleton] at hp
  rw [← sum_profile s]
  rcases hp with h | h | h | h <;> rw [h] <;> decide

private lemma missing_profile {a b c : ℕ} (hs : a + b + c = 4) :
    ∃ i j k : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ i + j + k = 3 ∧ (i, j, k) ∉ cyclicProfiles := by
  have h : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ (1 ≤ a ∧ 2 ≤ b) ∨ (1 ≤ b ∧ 2 ≤ c) ∨ (2 ≤ a ∧ 1 ≤ c) := by
    omega
  rcases h with ha | hb | hc | ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨ha, hc⟩
  · exact ⟨3, 0, 0, ha, Nat.zero_le _, Nat.zero_le _, rfl, by decide⟩
  · exact ⟨0, 3, 0, Nat.zero_le _, hb, Nat.zero_le _, rfl, by decide⟩
  · exact ⟨0, 0, 3, Nat.zero_le _, Nat.zero_le _, hc, rfl, by decide⟩
  · exact ⟨1, 2, 0, ha, hb, Nat.zero_le _, rfl, by decide⟩
  · exact ⟨0, 1, 2, Nat.zero_le _, hb, hc, rfl, by decide⟩
  · exact ⟨2, 0, 1, ha, Nat.zero_le _, hc, rfl, by decide⟩

private lemma classTriples_free (m : ℕ) : ¬ (classTriples m).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨s, hs, hclique⟩
  obtain ⟨i, j, k, hi, hj, hk, hsum, hmiss⟩ := missing_profile ((sum_profile s).trans hs)
  obtain ⟨A, hA, hAi⟩ := exists_subset_card_eq hi
  obtain ⟨B, hB, hBj⟩ := exists_subset_card_eq hj
  obtain ⟨C, hC, hCk⟩ := exists_subset_card_eq hk
  let t := A.disjSum (B.disjSum C)
  have hsub : t ⊆ s := disjSum_subset.mpr ⟨hA, disjSum_subset.mpr ⟨hB, hC⟩⟩
  have ht : t ∈ s.powersetCard 3 := mem_powersetCard.mpr ⟨hsub, by
    simpa only [t, card_disjSum, hAi, hBj, hCk, add_assoc] using hsum⟩
  have hp := mem_classTriples.mp (hclique ht)
  apply hmiss
  simpa [t, profile, hAi, hBj, hCk] using hp

/-- The cyclic three-class construction on `3m` labelled vertices. -/
def cyclicTripleFamily (m : ℕ) : Finset (Finset (Fin (3 * m))) :=
  (classTriples m).map (labelClasses m).finsetCongr.toEmbedding

theorem card_cyclicTripleFamily (m : ℕ) :
    (cyclicTripleFamily m).card = m ^ 3 + 3 * m.choose 2 * m := by
  rw [cyclicTripleFamily, card_map, card_classTriples]

theorem cyclicTripleFamily_uniform (m : ℕ) : (cyclicTripleFamily m).IsUniform 3 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_map.mp ht
  simpa using classTriple_card hs

theorem cyclicTripleFamily_free (m : ℕ) :
    ¬ (cyclicTripleFamily m).ContainsCompleteHypergraph 3 4 := by
  let e := labelClasses m
  rintro ⟨s, hs, hclique⟩
  apply classTriples_free m
  refine ⟨s.map e.symm.toEmbedding, by simpa using hs, ?_⟩
  intro t ht
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have hsub' : t.map e.toEmbedding ⊆ s := by
    simpa [map_map] using (map_subset_map.mpr hsub :
      t.map e.toEmbedding ⊆ (s.map e.symm.toEmbedding).map e.toEmbedding)
  have ht' : e.finsetCongr t ∈ s.powersetCard 3 :=
    mem_powersetCard.mpr ⟨hsub', by simpa using hcard⟩
  exact e.finsetCongr.symm_apply_apply t ▸ mem_map_equiv.mp (hclique ht')

/-- Turán's balanced cyclic construction gives `m³ + 3·C(m,2)·m` tetrahedron-free triples. -/
theorem cyclic_triples_le_cliqueExtremalNumber (m : ℕ) :
    m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3 * m) 3 4 := by
  rw [← card_cyclicTripleFamily]
  apply card_le_extremalNumber (h2 := cyclicTripleFamily_free m)
  intro t ht
  exact mem_powersetCard.mpr ⟨subset_univ _, cyclicTripleFamily_uniform m t ht⟩

end ErdosSwarm.Erdos712
