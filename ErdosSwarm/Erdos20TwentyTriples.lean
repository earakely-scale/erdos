import ErdosSwarm.Erdos20Product

/-!
# Twenty triples with no three-petal sunflower

Take a pentagon with vertices numbered modulo five and an extra point `5`. The ten triples
are the pentagon edges with `5` adjoined and the complements of its diagonals inside the
pentagon. Two of these ten triples always meet, and each pair of vertices belongs to exactly
two triples. Thus a sunflower of three distinct triples in this block would need a one-point
kernel. Its three petals outside the kernel would be disjoint pairs on five points.

Two disjoint copies give twenty triples. An empty kernel would require two disjoint triples
in one copy. A nonempty kernel would put all three triples in a single copy. The resulting
lower bound for `Erdos20.f 3 3` extends to every positive multiple of rank three by the
product theorem.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

/-- The five triples through the extra point and the five complements of diagonals. -/
def pentagonTriples : Finset (Finset (Fin 6)) :=
  {{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5},
   {1, 3, 4}, {0, 2, 4}, {0, 1, 3}, {1, 2, 4}, {0, 2, 3}}

/-- Copies of the same family on vertices `0,…,5` and `6,…,11`. -/
def twentyTriples : Finset (Finset (Fin 12)) :=
  pentagonTriples.image (Finset.map (Fin.castAddEmb 6)) ∪
    pentagonTriples.image (Finset.map (Fin.natAddEmb 6))

theorem twentyTriples_card : twentyTriples.card = 20 := by decide +kernel

theorem twentyTriples_uniform : ∀ A ∈ twentyTriples, A.card = 3 := by
  have uniform : ∀ A : twentyTriples, A.val.card = 3 := by decide +kernel
  exact fun A hA => uniform ⟨A, hA⟩

/-- Three distinct members have at least two different pairwise intersections. -/
theorem twentyTriples_no_sunflower :
    ¬ ∃ S ⊆ twentyTriples, S.card = 3 ∧
      ∃ K : Finset (Fin 12), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K := by
  rintro ⟨S, hS, hcard, K, hK⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  have ha : a ∈ ({a, b, c} : Finset _) := by simp
  have hb : b ∈ ({a, b, c} : Finset _) := by simp
  have hc : c ∈ ({a, b, c} : Finset _) := by simp
  have different : ∀ A B C : twentyTriples, A.val ≠ B.val → A.val ≠ C.val → B.val ≠ C.val →
      ¬ (A.val ∩ B.val = A.val ∩ C.val ∧ A.val ∩ B.val = B.val ∩ C.val) := by decide +kernel
  exact different ⟨a, hS ha⟩ ⟨b, hS hb⟩ ⟨c, hS hc⟩ hab hac hbc
    ⟨(hK a ha b hb hab).trans (hK a ha c hc hac).symm,
     (hK a ha b hb hab).trans (hK b hb c hc hbc).symm⟩

/-- The twenty triples witness the strict lower bound for the Formal Conjectures threshold. -/
theorem twenty_lt_f_three_three : 20 < f 3 3 := by
  classical
  let F := ((↑) : Finset (Fin 12) → Set (Fin 12)) '' (twentyTriples : Set _)
  apply (lt_f_iff_exists_sunflower_free (by decide) (by decide)).mpr
  refine ⟨Fin 12, F, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    simpa only [Set.ncard_coe_finset] using twentyTriples_uniform A hA
  · change 20 ≤ (Set.image _ _).ncard
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      twentyTriples_card]
  · rintro ⟨S, hSF, hScard, K, hK⟩
    obtain ⟨G, hG, rfl⟩ := Set.subset_image_iff.mp hSF
    obtain ⟨T, rfl⟩ := (Set.toFinite G).exists_finset_coe
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset] at hScard
    apply twentyTriples_no_sunflower
    refine ⟨T, hG, hScard, K.toFinset, ?_⟩
    intro A hA B hB hne
    apply Finset.coe_injective
    simpa only [Finset.coe_inter, Set.coe_toFinset] using
      hK (Set.mem_image_of_mem _ hA) (Set.mem_image_of_mem _ hB) (Finset.coe_injective.ne hne)

/-- Products of the twenty triples give a strict lower bound in every positive rank `3*r`. -/
theorem twenty_pow_lt_f_three_mul (r : ℕ) (hr : 1 ≤ r) : 20 ^ r < f (3 * r) 3 := by
  have hseed := twenty_lt_f_three_three
  have hbase : 20 ≤ f 3 3 - 1 := by omega
  have h := (Nat.pow_le_pow_left hbase r).trans
    (pred_f_pow_le_pred_f_mul (n := 3) (k := 3) (by decide) (by decide) hr)
  have hpos : 0 < 20 ^ r := by positivity
  omega

end ErdosSwarm.Erdos20
