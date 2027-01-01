import ErdosSwarm.Erdos20PentagonPowers
import ErdosSwarm.Erdos20RankTwo

/-!
# Substitution into arbitrary uniform families

The outer family may contain disjoint members. Equal pairwise intersections
force three outer indices to coincide even when some repeat, by uniformity.
Substituting triangles gives 54 four-sets. Substituting pentagon triples
gives a lower bound at three times any positive rank.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

private theorem rigid_of_free {α : Type} [DecidableEq α] {T : Finset (Finset α)}
    {d : ℕ} (hu : ∀ A ∈ T, A.card = d)
    (hf : ¬ ∃ S ⊆ ((↑) : Finset α → Set α) '' (T : Set _), S.ncard = 3 ∧ IsSunflower S)
    (i j k : ↥T) (e : i.val ∩ j.val = i.val ∩ k.val)
    (g : i.val ∩ j.val = j.val ∩ k.val) : i = j ∧ i = k := by
  have eq (u v : ↥T) (h : u.val ∩ v.val = u.val) : u = v :=
    Subtype.ext (eq_of_subset_of_card_le (inter_eq_left.mp h)
      (by rw [hu _ v.property, hu _ u.property]))
  by_cases ij : i = j
  · subst j
    exact ⟨rfl, eq i k (e.symm.trans (inter_self _))⟩
  by_cases ik : i = k
  · subst k
    exact ⟨eq i j (e.trans (inter_self _)), rfl⟩
  by_cases jk : j = k
  · subst k
    exact (ij (eq j i ((inter_comm _ _).trans (g.trans (inter_self _)))).symm).elim
  let S := ({i.val, j.val, k.val} : Finset (Finset α))
  have sub : S ⊆ T :=
    insert_subset i.property (insert_subset j.property (singleton_subset_iff.mpr k.property))
  exfalso
  apply hf
  refine ⟨((↑) : Finset α → Set α) '' (S : Set _), Set.image_mono sub, ?_,
    ↑(i.val ∩ j.val), Set.Pairwise.image ?_⟩
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    simp [S, show i.val ≠ j.val from mt Subtype.ext ij,
      show i.val ≠ k.val from mt Subtype.ext ik, show j.val ≠ k.val from mt Subtype.ext jk]
  · intro A ha B hb ne
    change (A : Set α) ∩ (B : Set α) = ↑(i.val ∩ j.val)
    rw [← Finset.coe_inter]
    apply congrArg (fun X : Finset α => (X : Set α))
    simp only [S, mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | rfl | exact e.symm | exact g.symm |
        exact inter_comm _ _ | exact (inter_comm _ _).trans e.symm |
        exact (inter_comm _ _).trans g.symm

/-- Each point can independently carry any member of an intersecting block. -/
theorem HasBlock.inflate {n b d : ℕ} (h : HasBlock n b) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (f d 3 - 1) * b ^ d ≤ f (d * n) 3 - 1 := by
  classical
  have pos : 1 < f d 3 := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt
    (pow_lt_f (k := 2) hd (by decide))
  obtain ⟨α, F, hu, hs, hf⟩ := (lt_f_iff_exists_sunflower_free hd (by decide : 2 ≤ 3)).mp
    (Nat.sub_lt (by omega : 0 < f d 3) Nat.zero_lt_one)
  obtain ⟨T, ht, hm⟩ := exists_finset_family hd (by omega) hu
  have size (A : Finset α) (ha : A ∈ T) : A.card = d := by
    simpa only [Set.ncard_coe_finset] using hu _ ((hm A).mp ha)
  have free : ¬ ∃ S ⊆ ((↑) : Finset α → Set α) '' (T : Set _), S.ncard = 3 ∧ IsSunflower S := by
    rintro ⟨S, hS, hc, hK⟩
    exact hf ⟨S, hS.trans (Set.image_subset_iff.mpr fun A ha => (hm A).mp ha), hc, hK⟩
  obtain ⟨γ, L, dec, fin, C, hc, sz, -, rig⟩ :=
    HasBlock.exists_subst (fun i : ↥T => i.val) (fun i => size _ i.property)
      (rigid_of_free size free) h
  have bound := HasBlock.lt_f_of_rigid C sz rig (Nat.mul_pos hd hn)
  rw [hc, Fintype.card_coe, ht] at bound
  exact (Nat.mul_le_mul_right _ hs).trans (Nat.le_sub_one_of_lt bound)

/-- The three edges of a triangle. -/
theorem triangle_block : HasBlock 2 3 := by
  refine ⟨Fin 3, Fin 3, inferInstance, inferInstance, fun i => univ.erase i, by simp,
    ?_, ?_, ?_⟩ <;> decide

theorem fifty_four_lt_f_four_three : 54 < f 4 3 := by
  have h := triangle_block.inflate (by decide) (d := 2) (by decide)
  rw [f_two_three] at h
  change 54 ≤ f 4 3 - 1 at h
  omega

/-- Triple the rank by using one pentagon block at each point. -/
theorem pentagon_inflate {d : ℕ} (hd : 1 ≤ d) :
    (f d 3 - 1) * 10 ^ d ≤ f (3 * d) 3 - 1 := by
  rw [mul_comm 3 d]
  exact pentagon_block.inflate (by decide) hd

end ErdosSwarm.Erdos20
