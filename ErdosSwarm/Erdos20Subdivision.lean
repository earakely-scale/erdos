import ErdosSwarm.Erdos20Product
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A rank-two sunflower obstruction on `2 * s + 1` points

Take the complete bipartite graph with `s` vertices on each side. Replace its first
`s / 2` diagonal edges by two edges through a common new vertex. Each old vertex
still has degree `s`, and the new vertex has degree `2 * (s / 2)`. Thus no star
has `s + 1` edges. A matching of that size would use `2 * (s + 1)` vertices.
The resulting `s ^ 2 + s / 2` pairs give a lower bound in every positive even
rank by taking products.
-/

namespace ErdosSwarm.Erdos20

open Finset

/-- `none` is the new vertex. The Boolean selects one of the two sides of the graph. -/
abbrev SubdivisionVertex (s : ℕ) := Option (Bool × Fin s)

private def subdivisionAdj {s : ℕ} : SubdivisionVertex s → SubdivisionVertex s → Prop
  | none, none => False
  | none, some (_, j) | some (_, j), none => j.val < s / 2
  | some (a, i), some (b, j) => a ≠ b ∧ (i ≠ j ∨ s / 2 ≤ i.val)

/-- The first `s / 2` edges of the diagonal matching are rerouted through `none`. -/
def subdivisionGraph (s : ℕ) : SimpleGraph (SubdivisionVertex s) where
  Adj := subdivisionAdj
  symm := ⟨by
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h
    · exact h
    · exact h
    · exact h
    · obtain ⟨hab, hij⟩ := h
      refine ⟨hab.symm, ?_⟩
      rcases eq_or_ne i j with rfl | hne
      · exact hij
      · exact Or.inl hne.symm⟩
  loopless := ⟨by
    rintro (_ | ⟨a, i⟩)
    · exact id
    · exact fun h => h.1 rfl⟩

instance (s : ℕ) : DecidableRel (subdivisionGraph s).Adj := by
  rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) <;>
    dsimp [subdivisionGraph, subdivisionAdj] <;> infer_instance

private theorem degree_sum_neighbors {s : ℕ} (x : SubdivisionVertex s) :
    (subdivisionGraph s).degree x =
      (if (subdivisionGraph s).Adj x none then 1 else 0) +
        ∑ b : Bool, ∑ j : Fin s, if (subdivisionGraph s).Adj x (some (b, j)) then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter, Fintype.sum_option, Fintype.sum_prod_type]

/-- Each original vertex either keeps its diagonal edge or exchanges it for one edge to the hub. -/
theorem subdivisionGraph_degree_some {s : ℕ} (a : Bool) (i : Fin s) :
    (subdivisionGraph s).degree (some (a, i)) = s := by
  classical
  have hi := i.isLt
  rw [degree_sum_neighbors, Fintype.sum_bool]
  by_cases h : i.val < s / 2
  · have h' : ¬s / 2 ≤ i.val := by omega
    have hsum : (∑ j : Fin s, if i = j then 0 else 1 : ℕ) = s - 1 := by
      calc
        _ = (univ.filter (i ≠ ·)).card := by simp only [card_filter, ite_not]
        _ = s - 1 := by rw [filter_ne, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    cases a <;> simp [subdivisionGraph, subdivisionAdj, h, h', hsum] <;> omega
  · have h' : s / 2 ≤ i.val := by omega
    cases a <;> simp [subdivisionGraph, subdivisionAdj, h, h']

/-- Each selected diagonal edge contributes both its endpoints as neighbors of the new vertex. -/
theorem subdivisionGraph_degree_none (s : ℕ) :
    (subdivisionGraph s).degree none = 2 * (s / 2) := by
  classical
  rw [degree_sum_neighbors, Fintype.sum_bool]
  simp [subdivisionGraph, subdivisionAdj, Fin.card_filter_val_lt,
    Nat.min_eq_right (Nat.div_le_self s 2), two_mul]

/-- The edge family, with each unordered pair viewed as its set of endpoints. -/
def subdivisionEdges (s : ℕ) : Set (Set (SubdivisionVertex s)) :=
  ((↑) : Sym2 (SubdivisionVertex s) → Set (SubdivisionVertex s)) '' (subdivisionGraph s).edgeSet

/-- The two sides have total degree `2 * s ^ 2`. The new vertex supplies the remaining degree. -/
theorem subdivisionEdges_ncard (s : ℕ) : (subdivisionEdges s).ncard = s ^ 2 + s / 2 := by
  classical
  have h := (subdivisionGraph s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at h
  simp only [subdivisionGraph_degree_some, subdivisionGraph_degree_none, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  rw [subdivisionEdges, Set.ncard_image_of_injective _ SetLike.coe_injective,
    ← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet, pow_two]
  omega

/-- Every edge has two distinct endpoints. -/
theorem subdivisionEdges_uniform {s : ℕ} {A : Set (SubdivisionVertex s)}
    (hA : A ∈ subdivisionEdges s) : A.ncard = 2 := by
  classical
  obtain ⟨e, he, rfl⟩ := hA
  have hc : (e : Set (SubdivisionVertex s)) = (e.toFinset : Set _) := by ext; simp
  rw [hc, Set.ncard_coe_finset]
  exact e.card_toFinset_of_not_isDiag ((subdivisionGraph s).not_isDiag_of_mem_edgeSet he)

private theorem ncard_disjoint_pairs_le {V : Type*} [Fintype V] {S : Set (Set V)}
    (hu : ∀ A ∈ S, A.ncard = 2) (hd : S.PairwiseDisjoint id) :
    S.ncard * 2 ≤ Nat.card V := by
  classical
  have hdisj : Pairwise (fun A B : S => Disjoint (A : Set V) (B : Set V)) :=
    fun A B h => hd A.property B.property (fun he => h (Subtype.ext he))
  calc
    S.ncard * 2 = ∑ A : S, (A : Set V).ncard := by
      simp only [fun A : S => hu A A.property, sum_const, card_univ, nsmul_eq_mul,
        Nat.cast_id, Set.fintypeCard_eq_ncard]
    _ = (⋃ A : S, (A : Set V)).ncard := by
      rw [Set.ncard_iUnion_of_finite (fun A : S => Set.toFinite (A : Set V)) hdisj,
        finsum_eq_sum_of_fintype]
    _ ≤ Nat.card V := Set.ncard_le_card _

/-- An empty kernel would use too many endpoints. A nonempty kernel would have a
vertex incident with more than `s` edges. -/
theorem subdivisionEdges_no_sunflower {s : ℕ} (hs : 1 ≤ s) :
    ¬ ∃ S ⊆ subdivisionEdges s, S.ncard = s + 1 ∧ IsSunflower S := by
  classical
  rintro ⟨S, hS, hc, K, hK⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have hd : S.PairwiseDisjoint id := fun _ hA _ hB hne =>
      Set.disjoint_iff_inter_eq_empty.mpr (hK hA hB hne)
    have h := ncard_disjoint_pairs_le (fun _ hA => subdivisionEdges_uniform (hS hA)) hd
    rw [hc, Nat.card_eq_fintype_card] at h
    simp [SubdivisionVertex] at h
    omega
  · have hnt := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega : 1 < S.ncard)).1
    have hstar (A : Set (SubdivisionVertex s)) (hA : A ∈ S) : x ∈ A := by
      obtain ⟨B, hB, hne⟩ := hnt.exists_ne A
      exact ((hK hA hB hne.symm) ▸ hx : x ∈ A ∩ B).1
    have hsub : S ⊆ ((↑) : Sym2 (SubdivisionVertex s) → Set (SubdivisionVertex s)) ''
        (subdivisionGraph s).incidenceSet x := by
      intro A hA
      obtain ⟨e, he, rfl⟩ := hS hA
      exact ⟨e, ⟨he, hstar _ hA⟩, rfl⟩
    have h := Set.ncard_le_ncard hsub
    rw [hc, Set.ncard_image_of_injective _ SetLike.coe_injective, ← Set.fintypeCard_eq_ncard,
      SimpleGraph.card_incidenceSet_eq_degree] at h
    rcases x with _ | ⟨b, i⟩
    · rw [subdivisionGraph_degree_none] at h
      omega
    · rw [subdivisionGraph_degree_some] at h
      omega

/-- The modified complete bipartite graph supplies a rank-two obstruction. -/
theorem subdivision_lt_f_two (s : ℕ) (hs : 1 ≤ s) :
    s ^ 2 + s / 2 < _root_.Erdos20.f 2 (s + 1) :=
  (lt_f_iff_exists_sunflower_free (by decide) (by omega)).mpr
    ⟨SubdivisionVertex s, subdivisionEdges s, fun _ => subdivisionEdges_uniform,
      (subdivisionEdges_ncard s).ge, subdivisionEdges_no_sunflower hs⟩

/-- Products of the rank-two family give the bound at all positive even ranks. -/
theorem subdivision_pow_lt_f (s r : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (s ^ 2 + s / 2) ^ r < _root_.Erdos20.f (2 * r) (s + 1) := by
  have hseed := subdivision_lt_f_two s hs
  have hbase : s ^ 2 + s / 2 ≤ _root_.Erdos20.f 2 (s + 1) - 1 := by omega
  have h := (Nat.pow_le_pow_left hbase r).trans
    (pred_f_pow_le_pred_f_mul (by decide : 1 ≤ 2) (by omega : 2 ≤ s + 1) hr)
  have hpos : 0 < (s ^ 2 + s / 2) ^ r := by positivity
  omega

end ErdosSwarm.Erdos20
