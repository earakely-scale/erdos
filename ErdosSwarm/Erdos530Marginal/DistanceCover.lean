import ErdosSwarm.Erdos530Marginal.PopularClique
import ErdosSwarm.Erdos530Gap103.IncidenceDiscard

/-!
# Erdős #530: two cliques for each distance

Discard ordered pairs instead of deleting sites. An edge across two pairs of the
same distance forces a matching of popular edges by the hypothesis on B. The
other exceptional pairs come from progressions and edge-free quadruples.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap103.Discard
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

variable {G : SimpleGraph ℕ} {U : Finset ℕ} {θ : ℕ} {B : Finset (ℕ × ℕ)}

/-- Compare parallel pairs, with the second pair oriented to match the first. -/
private theorem parallel_cover
    (hs : ∀ x y, (x,y) ∈ B → (y,x) ∈ B)
    (hc : ∀ x ∈ U, ∀ y ∈ U, (x,y) ∉ B → ∀ u ∈ U, ∀ v ∈ U, y ≠ v →
      G.Adj x u → ∀ b, pairLabel b (x,u) = pairLabel b (y,v) →
        u ∈ popularNbrs G U θ x ∧ v ∈ popularNbrs G U θ y)
    {x y u v : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (hn : (x,y) ∉ B) (hq : (x,y) ∉ quadPairs G U)
    (a : ¬ G.Adj x y) (b : ¬ G.Adj u v) (he : x + v = y + u)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    let K := popularNbrs G U θ x ∪ popularNbrs G U θ y
    u ∈ K ∧ v ∈ K := by
  have hn' : (y,x) ∉ B := fun h => hn (hs _ _ h)
  by_cases h₁ : G.Adj x u
  · obtain ⟨i,j⟩ := hc x hx y hy hn u hu v hv yv h₁ true (by simp [pairLabel]; omega)
    exact ⟨mem_union_left _ i,mem_union_right _ j⟩
  by_cases h₂ : G.Adj y v
  · obtain ⟨i,j⟩ := hc y hy x hx hn' v hv u hu xu h₂ true (by simp [pairLabel]; omega)
    exact ⟨mem_union_left _ j,mem_union_right _ i⟩
  by_cases h₃ : G.Adj x v
  · obtain ⟨i,j⟩ := hc x hx y hy hn v hv u hu yu h₃ false (by simp [pairLabel]; omega)
    exact ⟨mem_union_right _ j,mem_union_left _ i⟩
  by_cases h₄ : G.Adj y u
  · obtain ⟨i,j⟩ := hc y hy x hx hn' u hu v hv xv h₄ false (by simp [pairLabel]; omega)
    exact ⟨mem_union_right _ i,mem_union_left _ j⟩
  exact (hq (mem_quadPairs hx hv hy hu he xy xu yu xv h₃ a h₁
    (fun h => h₂ h.symm) (fun h => b h.symm) h₄ (.inl rfl) (.inr (.inr (.inl rfl))))).elim

/-- Outside D every positive distance gives a matching covered by two cliques.
The uniqueness conclusion even allows a discarded rival pair. -/
theorem exists_distance_cover
    (hs : ∀ x y, (x,y) ∈ B → (y,x) ∈ B)
    (hc : ∀ x ∈ U, ∀ y ∈ U, (x,y) ∉ B → ∀ u ∈ U, ∀ v ∈ U, y ≠ v →
      G.Adj x u → ∀ b, pairLabel b (x,u) = pairLabel b (y,v) →
        u ∈ popularNbrs G U θ x ∧ v ∈ popularNbrs G U θ y) :
    ∃ D : Finset (ℕ × ℕ),
      D.card ≤ 2 * (B.card + #(popularBad G U θ) * U.card + #(adjPairs G U) +
        progCount U + #(edgeFreeQuadruples G U) * 16) ∧
      (∀ x y, (x,y) ∈ D → (y,x) ∈ D) ∧
      ∀ d : ℕ, 0 < d → ∃ K ⊆ U, ∃ J ⊆ U, G.IsClique (K : Set ℕ) ∧ G.IsClique (J : Set ℕ) ∧
        ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y = d → (x,y) ∉ D →
          x ∈ K ∪ J ∧ ∀ z ∈ U, Nat.dist x z = d → y = z := by
  let A := ((U ×ˢ U ×ˢ U).filter fun t => t.1 + t.2.1 = 2 * t.2.2).image fun t => (t.2.2,t.1)
  let X := popularBad G U θ
  let S := B ∪ (X ×ˢ U) ∪ adjPairs G U ∪ A ∪ quadPairs G U
  let D := S ∪ S.image Prod.swap
  have rev (x y : ℕ) (h : (x,y) ∈ D) : (y,x) ∈ D := by
    simpa [D,Prod.ext_iff,or_comm] using h
  refine ⟨D, ?_, rev, ?_⟩
  · have hA : A.card ≤ progCount U := card_image_le
    have hS : S.card ≤ B.card + X.card * U.card + #(adjPairs G U) +
        progCount U + #(edgeFreeQuadruples G U) * 16 := by
      unfold S
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_quadPairs_le G U))
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ hA)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_union_le _ _).trans (by rw [card_product])
    exact (card_union_le _ _).trans ((Nat.add_le_add hS (card_image_le.trans hS)).trans
      (by rw [two_mul]))
  intro d hd
  have clean {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (he : Nat.dist x y = d) (hn : (x,y) ∉ D) :
      (x,y) ∉ B ∧ x ∉ X ∧ ¬G.Adj x y ∧ (x,y) ∉ quadPairs G U ∧
        ∀ z ∈ U, Nat.dist x z = d → y = z := by
    have h : (x,y) ∉ S := fun m => hn (mem_union_left _ m)
    simp only [S,mem_union,mem_product,hy,and_true,not_or] at h
    refine ⟨h.1.1.1.1,h.1.1.1.2,fun a => h.1.1.2 (mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩,a⟩),h.2,?_⟩
    intro z hz he'
    by_contra hne
    apply h.1.2
    refine mem_image.mpr ⟨(y,z,x),mem_filter.mpr
      ⟨mem_product.mpr ⟨hy,mem_product.mpr ⟨hz,hx⟩⟩,?_⟩,rfl⟩
    simp only [Nat.dist] at he he'
    change y + z = 2 * x
    omega
  by_cases h : ∃ x ∈ U, ∃ y ∈ U, Nat.dist x y = d ∧ (x,y) ∉ D
  case neg =>
    exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,fun x hx y hy he hn =>
      (h ⟨x,hx,y,hy,he,hn⟩).elim⟩
  obtain ⟨x,hx,y,hy,he,hn⟩ := h
  have he' : Nat.dist y x = d := (Nat.dist_comm _ _).trans he
  obtain ⟨hb,cx,a,hq,ux⟩ := clean hx hy he hn
  obtain ⟨-,cy,-,-,uy⟩ := clean hy hx he' (fun m => hn (rev _ _ m))
  refine ⟨insert x (popularNbrs G U θ x),insert_subset hx (filter_subset _ _),
    insert y (popularNbrs G U θ y),insert_subset hy (filter_subset _ _),
    by simpa using isClique_insert_popularNbrs hx cx,
    by simpa using isClique_insert_popularNbrs hy cy,?_⟩
  intro u hu v hv f n
  obtain ⟨-,-,b,-,uniq⟩ := clean hu hv f n
  refine ⟨?_,uniq⟩
  by_cases xu : x = u
  · simp [xu]
  by_cases yu : y = u
  · simp [yu]
  have xv : x ≠ v := fun H => yu (ux u hu (by rw [H,Nat.dist_comm]; exact f))
  have yv : y ≠ v := fun H => xu (uy u hu (by rw [H,Nat.dist_comm]; exact f))
  have xy : x ≠ y := by intro e; simp [e] at he; omega
  have alt : x + v = y + u ∨ x + u = y + v := by
    simp only [Nat.dist] at he f
    omega
  have key : u ∈ popularNbrs G U θ x ∪ popularNbrs G U θ y := by
    rcases alt with g | g
    · exact (parallel_cover hs hc hx hy hu hv hb hq a b g xy xu xv yu yv).1
    · exact (parallel_cover hs hc hx hy hv hu hb hq a (fun h => b h.symm) g xy xv xu yv yu).2
  exact union_subset_union (subset_insert _ _) (subset_insert _ _) key

end ErdosSwarm.Erdos530Marginal
