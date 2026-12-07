import ErdosSwarm.Erdos944LargeK

/-!
# One-vertex gluing for the large-chromatic-number variant of Erdős #944

Two induced subgraphs cover the vertices and share a single vertex. When all
off-joint cross pairs are edges, an independent set using both sides requires
many edge deletions. A coloring after deleting a vertex can use disjoint
palettes for the two sides. This is the gluing lemma from section 3 of
`experiments/erdos944/large-k/large-k.tex`, in the edge-deletion form used
for the Martinsson–Steiner variant `Erdos944.erdos_944.variants.large_k_for_any_r`.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.LargeK

universe u

variable {V : Type u}

/-- Pulling the deleted pairs back to one side cannot increase their number. -/
private theorem indep_in_side [Finite V] {G : SimpleGraph V} {A : Set V} {q m r : ℕ}
    (hA : Hyp944 (G.induce A) q m r) {E : Set (Sym2 V)} (hE : E.ncard ≤ r)
    {s : Finset V} (hs : (G.deleteEdges E).IsIndepSet (s : Set V)) (hside : (s : Set V) ⊆ A) :
    s.card ≤ q := by
  classical
  let f := (Function.Embedding.subtype (· ∈ A)).sym2Map
  let F := f ⁻¹' E
  have hF : F.ncard ≤ E.ncard :=
    Set.ncard_le_ncard_of_injOn f (fun _ hx => hx) f.injective.injOn
  let t := s.subtype (· ∈ A)
  have ht : ((G.induce A).deleteEdges F).IsIndepSet (t : Set A) := by
    intro x hx y hy hne hxy
    obtain ⟨hadj, hpair⟩ := deleteEdges_adj.mp hxy
    exact hs (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (Subtype.val_injective.ne hne)
      (deleteEdges_adj.mpr ⟨hadj, hpair⟩)
  have hle := hA.2.1 F (hF.trans hE) t ht
  rwa [show t.card = s.card by
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun x hx => hside hx)]] at hle

/-- Distinct pairs directed from one side to the other give distinct unordered pairs. -/
private theorem cross_pairs_le [Finite V] {L R : Finset V} (hd : Disjoint L R)
    {E : Set (Sym2 V)} (hE : ∀ x ∈ L, ∀ y ∈ R, s(x, y) ∈ E) :
    L.card * R.card ≤ E.ncard := by
  let pair (p : V × V) := s(p.1, p.2)
  have hinj : Set.InjOn pair (↑(L ×ˢ R) : Set (V × V)) := by
    rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw he
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have hxw : x = w := congrArg Prod.fst h
      exact (Finset.disjoint_left.mp hd (Finset.mem_product.mp hxy).1
        (hxw ▸ (Finset.mem_product.mp hzw).2)).elim
  have hle := Set.ncard_le_ncard_of_injOn pair
    (t := E) (fun p hp => hE p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    hinj
  simpa using hle

/-- If both sides contribute a vertex away from the joint, every cross pair must be deleted. -/
private theorem indep_glue [Finite V] {G : SimpleGraph V} {A B : Set V} {j : V}
    {q m₁ m₂ r : ℕ} (hr : r + 2 ≤ q)
    (cover : ∀ x : V, x ∈ A ∨ x ∈ B) (hj : A ∩ B = {j}) (hjAB : j ∈ A ∧ j ∈ B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ≠ j → b ≠ j → G.Adj a b)
    (hA : Hyp944 (G.induce A) q m₁ r) (hB : Hyp944 (G.induce B) q m₂ r)
    (E : Set (Sym2 V)) (hE : E.ncard ≤ r) (s : Finset V)
    (hs : (G.deleteEdges E).IsIndepSet (s : Set V)) : s.card ≤ q := by
  classical
  let L := s.filter (fun x => x ∈ A ∧ x ≠ j)
  let R := s.filter (fun x => x ∈ B ∧ x ≠ j)
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · have disj : Disjoint L R := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨_, hxA, hne⟩ := Finset.mem_filter.mp hx
        have hxj : x ∈ A ∩ B := ⟨hxA, (Finset.mem_filter.mp hy).2.1⟩
        exact hne (by simpa [hj] using hxj)
      have hprod := cross_pairs_le (E := E) disj (by
        intro x hx y hy
        obtain ⟨hxs, hxA, hxj⟩ := Finset.mem_filter.mp hx
        obtain ⟨hys, hyB, hyj⟩ := Finset.mem_filter.mp hy
        have hxy := hcross x hxA y hyB hxj hyj
        by_contra hn
        exact hs hxs hys hxy.ne (deleteEdges_adj.mpr ⟨hxy, hn⟩))
      have hcov : s ⊆ insert j (L ∪ R) := by
        intro x hx
        by_cases h : x = j
        · exact Finset.mem_insert.mpr (Or.inl h)
        · apply Finset.mem_insert_of_mem
          rcases cover x with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, ha, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hb, h⟩)
      have hsum : s.card ≤ L.card + R.card + 1 := calc
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ (L ∪ R).card + 1 := Finset.card_insert_le _ _
        _ = _ := by rw [Finset.card_union_of_disjoint disj]
      have hcross_count : L.card + R.card ≤ L.card * R.card + 1 := by
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hL.card_pos.ne'
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hR.card_pos.ne'
        rw [hi, hk, Nat.succ_mul, Nat.mul_succ]
        omega
      omega
    · apply indep_in_side hA hE hs
      intro x hx
      by_contra h
      have hxj : x ≠ j := fun he => h (he ▸ hjAB.1)
      exact hR ⟨x, Finset.mem_filter.mpr ⟨hx, (cover x).resolve_left h, hxj⟩⟩
  · apply indep_in_side hB hE hs
    intro x hx
    by_contra h
    have hxj : x ≠ j := fun he => h (he ▸ hjAB.2)
    exact hL ⟨x, Finset.mem_filter.mpr ⟨hx, (cover x).resolve_right h, hxj⟩⟩

/-- If the puncture is on the first side, color its remaining vertices first.
The other palette covers only vertices on the second side away from the joint. -/
private theorem color_puncture {G : SimpleGraph V} {A B : Set V} {v j : V} {m n : ℕ}
    (cover : ∀ x : V, x ∈ A ∨ x ∈ B) (hv : v ∈ A) (hj : j ∈ A ∧ j ∈ B)
    (hc : ((G.induce A).induce {⟨v, hv⟩}ᶜ).Colorable m)
    (hd : ((G.induce B).induce {⟨j, hj.2⟩}ᶜ).Colorable n) :
    (G.induce {v}ᶜ).Colorable (m + n) := by
  classical
  obtain ⟨c⟩ := hc
  obtain ⟨d⟩ := hd
  let U := ({v}ᶜ : Set V)
  let inA (x : U) (hx : x.val ∈ A) : ({(⟨v, hv⟩ : A)}ᶜ : Set A) :=
    ⟨⟨x.val, hx⟩, fun he => x.property (congrArg Subtype.val he)⟩
  let inB (x : U) (hx : x.val ∉ A) : ({(⟨j, hj.2⟩ : B)}ᶜ : Set B) :=
    ⟨⟨x.val, (cover x.val).resolve_left hx⟩, fun he => hx ((congrArg Subtype.val he) ▸ hj.1)⟩
  let paint (x : U) : Fin m ⊕ Fin n :=
    if hx : x.val ∈ A then .inl (c (inA x hx)) else .inr (d (inB x hx))
  refine ⟨Coloring.mk (fun x => finSumFinEquiv (paint x)) ?_⟩
  intro x y hxy heq
  have he := finSumFinEquiv.injective heq
  by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
  · exact c.valid (show ((G.induce A).induce {⟨v, hv⟩}ᶜ).Adj (inA x hx) (inA y hy) from hxy)
      (by simpa [paint, hx, hy] using he)
  · simp [paint, hx, hy] at he
  · simp [paint, hx, hy] at he
  · exact d.valid (show ((G.induce B).induce {⟨j, hj.2⟩}ᶜ).Adj (inB x hx) (inB y hy) from hxy)
      (by simpa [paint, hx, hy] using he)

/-- Two induced components glued at one vertex add their puncture palette sizes
when off-joint cross pairs are edges and `r + 2 ≤ q`. -/
theorem hyp944_glue {V : Type u} [Finite V] {G : SimpleGraph V} {A B : Set V} {j : V}
    {q m₁ m₂ r : ℕ} (hr : r + 2 ≤ q)
    (hAB : A ∪ B = Set.univ) (hj : A ∩ B = {j})
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ≠ j → b ≠ j → G.Adj a b)
    (hA : Hyp944 (G.induce A) q m₁ r) (hB : Hyp944 (G.induce B) q m₂ r) :
    Hyp944 G q (m₁ + m₂) r := by
  have cover (x : V) : x ∈ A ∨ x ∈ B := show x ∈ A ∪ B from hAB ▸ Set.mem_univ x
  have hjAB : j ∈ A ∧ j ∈ B := show j ∈ A ∩ B from hj ▸ Set.mem_singleton j
  refine ⟨?_, indep_glue hr cover hj hjAB hcross hA hB, ?_⟩
  · have heq := Set.ncard_union_add_ncard_inter A B
    rw [hAB, hj, Set.ncard_univ, Set.ncard_singleton, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq B, hA.1, hB.1] at heq
    rw [Nat.mul_add]
    omega
  · intro v
    rcases cover v with hv | hv
    · exact color_puncture cover hv hjAB (hA.2.2 _) (hB.2.2 _)
    · rw [Nat.add_comm]
      exact color_puncture (fun x => (cover x).symm) hv hjAB.symm (hB.2.2 _) (hA.2.2 _)

end ErdosSwarm.Erdos944.LargeK
