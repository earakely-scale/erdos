import ErdosSwarm.Erdos530HPerfect

/-!
# Erdős #530 P9ct. Clique sums preserve h-perfection

This formalises “Clique sums” in
`experiments/erdos530/upper-marginal-sharp/terminal/SINGLE_PAIR.md`.
Lean checks the stable-set gluing lemma (also Lemma 1b of the neighbouring
`cmax/NOTES.md`), the h-perfection theorem, its converse by heredity, and the
diamond (a complete graph on four vertices with one edge removed).

A stable set meets the separator clique in at most one vertex. Thus the vertex
marginals determine the law of this intersection, including the probability of
missing the clique. Couple the two stable sets on this common choice and take
their union. The empty separator gives the disjoint union case.

The non-adjacent 2-cut rule and its applications to specific terminal host graphs
are outside this formalisation. No bound on Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- Induced embeddings preserve feasibility on restriction. -/
lemma InHStab.restrict {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {x : V → ℚ} (hx : InHStab G x) : InHStab H (x ∘ f) := by
  classical
  refine ⟨fun v => hx.nonneg _, fun K hK => ?_, fun v c hc ho => ?_⟩
  · have hk : G.IsClique (↑(K.image f) : Set V) := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      exact f.map_adj_iff.mpr (hK hu hw (fun h => hab (congrArg f h)))
    simp only [Function.comp_apply]
    rw [← Finset.sum_image f.injective.injOn (f := x)]
    exact hx.clique _ hk
  · have h := hx.cycle (f v) (c.map f.toHom)
      ((Walk.isCycle_map_iff_of_injective f.injective).2 hc) (by simpa using ho)
    rw [Walk.length_map, Walk.support_map, ← List.map_tail, List.map_map] at h
    exact h

namespace CliqueSum
open scoped Classical

/-- A finite distribution of stable sets supported on one side of the cover. -/
private structure Law (G : SimpleGraph V) (A : Set V) (x : V → ℚ) where
  I : Type
  [inst : Fintype I]
  p : I → ℚ
  S : I → Set V
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  sub : ∀ i, S i ⊆ A
  stable : ∀ i, G.IsIndepSet (S i)
  marg : ∀ v ∈ A, (∑ i, if v ∈ S i then p i else 0) = x v

attribute [local instance] Law.inst

variable {G : SimpleGraph V} {A B K : Set V} {x : V → ℚ}

private lemma exists_law (hA : (fun v : A => x v) ∈ stab (G.induce A)) :
    Nonempty (Law G A x) := by
  obtain ⟨I, _, p, z, hp, hp1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hA
  change ∀ i, ∃ S : Set A, (G.induce A).IsIndepSet S ∧ z i = S.indicator 1 at hz
  choose T ht heq using hz
  refine ⟨⟨I, p, fun i => Subtype.val '' T i, hp, hp1, ?_, ?_, ?_⟩⟩
  · rintro i _ ⟨u, _, rfl⟩
    exact u.property
  · rintro i _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact ht i hu hw (fun h => hne (congrArg Subtype.val h))
  · intro v hv
    have h := congrFun he (⟨v, hv⟩ : A)
    rw [Finset.sum_apply] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    have e : v ∈ Subtype.val '' T i ↔ (⟨v, hv⟩ : A) ∈ T i := by
      constructor
      · rintro ⟨⟨_, _⟩, hu, rfl⟩
        exact hu
      · exact fun hu => ⟨_, hu, rfl⟩
    simp [e, heq, Set.indicator_apply]

/-- Every function of the intersection with a clique is affine in the membership
indicators of a stable set. -/
private lemma eval_inter [Fintype K] (hK : G.IsClique K) {S : Set V}
    (hs : G.IsIndepSet S) (F : Set V → ℚ) :
    F (S ∩ K) = F ∅ + ∑ v : K, if v.val ∈ S then F {v.val} - F ∅ else 0 := by
  by_cases h : (S ∩ K).Nonempty
  · obtain ⟨u, hu, huk⟩ := h
    have uniq : ∀ v ∈ S ∩ K, v = u := by
      intro v hv
      by_contra hne
      exact hs hv.1 hu hne (hK hv.2 huk hne)
    have he : S ∩ K = {u} := by
      ext v
      exact ⟨uniq v, by rintro rfl; exact ⟨hu, huk⟩⟩
    rw [he, Fintype.sum_eq_single (⟨u, huk⟩ : K)]
    · simp [hu]
    · intro v hv
      exact if_neg (fun hvs => hv (Subtype.ext (uniq _ ⟨hvs, v.property⟩)))
  · have hem : S ∩ K = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hn : ∀ v : K, v.val ∉ S := fun v hv => h ⟨_, hv, v.property⟩
    simp [hem, hn]

private lemma law_inter [Fintype K] (hK : G.IsClique K) (L : Law G A x)
    (hKA : K ⊆ A) (F : Set V → ℚ) :
    ∑ i, L.p i * F (L.S i ∩ K) = F ∅ + ∑ v : K, x v * (F {v.val} - F ∅) := by
  simp_rw [fun i => eval_inter hK (L.stable i) F, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, L.total, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← L.marg v (hKA v.property), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

section Coupling
variable {I J : Type} [Fintype I] [Fintype J] {α : Type*}
    {p : I → ℚ} {q : J → ℚ} {f : I → α} {g : J → α} {r : α → ℚ}

/-- Conditional products recover the first marginal, even on fibers of zero mass. -/
private lemma row_sum (hp : ∀ i, 0 ≤ p i)
    (hf : ∀ a, (∑ i, if f i = a then p i else 0) = r a)
    (hg : ∀ a, (∑ j, if g j = a then q j else 0) = r a) (i : I) :
    (∑ j, if g j = f i then p i * q j / r (f i) else 0) = p i := by
  have hle : p i ≤ r (f i) := by
    rw [← hf]
    have h := Finset.single_le_sum (f := fun k => if f k = f i then p k else 0)
      (fun k _ => by split <;> simp [hp]) (Finset.mem_univ i)
    simpa using h
  calc
    _ = p i * (∑ j, if g j = f i then q j else 0) / r (f i) := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp
    _ = p i := by
      rw [hg]
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      · exact mul_div_cancel_right₀ _ (hi.trans_le hle).ne'

private lemma couple (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ a, (∑ i, if f i = a then p i else 0) = ∑ j, if g j = a then q j else 0) :
    ∃ w : I → J → ℚ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧
      (∀ j, ∑ i, w i j = q j) ∧ ∀ i j, w i j ≠ 0 → f i = g j := by
  let r := fun a => ∑ j, if g j = a then q j else 0
  have hg : ∀ a, (∑ j, if g j = a then q j else 0) = r a := fun _ => rfl
  refine ⟨fun i j => if g j = f i then p i * q j / r (f i) else 0,
    ?_, row_sum hp h hg, ?_, ?_⟩
  · intro i j
    have hr : 0 ≤ r (f i) := Finset.sum_nonneg fun k _ => by split <;> simp [hq]
    dsimp only
    split
    · exact div_nonneg (mul_nonneg (hp _) (hq _)) hr
    · exact le_rfl
  · intro j
    refine Eq.trans (Finset.sum_congr rfl ?_) (row_sum hq hg h j)
    intro i _
    by_cases e : g j = f i
    · simp [e, mul_comm]
    · simp [e, Ne.symm e]
  · intro i j hij
    exact (of_not_not fun e => hij (if_neg e)).symm

/-- Summing the joint distribution against any function that depends only on the
first coordinate on its support. -/
private lemma sum_left (w : I → J → ℚ) (hw : ∀ i, ∑ j, w i j = p i)
    (z : I → J → ℚ) (y : I → ℚ) (hy : ∀ i j, w i j ≠ 0 → z i j = y i) :
    ∑ i, ∑ j, w i j * z i j = ∑ i, p i * y i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hw, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : w i j = 0
  · simp [h]
  · rw [hy i j h]

end Coupling

private lemma law_marg (L : Law G A x) (v : V) (hv : v ∈ A) :
    ∑ i, L.p i * (L.S i).indicator (1 : V → ℚ) v = x v := by
  simpa [Set.indicator_apply] using L.marg v hv

/-- A compatible pair has a stable union that restricts to the given sets. -/
private lemma union_ok (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    {S T : Set V} (hs : S ⊆ A) (ht : T ⊆ B) (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
    (he : S ∩ (A ∩ B) = T ∩ (A ∩ B)) :
    G.IsIndepSet (S ∪ T) ∧ (∀ v ∈ A, v ∈ S ∪ T ↔ v ∈ S) ∧
      (∀ v ∈ B, v ∈ S ∪ T ↔ v ∈ T) := by
  have ha : ∀ v ∈ A, v ∈ S ∪ T ↔ v ∈ S := by
    intro v hv
    refine ⟨fun h => h.elim id fun ht' => ?_, Or.inl⟩
    exact (show v ∈ S ∩ (A ∩ B) by rw [he]; exact ⟨ht', hv, ht ht'⟩).1
  have hb : ∀ v ∈ B, v ∈ S ∪ T ↔ v ∈ T := by
    intro v hv
    refine ⟨fun h => h.elim (fun hs' => ?_) id, Or.inr⟩
    exact (show v ∈ T ∩ (A ∩ B) by rw [← he]; exact ⟨hs', hs hs', hv⟩).1
  refine ⟨?_, ha, hb⟩
  intro u hu v hv hne
  by_cases h : u ∈ A ∧ v ∈ A
  · exact hS ((ha u h.1).mp hu) ((ha v h.2).mp hv) hne
  by_cases h' : u ∈ B ∧ v ∈ B
  · exact hT ((hb u h'.1).mp hu) ((hb v h'.2).mp hv) hne
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (h ⟨hs hu, hs hv⟩).elim
  · exact hsep u ⟨hs hu, fun e => h' ⟨e, ht hv⟩⟩ v ⟨ht hv, fun e => h ⟨hs hu, e⟩⟩
  · exact fun hadj => hsep v ⟨hs hv, fun e => h' ⟨ht hu, e⟩⟩
      u ⟨ht hu, fun e => h ⟨e, hs hv⟩⟩ hadj.symm
  · exact (h' ⟨ht hu, ht hv⟩).elim

private lemma glue [Finite V] (hAB : A ∪ B = Set.univ) (hK : G.IsClique (A ∩ B))
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (L : Law G A x) (R : Law G B x) : x ∈ stab G := by
  let K := A ∩ B
  let _ := Fintype.ofFinite K
  have he : ∀ U : Set V, (∑ i, if L.S i ∩ K = U then L.p i else 0) =
      ∑ j, if R.S j ∩ K = U then R.p j else 0 := by
    intro U
    let F : Set V → ℚ := fun D => if D = U then 1 else 0
    simpa [F, K] using (law_inter hK L Set.inter_subset_left F).trans
      (law_inter hK R Set.inter_subset_right F).symm
  obtain ⟨w, hw, hrow, hcol, hmatch⟩ := couple (f := fun i => L.S i ∩ K)
    (g := fun j => R.S j ∩ K) L.nonneg R.nonneg he
  let U := fun i j => if w i j = 0 then ∅ else L.S i ∪ R.S j
  have ok := fun i j (h : w i j ≠ 0) =>
    union_ok hsep (L.sub i) (R.sub j) (L.stable i) (R.stable j) (hmatch i j h)
  refine mem_convexHull_of_exists_fintype (s := {z | ∃ S, G.IsIndepSet S ∧ z = S.indicator 1})
    (fun ij : L.I × R.I => w ij.1 ij.2) (fun ij => (U ij.1 ij.2).indicator 1)
    (fun ij => hw _ _) ?_ ?_ ?_
  · simp_rw [Fintype.sum_prod_type, hrow, L.total]
  · rintro ⟨i, j⟩
    refine ⟨U i j, ?_, rfl⟩
    unfold U
    split
    · simp [IsIndepSet]
    · exact (ok i j ‹_›).1
  · funext v
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hv : v ∈ A ∪ B := hAB.symm ▸ Set.mem_univ v
    rcases hv with hv | hv
    · refine Eq.trans (sum_left w hrow (fun i j => (U i j).indicator 1 v) _ ?_)
        (law_marg L v hv)
      intro i j h
      simp only [U, if_neg h, Set.indicator_apply, (ok i j h).2.1 v hv]
    · rw [Finset.sum_comm]
      refine Eq.trans (sum_left (fun j i => w i j) hcol (fun j i => (U i j).indicator 1 v) _ ?_)
        (law_marg R v hv)
      intro j i h
      simp only [U, if_neg h, Set.indicator_apply, (ok i j h).2.2 v hv]

end CliqueSum
open CliqueSum

/-- Stable-set polytope membership glues along a separating clique. -/
theorem mem_stab_of_clique_cover [Finite V] {G : SimpleGraph V} {A B : Set V} {x : V → ℚ}
    (hAB : A ∪ B = Set.univ) (hK : G.IsClique (A ∩ B))
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hA : (fun v : A => x v) ∈ stab (G.induce A))
    (hB : (fun v : B => x v) ∈ stab (G.induce B)) : x ∈ stab G := by
  obtain ⟨L⟩ := exists_law (x := x) hA
  obtain ⟨R⟩ := exists_law (x := x) hB
  exact glue hAB hK hsep L R

/-- Two h-perfect induced subgraphs covering a graph along a separating clique
give an h-perfect graph. -/
theorem HPerfect.of_clique_cover [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : A ∪ B = Set.univ) (hK : G.IsClique (A ∩ B))
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hA : HPerfect (G.induce A)) (hB : HPerfect (G.induce B)) : HPerfect G := by
  intro x hx
  exact mem_stab_of_clique_cover hAB hK hsep
    (hA _ (hx.restrict (Embedding.induce A))) (hB _ (hx.restrict (Embedding.induce B)))

/-- H-perfection can be checked on both sides of a separating clique. -/
theorem hPerfect_iff_of_clique_cover [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : A ∪ B = Set.univ) (hK : G.IsClique (A ∩ B))
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    HPerfect G ↔ HPerfect (G.induce A) ∧ HPerfect (G.induce B) :=
  ⟨fun h => ⟨h.of_embedding (Embedding.induce A), h.of_embedding (Embedding.induce B)⟩,
    fun h => .of_clique_cover hAB hK hsep h.1 h.2⟩

example : HPerfect (SimpleGraph.fromRel fun a b : Fin 4 => ¬ (a = 0 ∧ b = 3)
    ∧ ¬ (a = 3 ∧ b = 0)) := by
  let G := SimpleGraph.fromRel fun a b : Fin 4 => ¬ (a = 0 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 0)
  let A : Set (Fin 4) := {0, 1, 2}
  let B : Set (Fin 4) := {1, 2, 3}
  have ha : G.IsClique A := by simp [G, A, IsClique, Set.Pairwise]
  have hb : G.IsClique B := by simp [G, B, IsClique, Set.Pairwise]
  apply HPerfect.of_clique_cover (A := A) (B := B)
  · ext v
    fin_cases v <;> simp [A, B]
  · exact fun _ hu _ hv hne => ha hu.1 hv.1 hne
  · simp [A, B]
  · change HPerfect (G.induce A)
    rw [induce_eq_top.2 ha]
    exact hPerfect_top
  · change HPerfect (G.induce B)
    rw [induce_eq_top.2 hb]
    exact hPerfect_top

end ErdosSwarm.Erdos530HPerfect
