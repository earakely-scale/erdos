import FormalConjectures.ErdosProblems.«629»
import ErdosSwarm.Erdos629NTwo

/-!
# Erdős Problem 629: `m(k) ≤ n(k) ≤ 2 m(k)` (Erdős–Rubin–Taylor)

Here `n k` is the least number of vertices of a bipartite graph that is not `k`-choosable, and
`m(k) = Hypergraph.minChromaticEdges k 3` is the least number of edges of a `k`-uniform
hypergraph with chromatic number `3`. We assume `k ≥ 2`.

* Critical families (`exists_subset_hasHypergraphChromaticNumber_three`). If no edge has fewer
  than two vertices, a minimal non-2-colourable subfamily has chromatic number exactly `3`:
  2-colour it without one edge `e` and give one vertex of `e` a third colour.
* `m(k) < ⊤` (`minChromaticEdges_ne_top`). All `k`-subsets of `{0, …, 2k-2}` are not
  2-colourable: some colour class has `k` points.
* `n(k) ≤ 2 m(k)` (`n_le_two_mul_card`). For a `k`-uniform family `E₀, …, E_{M-1}` without
  Property B, give `aᵢ` and `bᵢ` of `K_{M,M}` the list `Eᵢ`. In a list colouring, the colours
  used on the `a`-side meet every `Eᵢ` (at `aᵢ`) and miss a colour of every `Eᵢ` (at `bᵢ`):
  they 2-colour the family.
* `m(k) ≤ n(k)` (`minChromaticEdges_le_n`). If lists `L v` of size `k` on a bipartite graph
  have no list colouring, the family `{L v}` has no Property B: otherwise each vertex takes a
  colour of its list whose class is its side. It has at most `n k` members.
-/

open Finset SimpleGraph

namespace ErdosSwarm.Erdos629

open _root_.Erdos629

/- ### List colourings -/

/-- Choosability is monotone in the list size: shrink every list. -/
theorem isKChoosable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ} (h : G.IsKChoosable j)
    (hjk : j ≤ k) : G.IsKChoosable k := by
  intro L hL
  choose L' hL'sub hL'card using fun v =>
    Finset.exists_subset_card_eq (s := L v) (n := j) (by rw [hL v]; exact hjk)
  obtain ⟨C, hC⟩ := h L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

/-- A finite graph that is not `k`-choosable has list chromatic number `> k`. -/
theorem lt_listChromaticNumber_of_not_isKChoosable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (h : ¬ G.IsKChoosable k) : k < G.listChromaticNumber := by
  have hne : G.IsKChoosable (Fintype.card V) := isKChoosable_of_card_le G le_rfl
  unfold listChromaticNumber
  refine Nat.lt_of_succ_le (le_csInf ⟨_, hne⟩ fun j hj => ?_)
  by_contra! hlt
  exact h (isKChoosable_mono hj (by omega))

/-- A graph with list chromatic number `> k` is not `k`-choosable. -/
theorem not_isKChoosable_of_lt_listChromaticNumber {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : k < G.listChromaticNumber) : ¬ G.IsKChoosable k := fun hk =>
  absurd (Nat.sInf_le hk : G.listChromaticNumber ≤ k) (not_le.2 h)

/- ### Hypergraph colourings -/

section Hypergraph

variable {V : Type*}

theorem hypergraphColorable_mono {H : Finset (Finset V)} {j k : ℕ}
    (h : H.HypergraphColorable j) (hjk : j ≤ k) : H.HypergraphColorable k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => Fin.castLE hjk (c v), fun e he => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  exact ⟨x, hx, y, hy, fun h => hxy (Fin.castLE_injective hjk h)⟩

theorem hypergraphColorable_of_subset {H H' : Finset (Finset V)} (hH : H' ⊆ H) {k : ℕ}
    (h : H.HypergraphColorable k) : H'.HypergraphColorable k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun e he => hc e (hH he)⟩

/-- A non-2-colourable family whose edges have at least two vertices contains a subfamily of
chromatic number exactly `3` (any minimal non-2-colourable subfamily). -/
theorem exists_subset_hasHypergraphChromaticNumber_three (H : Finset (Finset V))
    (hcard : ∀ e ∈ H, 2 ≤ #e) (hH : ¬ H.HypergraphColorable 2) :
    ∃ H' ⊆ H, H'.HasHypergraphChromaticNumber 3 := by
  classical
  set S := H.powerset.filter fun F => ¬ F.HypergraphColorable 2 with hS
  have hSne : S.Nonempty := ⟨H, by simp [hS, hH]⟩
  obtain ⟨F, hFS, hFmin⟩ := S.exists_min_image card hSne
  simp only [hS, mem_filter, mem_powerset] at hFS hFmin
  obtain ⟨hFH, hFnc⟩ := hFS
  refine ⟨F, hFH, ?_, fun j hj hcol => hFnc (hypergraphColorable_mono hcol (by omega))⟩
  -- `F` is nonempty, since the empty family is 2-colourable
  obtain ⟨e, he⟩ : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hFnc ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
  -- `F.erase e` is 2-colourable by minimality
  obtain ⟨c, hc⟩ : (F.erase e).HypergraphColorable 2 := by
    by_contra hnc
    have := hFmin (F.erase e) ⟨(erase_subset e F).trans hFH, hnc⟩
    have := card_erase_lt_of_mem he
    omega
  obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by have := hcard e (hFH he); omega)
  refine ⟨fun x => if x = v then 2 else Fin.castLE (by norm_num) (c x), fun f hf => ?_⟩
  by_cases hvf : v ∈ f
  · obtain ⟨w, hw, hwv⟩ := exists_mem_ne (s := f) (by have := hcard f (hFH hf); omega) v
    refine ⟨v, hvf, w, hw, ?_⟩
    simp only [if_neg hwv]
    intro h
    have hw2 := (c w).isLt
    exact absurd (congrArg Fin.val h) (by simp [Fin.val_castLE]; omega)
  · have hfe : f ≠ e := fun h => hvf (h ▸ hv)
    obtain ⟨x, hx, y, hy, hxy⟩ := hc f (mem_erase.2 ⟨hfe, hf⟩)
    have hxv : x ≠ v := fun h => hvf (h ▸ hx)
    have hyv : y ≠ v := fun h => hvf (h ▸ hy)
    refine ⟨x, hx, y, hy, ?_⟩
    simp only [if_neg hxv, if_neg hyv]
    exact fun h => hxy (Fin.castLE_injective _ h)

end Hypergraph

/- ### Transport to `Fin N` and bounds on `m(k)` -/

/-- The trace of a set of naturals on `Fin N`. -/
def toFin (N : ℕ) (f : Finset ℕ) : Finset (Fin N) := univ.filter fun i => (i : ℕ) ∈ f

theorem map_toFin {N : ℕ} {f : Finset ℕ} (hf : ∀ x ∈ f, x < N) :
    (toFin N f).map Fin.valEmbedding = f := by
  ext x
  simp only [toFin, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, hf x hx⟩, hx, rfl⟩

theorem card_toFin {N : ℕ} {f : Finset ℕ} (hf : ∀ x ∈ f, x < N) : #(toFin N f) = #f := by
  rw [← card_map Fin.valEmbedding, map_toFin hf]

/-- A `k`-uniform family of finite sets of naturals with chromatic number `3` bounds `m(k)`. -/
theorem minChromaticEdges_le_card {k : ℕ} (H : Finset (Finset ℕ)) (hu : H.IsUniform k)
    (hχ : H.HasHypergraphChromaticNumber 3) : Hypergraph.minChromaticEdges k 3 ≤ #H := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ e ∈ H, ∀ x ∈ e, x < N :=
    ⟨(H.biUnion id).sup id + 1, fun e he x hx =>
      Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.2 ⟨e, he, hx⟩))⟩
  set H₀ : Finset (Finset (Fin N)) := H.image (toFin N) with hH₀
  have hinj : Set.InjOn (toFin N) H := fun e he e' he' h => by
    rw [← map_toFin (hN e he), ← map_toFin (hN e' he')]
    exact congrArg (Finset.map Fin.valEmbedding) h
  have hcard : #H₀ = #H := card_image_of_injOn hinj
  have hu₀ : H₀.IsUniform k := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    rw [card_toFin (hN f hf)]
    exact hu f hf
  have hχ₀ : H₀.HasHypergraphChromaticNumber 3 := by
    obtain ⟨⟨c, hc⟩, hlt⟩ := hχ
    refine ⟨⟨fun i => c i, fun e he => ?_⟩, fun j hj hcol => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc f hf
      exact ⟨⟨x, hN f hf x hx⟩, by simp [toFin, hx], ⟨y, hN f hf y hy⟩, by simp [toFin, hy], hxy⟩
    · obtain ⟨c, hc⟩ := hypergraphColorable_mono hcol (show j ≤ 2 by omega)
      refine hlt 2 (by norm_num) ⟨fun x => if h : x < N then c ⟨x, h⟩ else 0, fun f hf => ?_⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (toFin N f) (mem_image_of_mem _ hf)
      simp only [toFin, mem_filter, mem_univ, true_and] at hx hy
      refine ⟨x, hx, y, hy, ?_⟩
      simpa only [dif_pos x.isLt, dif_pos y.isLt] using hxy
  unfold Hypergraph.minChromaticEdges
  rw [← hcard]
  exact iInf_le_of_le N <| iInf_le_of_le H₀ <| iInf_le_of_le hu₀ <| iInf_le_of_le hχ₀ le_rfl

/-- The `k`-subsets of `{0, …, 2k-2}` are not 2-colourable: some colour class has `k` points. -/
theorem not_hypergraphColorable_two_powersetCard (k : ℕ) :
    ¬ ((range (2 * k - 1)).powersetCard k).HypergraphColorable 2 := by
  classical
  rintro ⟨c, hc⟩
  have hsum := card_filter_add_card_filter_not (s := range (2 * k - 1))
    (fun x => c x = 0)
  rw [card_range] at hsum
  have key : ∀ i : Fin 2, k ≤ #((range (2 * k - 1)).filter fun x => c x = i) → False := by
    intro i hi
    obtain ⟨t, ht, htk⟩ := exists_subset_card_eq hi
    have htH : t ∈ (range (2 * k - 1)).powersetCard k :=
      mem_powersetCard.2 ⟨ht.trans (filter_subset _ _), htk⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc t htH
    exact hxy (((mem_filter.1 (ht hx)).2).trans ((mem_filter.1 (ht hy)).2).symm)
  have hneg : ((range (2 * k - 1)).filter fun x => ¬ c x = 0) =
      (range (2 * k - 1)).filter fun x => c x = 1 := by
    refine filter_congr fun x _ => ?_
    have h01 : ∀ a : Fin 2, ¬ a = 0 ↔ a = 1 := by decide
    exact h01 (c x)
  rw [hneg] at hsum
  by_cases h0 : k ≤ #((range (2 * k - 1)).filter fun x => c x = 0)
  · exact key 0 h0
  · exact key 1 (by omega)

theorem isUniform_powersetCard (k : ℕ) : ((range (2 * k - 1)).powersetCard k).IsUniform k :=
  fun _ he => (mem_powersetCard.1 he).2

/-- `m(k)` is finite for `k ≥ 2`. -/
theorem minChromaticEdges_ne_top {k : ℕ} (hk : 2 ≤ k) : Hypergraph.minChromaticEdges k 3 ≠ ⊤ := by
  obtain ⟨H', hH'H, hχ⟩ := exists_subset_hasHypergraphChromaticNumber_three _
    (fun e he => (isUniform_powersetCard k e he).symm ▸ hk)
    (not_hypergraphColorable_two_powersetCard k)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (minChromaticEdges_le_card H' (fun e he => isUniform_powersetCard k e (hH'H he)) hχ)

/- ### `n(k) ≤ 2 m(k)` -/

/-- `K_{M,M}` on `Fin (M + M)`: the first `M` vertices against the last `M`. -/
def kmm (M : ℕ) : SimpleGraph (Fin (M + M)) where
  Adj a b := (a.val < M ∧ M ≤ b.val) ∨ (M ≤ a.val ∧ b.val < M)
  symm := ⟨fun a b h => by omega⟩
  loopless := ⟨fun a h => by omega⟩

theorem kmm_colorable (M : ℕ) : (kmm M).Colorable 2 :=
  ⟨Coloring.mk (fun a => if a.val < M then 0 else 1) fun {a b} hab heq => by
    simp only [kmm] at hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, show ¬ b.val < M by omega] at heq
    · simp [hb, show ¬ a.val < M by omega] at heq⟩

def kmmLeft (M : ℕ) (i : Fin M) : Fin (M + M) := ⟨i.val, by omega⟩

def kmmRight (M : ℕ) (i : Fin M) : Fin (M + M) := ⟨M + i.val, by omega⟩

theorem kmm_adj_left_right {M : ℕ} (i j : Fin M) : (kmm M).Adj (kmmLeft M i) (kmmRight M j) :=
  Or.inl ⟨i.isLt, Nat.le_add_right M j.val⟩

/-- The index in `Fin M` of a vertex of `K_{M,M}`. -/
def kmmIdx (M : ℕ) (a : Fin (M + M)) : Fin M :=
  if h : a.val < M then ⟨a.val, h⟩ else ⟨a.val - M, by omega⟩

/-- A `k`-uniform family without Property B and `M` edges gives a bipartite graph on `2M`
vertices that is not `k`-choosable. -/
theorem mem_of_not_hypergraphColorable {V : Type*} [DecidableEq V] (φ : V ↪ ℕ) {k : ℕ}
    (H : Finset (Finset V)) (hu : H.IsUniform k) (hnc : ¬ H.HypergraphColorable 2) :
    #H + #H ∈ {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧
      k < G.listChromaticNumber} := by
  classical
  set M := #H
  set E : Fin M → Finset V := fun i => (H.equivFin.symm i).1 with hE
  have hEH : ∀ i, E i ∈ H := fun i => (H.equivFin.symm i).2
  have hEsurj : ∀ e ∈ H, ∃ i, E i = e := fun e he =>
    ⟨H.equivFin ⟨e, he⟩, by simp [hE]⟩
  set L : Fin (M + M) → Finset ℕ := fun a => (E (kmmIdx M a)).map φ with hL
  have hLcard : ∀ a, #(L a) = k := fun a => by
    simp only [hL, card_map]
    exact hu _ (hEH _)
  have hnch : ¬ (kmm M).IsKChoosable k := by
    intro hch
    obtain ⟨C, hC⟩ := hch L hLcard
    let left := kmmLeft M
    let right := kmmRight M
    have hleft : ∀ i, kmmIdx M (left i) = i := fun i => by
      simp [kmmIdx, left, kmmLeft, i.isLt]
    have hright : ∀ i, kmmIdx M (right i) = i := fun i => by
      simp [kmmIdx, right, kmmRight]
    refine hnc ⟨fun x => if ∃ i : Fin M, C (left i) = φ x then 0 else 1, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := hEsurj e he
    have hl := hC (left i)
    have hr := hC (right i)
    simp only [hL, hleft, hright, mem_map] at hl hr
    obtain ⟨x, hx, hxC⟩ := hl
    obtain ⟨y, hy, hyC⟩ := hr
    refine ⟨x, hx, y, hy, ?_⟩
    have hy1 : ¬ ∃ j : Fin M, C (left j) = φ y := by
      rintro ⟨j, hj⟩
      have hadj : (kmm M).Adj (left j) (right i) := kmm_adj_left_right j i
      exact C.valid hadj (hj.trans hyC)
    dsimp only
    rw [if_pos ⟨i, hxC.symm⟩, if_neg hy1]
    decide
  exact ⟨kmm M, kmm_colorable M, lt_listChromaticNumber_of_not_isKChoosable hnch⟩

theorem n_le_two_mul_card {k N : ℕ} (H : Finset (Finset (Fin N))) (hu : H.IsUniform k)
    (hnc : ¬ H.HypergraphColorable 2) : n k ≤ 2 * #H := by
  have := Nat.sInf_le (mem_of_not_hypergraphColorable Fin.valEmbedding H hu hnc)
  change n k ≤ #H + #H at this
  omega

/-- `n(k) ≤ 2 m(k)` for `k ≥ 2`. -/
theorem n_le_two_mul_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  have hle : (((n k + 1) / 2 : ℕ) : ℕ∞) ≤ Hypergraph.minChromaticEdges k 3 := by
    unfold Hypergraph.minChromaticEdges
    refine le_iInf fun N => le_iInf fun H => le_iInf fun hu => le_iInf fun hχ => ?_
    have := n_le_two_mul_card H hu (hχ.2 2 (by norm_num))
    exact_mod_cast (show (n k + 1) / 2 ≤ #H by omega)
  have := ENat.toNat_le_toNat hle (minChromaticEdges_ne_top hk)
  rw [ENat.toNat_natCast] at this
  omega

/- ### `m(k) ≤ n(k)` -/

/-- `n(k)` is attained. -/
theorem n_mem (k : ℕ) : n k ∈ {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧
    k < G.listChromaticNumber} :=
  Nat.sInf_mem ⟨_, mem_of_not_hypergraphColorable (Function.Embedding.refl ℕ) _
    (isUniform_powersetCard k) (not_hypergraphColorable_two_powersetCard k)⟩

/-- `m(k) ≤ n(k)` for `k ≥ 2`: the lists of a bipartite graph that is not `k`-choosable form a
`k`-uniform family without Property B. -/
theorem minChromaticEdges_le_n {k : ℕ} (hk : 2 ≤ k) :
    Hypergraph.minChromaticEdges k 3 ≤ n k := by
  classical
  obtain ⟨G, hG, hlt⟩ := n_mem k
  have hnch := not_isKChoosable_of_lt_listChromaticNumber hlt
  obtain ⟨L, hL, hnoC⟩ : ∃ L : Fin (n k) → Finset ℕ, (∀ v, #(L v) = k) ∧
      ¬ ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
    by_contra! h
    exact hnch h
  set F : Finset (Finset ℕ) := univ.image L with hF
  have hu : F.IsUniform k := fun e he => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 he
    exact hL v
  have hnc : ¬ F.HypergraphColorable 2 := by
    rintro ⟨c, hc⟩
    obtain ⟨b⟩ := hG
    have hpick : ∀ v, ∃ z ∈ L v, c z = b v := fun v => by
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (L v) (mem_image_of_mem L (mem_univ v))
      have h3 : ∀ a a' d : Fin 2, a ≠ a' → a = d ∨ a' = d := by decide
      rcases h3 _ _ (b v) hxy with h | h
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, h⟩
    choose C hCL hCb using hpick
    exact hnoC ⟨Coloring.mk C fun {u v} huv heq => b.valid huv (by rw [← hCb u, ← hCb v, heq]),
      hCL⟩
  obtain ⟨F', hF'F, hχ⟩ := exists_subset_hasHypergraphChromaticNumber_three F
    (fun e he => (hu e he).symm ▸ hk) hnc
  calc Hypergraph.minChromaticEdges k 3 ≤ #F' :=
        minChromaticEdges_le_card F' (fun e he => hu e (hF'F he)) hχ
    _ ≤ n k := by
        have h1 := card_le_card hF'F
        have h2 : #F ≤ n k := card_image_le.trans (by simp)
        exact_mod_cast h1.trans h2

/-- **Erdős–Rubin–Taylor.** `m(k) ≤ n(k) ≤ 2 m(k)` for `k ≥ 2`. -/
theorem property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat :=
  ⟨ENat.toNat_le_of_le_natCast (minChromaticEdges_le_n hk), n_le_two_mul_minChromaticEdges hk⟩

/-- FC's `erdos_629.variants.property_b`. -/
theorem erdos_629_property_b : type_of% @_root_.Erdos629.erdos_629.variants.property_b :=
  property_b

end ErdosSwarm.Erdos629
