import FormalConjectures.ErdosProblems.«944»

/-!
# A criterion for `IsErdos944 (m + 1) 1` (Erdős #944)

Formal Conjectures defines `Erdos944.SimpleGraph.IsErdos944 G k r` as: `G` is `k`-critical
(chromatic number `k`, and deleting any vertex lowers it), and every set of edges whose deletion
lowers the chromatic number has more than `r` elements.

`isErdos944_one_of_indep` is the graph-free step behind the circulant constructions for Dirac's
conjecture (the `r = 1` variants of Erdős #944). For a finite graph on `q * m + 1` vertices:

* if deleting any one edge `e` leaves every independent set of size at most `q`, then `G − e`
  (and `G`, taking `e` to be a diagonal `s(v, v)`, which is not an edge) is not `m`-colourable,
  because `m` colour classes of size at most `q` cover at most `q * m` vertices;
* if every vertex-deleted graph `G.induce {v}ᶜ` is `m`-colourable, then giving `v` one extra colour
  shows `χ(G) ≤ m + 1`, so `χ(G) = m + 1`, and the FC vertex deletion
  `((⊤ : G.Subgraph).deleteVerts {v}).coe` maps into `G.induce {v}ᶜ`, so its chromatic number is at
  most `m`;
* an edge set of `ncard ≤ 1` is `∅` or a singleton `{e}` (`Sym2 V` is finite), and neither lowers
  the chromatic number.

So `G.IsErdos944 (m + 1) 1`. It applies to the Lattanzio grid-complement graphs
(`q = 4`, `m = a * b`) and to the circulant `C₁₇(1, 3, 4, 5)` (`q = m = 4`).
-/

open Erdos944

namespace ErdosSwarm.Erdos944

open SimpleGraph

universe u

variable {V : Type u}

/-- Colour classes of an `m`-colouring are independent; if every independent finset has at most
`q` vertices and there are more than `q * m` vertices, there is no `m`-colouring. -/
theorem not_colorable_of_indep_le [Fintype V] (H : SimpleGraph V) {q m : ℕ}
    (hα : ∀ s : Finset V, H.IsIndepSet (s : Set V) → s.card ≤ q)
    (hcard : q * m < Fintype.card V) : ¬ H.Colorable m := by
  classical
  rintro ⟨c⟩
  have hsum : Fintype.card V = ∑ i : Fin m, (Finset.univ.filter (fun v => c v = i)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (c v))
  have hclass : ∀ i : Fin m, (Finset.univ.filter (fun v => c v = i)).card ≤ q := by
    intro i
    apply hα
    intro x hx y hy _ hadj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact c.valid hadj (hx.trans hy.symm)
  have hle : Fintype.card V ≤ ∑ _i : Fin m, q := hsum ▸ Finset.sum_le_sum (fun i _ => hclass i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  rw [Nat.mul_comm] at hle
  omega

/-- An `m`-colouring of `G` minus `v` extends to an `(m + 1)`-colouring of `G`: `v` gets the new
colour `Fin.last m`. -/
theorem colorable_succ_of_induce_compl (G : SimpleGraph V) (v : V) {m : ℕ}
    (h : (G.induce ({v}ᶜ : Set V)).Colorable m) : G.Colorable (m + 1) := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨Coloring.mk
    (fun w => if hw : w = v then Fin.last m else Fin.castSucc (c ⟨w, hw⟩)) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact (G.irrefl hxy).elim
  · simp only [hx, hy, dite_true, dite_false]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hx, hy, dite_true, dite_false]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hx, hy, dite_false]
    intro heq
    exact c.valid (by simpa using hxy) (Fin.castSucc_injective _ heq)

/-- The FC vertex deletion `((⊤ : G.Subgraph).deleteVerts {v}).coe` maps into `G.induce {v}ᶜ`. -/
def deleteVertsHom (G : SimpleGraph V) (v : V) :
    ((⊤ : G.Subgraph).deleteVerts {v}).coe →g G.induce ({v}ᶜ : Set V) where
  toFun w := ⟨w.1, by simpa using w.2⟩
  map_rel' {a b} h := by
    simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj] at h
    simpa using h.2.2.2.2

/-- For finite `V`, `G` is `IsErdos944 (m + 1) 1` when `|V| = q * m + 1`, deleting any single
edge (or nothing: take `e` diagonal) leaves independent sets of size at most `q`, and every
vertex-deleted graph is `m`-colourable. -/
theorem isErdos944_one_of_indep {V : Type u} [Fintype V] (G : SimpleGraph V) (q m : ℕ)
    (hcard : Fintype.card V = q * m + 1)
    (hindep : ∀ (e : Sym2 V) (s : Finset V), (G.deleteEdges {e}).IsIndepSet s → s.card ≤ q)
    (hcol : ∀ v : V, (G.induce {v}ᶜ).Colorable m) :
    G.IsErdos944 (m + 1) 1 := by
  have hlt : q * m < Fintype.card V := by omega
  -- deleting any single edge leaves a graph that is not `m`-colourable
  have hdel : ∀ e : Sym2 V, ¬ (G.deleteEdges {e}).Colorable m := fun e =>
    not_colorable_of_indep_le _ (hindep e) hlt
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hG : ¬ G.Colorable m := fun h =>
    hdel s(v₀, v₀) (h.mono_left (G.deleteEdges_le _))
  have hχ : G.chromaticNumber = (m + 1 : ℕ) := by
    rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨colorable_succ_of_induce_compl G v₀ (hcol v₀), hG⟩
  refine ⟨⟨hχ, fun v => ?_⟩, fun edges hcrit => ?_⟩
  · -- every vertex is critical
    show ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber
      < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr Subgraph.topIso, hχ]
    calc ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (m : ℕ∞) :=
          ((hcol v).of_hom (deleteVertsHom G v)).chromaticNumber_le
      _ < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
  · -- no edge set of size at most one is critical
    by_contra hsmall
    rw [not_lt] at hsmall
    have hfin : edges.Finite := Set.toFinite edges
    rcases (Set.ncard_le_one_iff_eq hfin).mp hsmall with rfl | ⟨e, rfl⟩
    · simp [IsCriticalEdges] at hcrit
    · have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (G.deleteEdges {e}).chromaticNumber := by
        rw [le_chromaticNumber_iff_not_colorable (Nat.succ_ne_zero m)]
        exact hdel e
      exact absurd hcrit (not_lt.mpr (hχ ▸ hge))

end ErdosSwarm.Erdos944
