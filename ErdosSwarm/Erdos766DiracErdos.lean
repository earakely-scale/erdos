import Mathlib
import FormalConjectures.ErdosProblems.«766»

/-!
# Erdős #766: the Dirac–Erdős bound `f(n; k, ⌊k²/4⌋ + 1) ≤ ⌊n²/4⌋ + 1`

FC `Erdos766.erdos_766.variants.dirac_erdos`: for `3 ≤ k ≤ n`, every graph on `n` vertices with
`⌊n²/4⌋ + 1` edges contains some graph on `k` vertices with `⌊k²/4⌋ + 1` edges.

We prove the stronger statement `exists_copy`: for `k ≥ 3`, every graph on `s ≥ k` vertices
with more than `⌊s²/4⌋` edges contains a graph on `Fin k` with exactly `⌊k²/4⌋ + 1` edges.
The proof is by induction on `s`:

* `s = k`: transport the graph to `Fin k` and keep `⌊k²/4⌋ + 1` of its edges
  (`exists_le_ncard_eq`).
* `s + 1 > k`: by the degree sum some vertex `v` has `(s + 1) · deg v ≤ 2e`. Deleting `v` leaves
  `s` vertices and `e − deg v > ⌊s²/4⌋` edges (`arith`, which needs `s ≥ 3`), and the graph on
  `{v}ᶜ` is contained in the original one.
-/

namespace ErdosSwarm.Erdos766DiracErdos

open Finset SimpleGraph

/-- The counting step: deleting a vertex of degree `d` with `(s + 1) d ≤ 2e` from a graph on
`s + 1 ≥ 4` vertices with more than `⌊(s + 1)²/4⌋` edges leaves more than `⌊s²/4⌋` edges. -/
theorem arith {s e d : ℕ} (hs : 3 ≤ s) (hd : (s + 1) * d ≤ 2 * e) (he : (s + 1) ^ 2 / 4 < e) :
    s ^ 2 / 4 < e - d := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s
  · have h1 : (2 * m) ^ 2 / 4 = m ^ 2 := by
      rw [show (2 * m) ^ 2 = m ^ 2 * 4 by ring, Nat.mul_div_cancel _ (by norm_num)]
    have h2 : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
      rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
      simp
    rw [h1]
    rw [h2] at he
    have hm : 2 ≤ m := by omega
    suffices m ^ 2 + d < e by omega
    by_contra hc
    rw [not_lt] at hc
    have hd1 : m + 1 ≤ d := by omega
    nlinarith
  · have h1 : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
      rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
      simp
    have h2 : (2 * m + 1 + 1) ^ 2 / 4 = (m + 1) ^ 2 := by
      rw [show (2 * m + 1 + 1) ^ 2 = (m + 1) ^ 2 * 4 by ring, Nat.mul_div_cancel _ (by norm_num)]
    rw [h1]
    rw [h2] at he
    have hm : 1 ≤ m := by omega
    suffices m ^ 2 + m + d < e by omega
    by_contra hc
    rw [not_lt] at hc
    have hd1 : m + 2 ≤ d := by nlinarith
    nlinarith

/-- A finite graph with at least `l` edges has a subgraph with exactly `l` edges. -/
theorem exists_le_ncard_eq {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {l : ℕ} (hl : l ≤ #G.edgeFinset) :
    ∃ H : SimpleGraph W, H ≤ G ∧ H.edgeSet.ncard = l := by
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hl
  have hts : (t : Set (Sym2 W)) ⊆ G.edgeSet := by
    simpa [← coe_edgeFinset] using ht
  refine ⟨fromEdgeSet t, ?_, ?_⟩
  · simpa [fromEdgeSet_edgeSet] using fromEdgeSet_mono hts
  · have : (fromEdgeSet (t : Set (Sym2 W))).edgeSet = t := by
      rw [edgeSet_fromEdgeSet]
      refine sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hd ↦ ?_)
      exact G.not_isDiag_of_mem_edgeSet (hts hx) hd
    rw [this, Set.ncard_coe_finset, htc]

/-- For `k ≥ 3`, every graph on `s ≥ k` vertices with more than `⌊s²/4⌋` edges contains a graph on
`Fin k` with exactly `⌊k²/4⌋ + 1` edges. -/
theorem exists_copy {k : ℕ} (hk : 3 ≤ k) {s : ℕ} (hks : k ≤ s) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = s → s ^ 2 / 4 < #G.edgeFinset →
        ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = k ^ 2 / 4 + 1 ∧ H ⊑ G := by
  induction s, hks using Nat.le_induction with
  | base =>
    intro V _ _ G _ hV hG
    classical
    let e : V ≃ Fin k := Fintype.equivFinOfCardEq hV
    let G' : SimpleGraph (Fin k) := G.map e.toEmbedding
    have hG' : #G'.edgeFinset = #G.edgeFinset := (Iso.map e G).card_edgeFinset_eq.symm
    obtain ⟨H, hH, hHc⟩ := exists_le_ncard_eq G' (l := k ^ 2 / 4 + 1) (by omega)
    exact ⟨H, hHc, (IsContained.of_le hH).trans (Iso.map e G).symm.isContained⟩
  | succ s hks ih =>
    intro V _ _ G _ hV hG
    classical
    have hne : (univ : Finset V).Nonempty := by
      rw [univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
    obtain ⟨v, -, hv⟩ := exists_le_of_sum_le hne
      (f := fun w ↦ (s + 1) * G.degree w) (g := fun _ ↦ 2 * #G.edgeFinset) (by
        rw [← mul_sum, sum_degrees_eq_twice_card_edges, sum_const, card_univ, hV, smul_eq_mul])
    have hcard : Fintype.card ↥({v}ᶜ : Set V) = s := by
      rw [Fintype.card_compl_set, hV]; simp
    have hedges : s ^ 2 / 4 < #(G.induce ({v}ᶜ : Set V)).edgeFinset := by
      rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
      exact arith (by omega) hv hG
    obtain ⟨H, hHc, hH⟩ := ih (G.induce ({v}ᶜ : Set V)) hcard hedges
    exact ⟨H, hHc, hH.trans (Copy.induce G _).isContained⟩

/-- Erdős #766, FC's `erdos_766.variants.dirac_erdos`: for `3 ≤ k ≤ n`,
`f(n; k, ⌊k²/4⌋ + 1) ≤ ⌊n²/4⌋ + 1`. -/
theorem dirac_erdos : type_of% @_root_.Erdos766.erdos_766.variants.dirac_erdos := by
  intro n k hk hkn
  refine Erdos766.forcingNumber_le fun G hG ↦ ?_
  classical
  refine exists_copy hk hkn G (Fintype.card_fin n) ?_
  rw [← Set.ncard_coe_finset, coe_edgeFinset, hG]
  omega

end ErdosSwarm.Erdos766DiracErdos
