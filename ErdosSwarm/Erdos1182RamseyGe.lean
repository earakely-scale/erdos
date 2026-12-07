import ErdosSwarm.Erdos627RamseyThreshold
import FormalConjectures.ErdosProblems.«1182»

/-!
# Erdős Problem 1182: `R(K₃, G) ≥ 2n - 1` for every connected `G` on `n` vertices

FC's `Erdos1182.erdos_1182.variants.ramsey_ge` (textbook, Chvátal–Harary): for a connected
graph `G` on `Fin n`, `2n - 1 ≤ graphRamsey K₃ G`.

Proof. The Ramsey set `{N | ∀ C on Fin N, K₃ ⊑ C ∨ G ⊑ Cᶜ}` is nonempty: at `N = R(3, n)`
(finite by the accepted Erdős–Szekeres bound, `Erdos627.classicalRamsey_le_iff`) every `C` has a
triangle or an independent `n`-set, and `G ⊑ Kₙ`. For `m < 2n - 1`, split `Fin m` into
`{v < n - 1}` and `{v ≥ n - 1}`, both of size at most `n - 1`, and let `C` be the complete
bipartite graph between the two sides (`splitGraph`). `C` has no triangle, since two of three
vertices lie on the same side. `Cᶜ` is the disjoint union of two cliques. A copy of the
connected `G` in `Cᶜ` maps every edge inside one side, so all `n` vertices land injectively on
one side of size at most `n - 1`. Hence no `m < 2n - 1` is in the set.
-/

namespace ErdosSwarm.Erdos1182

open SimpleGraph

/-- The side of `v : Fin m` in the split at `a`: `true` for `v < a`. -/
def side {m : ℕ} (a : ℕ) (v : Fin m) : Bool := decide (v.val < a)

/-- The complete bipartite graph on `Fin m` between `{v < a}` and `{v ≥ a}`. -/
def splitGraph (m a : ℕ) : SimpleGraph (Fin m) where
  Adj u v := side a u ≠ side a v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem splitGraph_adj {m a : ℕ} {u v : Fin m} :
    (splitGraph m a).Adj u v ↔ side a u ≠ side a v := by
  rfl

/-- The split graph is triangle-free: two of any three vertices lie on the same side. -/
theorem not_top_three_isContained_splitGraph (m a : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ splitGraph m a := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  rw [splitGraph_adj] at h01 h02 h12
  revert h01 h02 h12
  cases side a (f.toHom 0) <;> cases side a (f.toHom 1) <;> cases side a (f.toHom 2) <;> simp

/-- A homomorphism into the complement of the split graph keeps each connected piece on one
side. -/
theorem side_eq_of_reachable {V : Type*} {G : SimpleGraph V} {m a : ℕ}
    (f : G →g (splitGraph m a)ᶜ) {x y : V} (h : G.Reachable x y) :
    side a (f x) = side a (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    have h := f.map_adj hadj
    rw [compl_adj, splitGraph_adj, not_not] at h
    exact h.2.trans ih

/-- If `m ≤ 2a`, each side of the split at `a` has at most `a` vertices. -/
theorem card_side_le {m a : ℕ} (hm : m ≤ 2 * a) (b : Bool) :
    (Finset.univ.filter fun v : Fin m => side a v = b).card ≤ a := by
  cases b
  · calc
      _ ≤ (Finset.range (m - a)).card := by
        refine Finset.card_le_card_of_injOn (fun v => v.val - a) ?_ ?_
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, side,
            decide_eq_false_iff_not, not_lt] at hv
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro v hv w hw hvw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, side,
            decide_eq_false_iff_not, not_lt] at hv hw
          simp only at hvw
          exact Fin.ext (by omega)
      _ ≤ a := by simp only [Finset.card_range]; omega
  · calc
      _ ≤ (Finset.range a).card := by
        refine Finset.card_le_card_of_injOn (fun v => v.val) ?_ ?_
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, side,
            decide_eq_true_eq] at hv
          simpa using hv
        · intro v _ w _ hvw
          exact Fin.ext hvw
      _ = a := Finset.card_range a

/-- The Ramsey set for `(K₃, G)` is nonempty: `R(3, n)` belongs to it. -/
theorem graphRamsey_set_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}.Nonempty := by
  refine ⟨classicalRamsey 3 n, fun C => ?_⟩
  rcases (Erdos627.classicalRamsey_le_iff 3 n _).1 le_rfl C with h | h
  · exact Or.inl ((not_cliqueFree_iff_top_isContained 3).1
      ((Erdos627.not_cliqueFree_iff_le_cliqueNum C 3).2 h))
  · right
    rw [← cliqueNum_compl] at h
    exact (IsContained.of_le le_top).trans ((not_cliqueFree_iff_top_isContained n).1
      ((Erdos627.not_cliqueFree_iff_le_cliqueNum Cᶜ n).2 h))

/-- No colouring of `Fin m` with `m < 2n - 1` is forced: the split graph at `n - 1` has no
triangle, and its complement contains no connected graph on `n` vertices. -/
theorem not_mem_of_lt {n m : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hm : m < 2 * n - 1) :
    ¬ ((⊤ : SimpleGraph (Fin 3)).IsContained (splitGraph m (n - 1)) ∨
      G.IsContained (splitGraph m (n - 1))ᶜ) := by
  rintro (h | h)
  · exact not_top_three_isContained_splitGraph m (n - 1) h
  obtain ⟨f⟩ := h
  obtain ⟨x₀⟩ := hG.nonempty
  have hn : 0 < n := x₀.pos
  have hcard := card_side_le (m := m) (a := n - 1) (by omega) (side (n - 1) (f.toHom x₀))
  have hle : (Finset.univ : Finset (Fin n)).card ≤
      (Finset.univ.filter fun v : Fin m => side (n - 1) v = side (n - 1) (f.toHom x₀)).card := by
    refine Finset.card_le_card_of_injOn f.toHom ?_ (fun x _ y _ hxy => f.injective hxy)
    intro x _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact side_eq_of_reachable f.toHom (hG.preconnected x x₀)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Erdős #1182, textbook variant.** For every connected graph `G` on `n` vertices,
`2n - 1 ≤ R(K₃, G)`. -/
theorem ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  refine le_csInf (graphRamsey_set_nonempty G) fun m hm => ?_
  by_contra! hlt
  exact not_mem_of_lt G hG hlt (hm _)

end ErdosSwarm.Erdos1182
