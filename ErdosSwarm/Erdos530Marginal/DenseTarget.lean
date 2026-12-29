import ErdosSwarm.Erdos530Marginal.DeletionTarget
import ErdosSwarm.Erdos530Marginal.DenseCore

/-!
# Erdős #530 P9fc: a leaf that matters has both disjoint Sidon sets and a dense core

This file joins two reductions of the deletion hypothesis in the conditional `1/√2` theorem:
`DeletionTarget.lean` (P9ey: only leaves with `K` disjoint independent Sidon sets of total size at
least `√(K/2) √M` matter) and `DenseCore.lean` (P9fb: vertices of small degree cost nothing).

* `limsup_le_of_deletion_sidon_dense`: for such leaves, deletions are needed only in sets `W` of
  more than `δ √K √M` live sites, each with more than about `K/2` neighbours in `W`.
* `limsup_le_of_deletion_sidon_edges`: so only such leaves whose degrees add up to more than
  `(δ/4) K √K √M` matter.

**Not Lean-checked:** the deletion hypothesis for the remaining leaves, which is open. No
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Disjoint Sidon sets and a dense core.** Suppose that for every small `δ > 0` there are
infinitely many `K` such that the following holds for every final leaf with `K` disjoint independent
Sidon sets of total size at least `√(K/2) m`. Every set `W` of more than `δ √K m` live sites, all
with `(deg + 1) b (2 - b) > 1 + δ` in `W` for `b = 1/K`, becomes `(b (2 - b), 1 + δ)`-clique-tight
after deleting `δ √K m` sites. Then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_sidon_dense
    (h : ∀ δ : ℚ, 0 < δ → δ < 1 / 2 → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          Real.sqrt (K / 2) * m M ≤ ∑ i, ((S i).card : ℝ)) →
        ∀ W ⊆ P.live, δ * Real.sqrt K * m M < W.card →
        (∀ v ∈ W, 1 + δ < (((W.filter (P.graph.Adj v)).card : ℚ) + 1) *
          ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))) →
        ∃ X ⊆ W, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (1 + δ)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_disjoint_sidon fun δ hδ hδ2 =>
    ((h δ hδ hδ2).and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP hS
  exact exists_deletion_of_dense hb (by linarith) P.live (hM C hC hcard P hP hS)

/-- **Only leaves with many edges matter.** In `limsup_le_of_deletion_disjoint_sidon` the deletion
hypothesis is needed only for leaves whose degrees add up to more than `(δ/4) K √K m`. The
hypothesis is open. -/
theorem limsup_le_of_deletion_sidon_edges
    (h : ∀ δ : ℚ, 0 < δ → δ < 1 / 2 → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          Real.sqrt (K / 2) * m M ≤ ∑ i, ((S i).card : ℝ)) →
        δ / 4 * (K * Real.sqrt K) * m M <
          ∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (1 + δ)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_sidon_dense fun δ hδ hδ2 =>
    ((h δ hδ hδ2).and_eventually (eventually_ge_atTop 4)).mono fun K ⟨hK, hK4⟩ A hA => ?_
  have hKq : (4 : ℚ) ≤ K := by exact_mod_cast hK4
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  have hinv : 1 / (K : ℚ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) :=
    mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP hS W hW hWc hD
  -- every site of `W` has more than `K/2 - 1 ≥ K/4` neighbours in the leaf
  have hdeg : ∀ v ∈ W, (K : ℝ) / 4 ≤ ((P.live.filter (P.graph.Adj v)).card : ℝ) := by
    intro v hv
    have h1 := hD v hv
    have h2 : ((W.filter (P.graph.Adj v)).card : ℚ) ≤ (P.live.filter (P.graph.Adj v)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hW)
    have h3 : (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) ≤ 2 / K := by
      have : 0 ≤ 1 / (K : ℚ) * (1 / K) := by positivity
      calc _ = 2 / (K : ℚ) - 1 / K * (1 / K) := by ring
        _ ≤ _ := by linarith
    have h4 : 1 < (((W.filter (P.graph.Adj v)).card : ℚ) + 1) * (2 / K) :=
      (by linarith : (1 : ℚ) < 1 + δ).trans (h1.trans_le (by gcongr))
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)] at h4
    have h5 : (K : ℚ) / 4 ≤ (P.live.filter (P.graph.Adj v)).card := by linarith
    have h6 := (Rat.cast_le (K := ℝ)).2 h5
    push_cast at h6
    exact h6
  obtain ⟨X, -, hXc, ht⟩ := hM C hC hcard P hP hS (by
    calc (δ : ℝ) / 4 * (K * Real.sqrt K) * m M = δ * Real.sqrt K * m M * (K / 4) := by ring
      _ < W.card * ((K : ℝ) / 4) := by gcongr
      _ = ∑ _v ∈ W, (K : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, ((P.live.filter (P.graph.Adj v)).card : ℝ) := sum_le_sum hdeg
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW fun _ _ _ => by positivity)
  refine ⟨W ∩ X, inter_subset_left, ?_, ht.of_embedding (SimpleGraph.induceHomOfLE _ ?_) hb⟩
  · exact le_trans (by exact_mod_cast card_le_card inter_subset_right) hXc
  · intro v hv
    obtain ⟨hv, hv'⟩ := mem_sdiff.1 (mem_coe.1 hv)
    exact mem_coe.2 (mem_sdiff.2 ⟨hW hv, fun hx => hv' (mem_inter.2 ⟨hv, hx⟩)⟩)

end ErdosSwarm.Erdos530Marginal
