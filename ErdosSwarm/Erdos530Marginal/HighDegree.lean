import ErdosSwarm.Erdos530Marginal.BlockLeaf
import ErdosSwarm.Erdos530Marginal.SubsetDegree
import ErdosSwarm.Erdos530Marginal.TrianglePower

/-!
# Erdős #530 P9ge: large final leaves consist mostly of sites of high degree

`TriangleCount.lean` (P9fy) and `TrianglePower.lean` (P9ga) show that the conditional `1/√2` bound
needs deletions only for final leaves with many sites of degree above `C K`, or with many triangles.
Both files add that the bound would follow if every final leaf had few of each. This file shows that
the first half of that hypothesis already fails, whatever is assumed about triangles.

* `card_le_card_high_add`: eventually in `M`, for all `D`, every set `X` of live sites of a final leaf
  has at most `√(12 D + 5) m` sites outside those of degree above `D`, `m = √M`.
* `frequently_leaf_many_high`: for all `D` and `T` there is an `A` such that, for infinitely many `M`,
  a host of at most `A m` sites has a final leaf with more than `T m` sites of degree above `D`.
* `not_frequently_few_high`: so for no `K` do all final leaves have at most `η_K ε_K m / 2` sites of
  degree above `C_K K`.
* `not_frequently_few_triangles_power`: the hypothesis of `limsup_le_of_few_triangles_power` is false.

**Proof.** The sites of degree at most `D` induce a graph of average degree at most `D`, so
`card_le_of_degree_le` (P9gd) bounds their number. The block leaves of `frequently_leaf_blocks` (P9fa)
have about `√(K/2) m` live sites, for any `K`, which exceeds `(√(12 D + 5) + T) m` for large `K`.

The block leaves satisfy the deletion hypothesis, so they are no counterexample to it. The theorems
that ask for deletions only in leaves with many high degrees or triangles are unaffected. The deletion
hypothesis is still open, and no bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Few sites of low degree.** Eventually in `M`: for every `D`, all but at most `√(12 D + 5) m`
sites of a set `X` of live sites of a final leaf have more than `D` live neighbours. -/
theorem card_le_card_high_add :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ X ⊆ P.live, ∀ D : ℕ,
        (#X : ℝ) ≤ #(X.filter fun v => D < #(P.live.filter (P.graph.Adj v))) +
          Real.sqrt (12 * D + 5) * m M := by
  filter_upwards [card_le_of_degree_le] with M hM C hC P hP X hX D
  have hY : X.filter (fun v => ¬ D < #(P.live.filter (P.graph.Adj v))) ⊆ X := filter_subset _ _
  have h1 : degreeSum P.graph (X.filter fun v => ¬ D < #(P.live.filter (P.graph.Adj v))) ≤
      D * #(X.filter fun v => ¬ D < #(P.live.filter (P.graph.Adj v))) := by
    refine (sum_le_card_nsmul _ _ D fun v hv => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
    exact (card_le_card (filter_subset_filter _ (hY.trans hX))).trans (not_lt.1 (mem_filter.1 hv).2)
  have h2 := hM C hC P hP _ (hY.trans hX) D (Nat.cast_nonneg D) (by exact_mod_cast h1)
  have h3 := card_filter_add_card_filter_not (s := X)
    (fun v => D < #(P.live.filter (P.graph.Adj v)))
  have h4 : (#X : ℝ) = #(X.filter fun v => D < #(P.live.filter (P.graph.Adj v))) +
      #(X.filter fun v => ¬ D < #(P.live.filter (P.graph.Adj v))) := by exact_mod_cast h3.symm
  linarith

/-- **No bound `T m` on the sites of high degree.** For all `D` and `T` there is an `A` such that, for
infinitely many `M`, some host of at most `A m` sites has a final leaf with more than `T m` live sites
of degree above `D`. -/
theorem frequently_leaf_many_high (D : ℕ) (T : ℝ) : ∃ A : ℝ, 0 < A ∧ ∃ᶠ M : ℕ in atTop,
    ∃ C ⊆ host M, (C.card : ℝ) ≤ A * m M ∧
      ∃ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        T * m M < #(P.live.filter fun v => D < #(P.live.filter (P.graph.Adj v))) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (|T| + Real.sqrt (12 * D + 5) + 1) ^ 2)
  have hs := Real.sqrt_nonneg (12 * (D : ℝ) + 5)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have hK' : T + Real.sqrt (12 * D + 5) + 1 ≤ Real.sqrt (K / 2) := by
    refine le_trans (by linarith [le_abs_self T]) (Real.le_sqrt_of_sq_le
      (by linarith : (|T| + Real.sqrt (12 * D + 5) + 1) ^ 2 ≤ (K : ℝ) / 2))
  refine ⟨2 * K, by positivity, ?_⟩
  have hm : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ((frequently_leaf_blocks hK0 one_pos).and_eventually
    (card_le_card_high_add.and (hm.eventually_gt_atTop (K : ℝ)))).mono ?_
  rintro M ⟨⟨C, hC, hc, P, hP, -, ⟨S, hS, hdis, hsum⟩, -⟩, h1, h2⟩
  refine ⟨C, hC, hc, P, hP, ?_⟩
  have h3 : ∑ i, ((S i).card : ℝ) ≤ #P.live := by
    have := card_le_card (biUnion_subset.2 fun i (_ : i ∈ univ) => (hS i).1)
    rw [card_biUnion fun i _ j _ h => hdis h] at this
    exact_mod_cast this
  have h4 := h1 C hC P hP P.live Subset.rfl D
  have h5 := mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg M : 0 ≤ m M)
  linarith

/-- **Few high degrees in every final leaf is false** for all `C₀`, `ε` and `η`: it fails for every
`K`, with no condition on triangles. -/
theorem not_frequently_few_high (C₀ : ℕ → ℕ) (ε : ℕ → ℝ) (η : ℕ → ℚ) :
    ¬ ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ K * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) := fun h => by
  obtain ⟨K, hK⟩ := h.exists
  obtain ⟨A, hA, hf⟩ := frequently_leaf_many_high (C₀ K * K) (η K * ε K / 2)
  obtain ⟨M, ⟨C, hC, hc, P, hP, h1⟩, h2⟩ := (hf.and_eventually (hK A hA)).exists
  linarith [h2 C hC hc P hP]

/-- **The hypothesis of `limsup_le_of_few_triangles_power` is false** for all `C₀`, `ε` and `η`. -/
theorem not_frequently_few_triangles_power (C₀ : ℕ) (ε : ℕ → ℝ) (η : ℕ → ℚ) :
    ¬ ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤
          (K : ℝ) * ⌊(K : ℝ) ^ (1 / (8 * (16 * C₀ + 1)) : ℝ)⌋₊ * (η K * (ε K * m M)) := fun h =>
  not_frequently_few_high (fun _ => C₀) ε η (h.mono fun _ hK A hA => (hK A hA).mono
    fun _ hM C hC hc P hP => (hM C hC hc P hP).1)

end ErdosSwarm.Erdos530Marginal
