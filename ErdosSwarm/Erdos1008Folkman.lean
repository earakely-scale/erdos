import FormalConjectures.ErdosProblems.«1008»

/-!
# Erdős #1008: Folkman's counterexample `K_{n,n²}`

This proves FC `Erdos1008.erdos_1008.variants.folkman`. The graph `K_{n,n²}` has `n³` edges, and
every subgraph with more than `n² + C(n,2)` edges contains a `C₄`.

Let `H ≤ K_{α,β}` contain no `C₄`, and for `b : β` let `N(b) ⊆ α` be its neighbourhood in `H`.
Two vertices `a₁ ≠ a₂` lying together in `N(b₁)` and `N(b₂)` with `b₁ ≠ b₂` would give the
4-cycle `a₁ b₁ a₂ b₂`. So the families of 2-subsets of the sets `N(b)` are pairwise disjoint,
and `∑_b C(|N(b)|, 2) ≤ C(|α|, 2)`. Every edge of `H` is `{a, b}` with `a ∈ N(b)`, so
`e(H) ≤ ∑_b |N(b)|`. Since `d ≤ 1 + C(d, 2)` for every `d`, we get
`e(H) ≤ |β| + C(|α|, 2)`.

FC `Erdos1008.erdos_1008.variants.three_quarters` follows: `K_{n,n²}` has `m = n³` edges, but
its `C₄`-free subgraphs have at most `2n² = o(m^{3/4})` edges.
-/

namespace ErdosSwarm.Erdos1008

open SimpleGraph Finset

variable {α β : Type*}

/-- `K_{α,β}` has `|α|·|β|` edges. -/
theorem ncard_edgeSet_completeBipartiteGraph [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).edgeSet.ncard = Fintype.card α * Fintype.card β := by
  rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, ← Nat.cast_mul, ENat.toNat_natCast]

/-- Two left vertices with two common right neighbours span a `C₄`. -/
theorem cycleGraph_four_isContained {H : SimpleGraph (α ⊕ β)} {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h11 : H.Adj (.inl a₁) (.inr b₁))
    (h12 : H.Adj (.inl a₁) (.inr b₂)) (h21 : H.Adj (.inl a₂) (.inr b₁))
    (h22 : H.Adj (.inl a₂) (.inr b₂)) : cycleGraph 4 ⊑ H := by
  let f : Fin 4 → α ⊕ β := ![.inl a₁, .inr b₁, .inl a₂, .inr b₂]
  refine ⟨⟨⟨f, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
  · rw [cycleGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp only [f, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
         first
          | exact h11 | exact h12 | exact h21 | exact h22
          | exact h11.symm | exact h12.symm | exact h21.symm | exact h22.symm)
  · fin_cases i <;> fin_cases j <;> simp_all [f]

/-- The neighbourhood of a right vertex `b` among the left vertices. -/
def leftNbhd [Fintype α] (H : SimpleGraph (α ⊕ β)) [DecidableRel H.Adj] (b : β) : Finset α :=
  univ.filter fun a => H.Adj (.inl a) (.inr b)

/-- Without a `C₄`, the 2-subsets of the neighbourhoods `N(b)` are pairwise disjoint. -/
theorem sum_choose_two_le [Fintype α] [Fintype β] [DecidableEq α] (H : SimpleGraph (α ⊕ β))
    [DecidableRel H.Adj] (hfree : ¬ cycleGraph 4 ⊑ H) :
    ∑ b, (leftNbhd H b).card.choose 2 ≤ (Fintype.card α).choose 2 := by
  have hdisj : ((univ : Finset β) : Set β).PairwiseDisjoint
      fun b => (leftNbhd H b).powersetCard 2 := by
    intro b₁ _ b₂ _ hb
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs1 hs2
    rw [mem_powersetCard] at hs1 hs2
    obtain ⟨a₁, a₂, ha, rfl⟩ := card_eq_two.mp hs1.2
    have m11 := hs1.1 (mem_insert_self a₁ {a₂})
    have m21 := hs1.1 (mem_insert_of_mem (mem_singleton_self a₂))
    have m12 := hs2.1 (mem_insert_self a₁ {a₂})
    have m22 := hs2.1 (mem_insert_of_mem (mem_singleton_self a₂))
    simp only [leftNbhd, mem_filter, mem_univ, true_and] at m11 m21 m12 m22
    exact hfree (cycleGraph_four_isContained ha hb m11 m12 m21 m22)
  calc ∑ b, (leftNbhd H b).card.choose 2 = ∑ b, ((leftNbhd H b).powersetCard 2).card := by
        simp [card_powersetCard]
    _ = (univ.biUnion fun b => (leftNbhd H b).powersetCard 2).card := (card_biUnion hdisj).symm
    _ ≤ ((univ : Finset α).powersetCard 2).card :=
        card_le_card (biUnion_subset.mpr fun b _ => powersetCard_mono (subset_univ _))
    _ = (Fintype.card α).choose 2 := by simp [card_powersetCard]

/-- Every edge of a subgraph of `K_{α,β}` is counted by a right endpoint. -/
theorem ncard_edgeSet_le_sum [Fintype α] [Fintype β] (H : SimpleGraph (α ⊕ β))
    [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph α β) :
    H.edgeSet.ncard ≤ ∑ b, (leftNbhd H b).card := by
  classical
  set S : Finset (α × β) := univ.filter fun p => H.Adj (.inl p.1) (.inr p.2) with hS
  have hsub : H.edgeSet ⊆ ((S.image fun p => s(Sum.inl p.1, Sum.inr p.2) : Finset _) : Set _) := by
    intro e he
    have he' := edgeSet_mono hH he
    rw [edgeSet_completeBipartiteGraph] at he'
    obtain ⟨⟨a, b⟩, rfl⟩ := he'
    rw [coe_image]
    exact ⟨(a, b), by simpa [S] using he, rfl⟩
  calc H.edgeSet.ncard ≤ ((S.image fun p => s(Sum.inl p.1, Sum.inr p.2) : Finset _) :
          Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S.image fun p => s(Sum.inl p.1, Sum.inr p.2)).card := Set.ncard_coe_finset _
    _ ≤ S.card := card_image_le
    _ = ∑ b, (leftNbhd H b).card := by
        rw [hS, card_filter, ← univ_product_univ, sum_product_right]
        refine sum_congr rfl fun b _ => ?_
        rw [leftNbhd, card_filter]

theorem le_one_add_choose_two (d : ℕ) : d ≤ 1 + d.choose 2 := by
  cases d with
  | zero => simp
  | succ d => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

/-- A `C₄`-free subgraph of `K_{α,β}` has at most `|β| + C(|α|, 2)` edges. -/
theorem ncard_edgeSet_le_of_not_isContained [Fintype α] [Fintype β] (H : SimpleGraph (α ⊕ β))
    (hH : H ≤ completeBipartiteGraph α β) (hfree : ¬ cycleGraph 4 ⊑ H) :
    H.edgeSet.ncard ≤ Fintype.card β + (Fintype.card α).choose 2 := by
  classical
  calc H.edgeSet.ncard ≤ ∑ b, (leftNbhd H b).card := ncard_edgeSet_le_sum H hH
    _ ≤ ∑ b : β, (1 + (leftNbhd H b).card.choose 2) :=
        sum_le_sum fun b _ => le_one_add_choose_two _
    _ = Fintype.card β + ∑ b, (leftNbhd H b).card.choose 2 := by
        rw [sum_add_distrib]; simp
    _ ≤ Fintype.card β + (Fintype.card α).choose 2 := by
        have := sum_choose_two_le H hfree; omega

/-- FC `Erdos1008.erdos_1008.variants.folkman`. -/
theorem folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  refine ⟨?_, fun H hH hlt => ?_⟩
  · rw [ncard_edgeSet_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]
    ring
  · by_contra hfree
    have := ncard_edgeSet_le_of_not_isContained H hH hfree
    simp only [Fintype.card_fin] at this
    omega

/-- FC `Erdos1008.erdos_1008.variants.three_quarters`: the exponent `3/4` fails. Apply the
hypothesis to `K_{n,n²}` with `n > (2/c)⁴`. A `C₄`-free subgraph has at most
`n² + C(n,2) ≤ 2n²` edges, while `c·(n³)^{3/4} = c·n²·n^{1/4} > 2n²`. -/
theorem three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  rintro ⟨c, hc, h⟩
  set n : ℕ := ⌈(2 / c) ^ 4⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hnc : (2 / c) ^ 4 < (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil ((2 / c) ^ 4)]
  obtain ⟨H, hH, hfree, hle⟩ :=
    h (Fin n ⊕ Fin (n ^ 2)) (completeBipartiteGraph (Fin n) (Fin (n ^ 2)))
  have hub := ncard_edgeSet_le_of_not_isContained H hH hfree
  simp only [Fintype.card_fin] at hub
  have hub' : (H.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have := Nat.choose_le_pow n 2
    exact_mod_cast (show H.edgeSet.ncard ≤ 2 * n ^ 2 by omega)
  rw [(folkman n).1] at hle
  have hpow : ((n ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      show ((3 : ℕ) : ℝ) * (3 / 4) = 2 + 1 / 4 by norm_num, Real.rpow_add hn0, Real.rpow_two]
  rw [hpow] at hle
  have hq : 2 / c < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : ((2 / c) ^ 4) ^ (1 / 4 : ℝ) = 2 / c := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc 2 / c = ((2 / c) ^ 4) ^ (1 / 4 : ℝ) := h2.symm
      _ < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by positivity) hnc (by norm_num)
  have hupper : c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h3 : (n : ℝ) ^ 2 * (c * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ 2 * 2 := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hlower : 2 < c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc (2 : ℝ) = c * (2 / c) := by field_simp
      _ < c * (n : ℝ) ^ (1 / 4 : ℝ) := mul_lt_mul_of_pos_left hq hc
  linarith

end ErdosSwarm.Erdos1008
