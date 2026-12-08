import ErdosSwarm

/-!
# Checks for the main `m^{2/3}` bound in Erdős #1008

The Results entry has the pinned FC type. The integer core, the integer `k/2` form and the
`c = 1/8` form are restated. `⊥` has no edges, and `K₄` is not `C₄`-free but still has a
`C₄`-free subgraph with an edge.
-/

open SimpleGraph Finset ErdosSwarm.Erdos1008.Main

example : type_of% @_root_.Erdos1008.erdos_1008 := ErdosSwarm.Results.erdos_1008

example : ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      c * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
  ErdosSwarm.Results.erdos_1008

/-- The combinatorial core: `k ≤ e(H) + t` and `t·C(m,4) ≤ (2m)²·C(k,4)`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ #G.edgeFinset) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ∃ t : ℕ, k ≤ H.edgeSet.ncard + t ∧
      t * (#G.edgeFinset).choose 4 ≤ (2 * #G.edgeFinset) ^ 2 * k.choose 4 ∧ (k < 4 → t = 0) :=
  exists_free_add_deleted G hk

/-- Labelled four-cycles number at most `(2m)²`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(quads G.edgeFinset) ≤ (2 * #G.edgeFinset) ^ 2 :=
  card_quads_le G

/-- Integer form. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ∃ k : ℕ, 1 ≤ k ∧
      (#G.edgeFinset) ^ 2 < 8 * (k + 1) ^ 3 ∧ k ≤ 2 * H.edgeSet.ncard :=
  exists_free_two_mul_ge G hm

/-- `c = 1/8`, for any universe. -/
example {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      (1 / 8 : ℝ) * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
  exists_free_rpow_le G

/-- The numeric step: `C(k,4)·m⁴ ≤ C(m,4)·k⁴`, and `8k³ ≤ m²` forces `2t ≤ k`. -/
example : (6 : ℕ).choose 4 * 9 ^ 4 ≤ (9 : ℕ).choose 4 * 6 ^ 4 := choose_four_mul_pow_le (by norm_num)
example {t : ℕ} (ht : t * (23 : ℕ).choose 4 ≤ (2 * 23) ^ 2 * (4 : ℕ).choose 4) : 2 * t ≤ 4 :=
  two_mul_le_of_mul_choose_le le_rfl (by norm_num) (by norm_num) ht

/-- `⊥` has no edges, so the bound reads `0 ≤ e(H)`. -/
example : ∃ H ≤ (⊥ : SimpleGraph (Fin 3)), (cycleGraph 4).Free H ∧ H.edgeSet.ncard = 0 := by
  obtain ⟨H, hH, hfree, -⟩ := exists_free_rpow_le (⊥ : SimpleGraph (Fin 3))
  obtain rfl := le_bot_iff.mp hH
  exact ⟨⊥, le_rfl, hfree, by simp⟩

/-- `K₄` contains a `C₄`. -/
example : ¬ (cycleGraph 4).Free (⊤ : SimpleGraph (Fin 4)) :=
  fun h => h ⟨Copy.ofLE _ _ le_top⟩

/-- `K₄` has six edges and a `C₄`-free subgraph with at least one edge, from `c = 1/8`. -/
example : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 ∧
    ∃ H ≤ (⊤ : SimpleGraph (Fin 4)), (cycleGraph 4).Free H ∧ 1 ≤ H.edgeSet.ncard := by
  classical
  have hsix : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  refine ⟨hsix, ?_⟩
  obtain ⟨H, hH, hfree, hle⟩ := exists_free_rpow_le (⊤ : SimpleGraph (Fin 4))
  refine ⟨H, hH, hfree, ?_⟩
  rw [hsix] at hle
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * ((6 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := hpos.trans_le hle
  exact_mod_cast this

#print axioms ErdosSwarm.Erdos1008.Main.exists_free_add_deleted
#print axioms ErdosSwarm.Erdos1008.Main.exists_free_rpow_le
#print axioms ErdosSwarm.Erdos1008.Main.erdos_1008
#print axioms ErdosSwarm.Results.erdos_1008
