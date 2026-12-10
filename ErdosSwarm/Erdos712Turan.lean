import ErdosSwarm.Erdos712Limit
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Erdős Problem 712: the graph case (Turán)

FC's `Erdos712.erdos_712.variants.graph_case` and `graph_case_div_sq`: for `2 ≤ k`,
`ex_2(n, K_k) / C(n, 2) → 1 - 1/(k - 1)` and `ex_2(n, K_k) / n² → (1 - 1/(k - 1)) / 2`.

A `2`-uniform family `H` on `Fin n` is the edge set of the simple graph `graphOf H`
(`u ~ v ↔ u ≠ v ∧ {u, v} ∈ H`), and a copy of the complete `2`-graph on `k` vertices is a
`k`-clique. `Sym2.toFinset` sends the edges of a simple graph injectively to `2`-sets. So Mathlib's
Turán theorem (`CliqueFree.card_edgeFinset_le`, `turanGraph_cliqueFree`) gives the exact value
`cliqueExtremalNumber n 2 k = #(turanGraph n (k - 1)).edgeFinset` (`cliqueExtremalNumber_two_eq`).
With `r = k - 1`, the closed form `card_edgeFinset_turanGraph` gives
`(n² - r²)(r - 1) ≤ 2r·T + 2r` and Mathlib's `2r·T ≤ (r - 1)n²`, so `T / n² → (r - 1)/(2r)` by
squeezing, and `C(n, 2) / n² → 1/2` gives the `C(n, 2)` normalisation.
-/

namespace ErdosSwarm.Erdos712

open Finset Filter Topology SimpleGraph

/-- The simple graph whose edges are the `2`-sets of `H`. -/
def graphOf {n : ℕ} (H : Finset (Finset (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ({u, v} : Finset (Fin n)) ∈ H

lemma graphOf_adj {n : ℕ} {H : Finset (Finset (Fin n))} {u v : Fin n} :
    (graphOf H).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H := by
  rw [graphOf, fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, by rwa [pair_comm]⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

lemma sym2_toFinset_injective {n : ℕ} :
    Function.Injective (Sym2.toFinset : Sym2 (Fin n) → Finset (Fin n)) := by
  intro z w h
  ext x
  rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]

/-- If `H` has no complete `2`-graph on `k` vertices, `graphOf H` is `K_k`-free. -/
lemma graphOf_cliqueFree {n k : ℕ} {H : Finset (Finset (Fin n))}
    (hH : ¬ H.ContainsCompleteHypergraph 2 k) : (graphOf H).CliqueFree k := by
  intro S hS
  apply hH
  refine ⟨S, hS.card_eq, ?_⟩
  intro e he
  rw [mem_powersetCard] at he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he.2
  have hadj : (graphOf H).Adj a b :=
    hS.isClique (he.1 (by simp)) (he.1 (by simp)) hab
  exact (graphOf_adj.mp hadj).2

/-- A `2`-uniform family is the image of the edges of `graphOf H`. -/
lemma card_le_card_edgeFinset_graphOf {n : ℕ} {H : Finset (Finset (Fin n))}
    (h1 : H ⊆ (univ : Finset (Fin n)).powersetCard 2) [DecidableRel (graphOf H).Adj] :
    H.card ≤ #(graphOf H).edgeFinset := by
  calc H.card ≤ ((graphOf H).edgeFinset.image Sym2.toFinset).card := by
        apply card_le_card
        intro e he
        have he2 := h1 he
        rw [mem_powersetCard] at he2
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2.2
        rw [mem_image]
        refine ⟨s(a, b), ?_, Sym2.toFinset_mk_eq⟩
        rw [mem_edgeFinset, mem_edgeSet, graphOf_adj]
        exact ⟨hab, he⟩
    _ ≤ #(graphOf H).edgeFinset := card_image_le

/-- Upper half of Turán: `ex_2(n, K_k) ≤ #(turanGraph n (k - 1)).edgeFinset`. -/
theorem cliqueExtremalNumber_two_le (n k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.cliqueExtremalNumber n 2 k ≤ #(turanGraph n (k - 1)).edgeFinset := by
  classical
  have := extremalNumber_mul_le (n := n) (r := 2) (d := 1)
    (m := #(turanGraph n (k - 1)).edgeFinset)
    (P := fun H ↦ ¬ H.ContainsCompleteHypergraph 2 k) (fun H h1 h2 => by
      rw [mul_one]
      have hcf : (graphOf H).CliqueFree (k - 1 + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
        exact graphOf_cliqueFree h2
      have hle := hcf.card_edgeFinset_le
      simp only [Fintype.card_fin] at hle
      rw [← card_edgeFinset_turanGraph] at hle
      exact (card_le_card_edgeFinset_graphOf h1).trans hle)
  simpa [Hypergraph.cliqueExtremalNumber] using this

/-- Lower half of Turán: the Turán graph `T(n, k - 1)` is an admissible `2`-uniform family. -/
theorem le_cliqueExtremalNumber_two (n k : ℕ) (hk : 2 ≤ k) :
    #(turanGraph n (k - 1)).edgeFinset ≤ Hypergraph.cliqueExtremalNumber n 2 k := by
  classical
  set G := turanGraph n (k - 1)
  have hinj : (G.edgeFinset.image Sym2.toFinset).card = #G.edgeFinset :=
    card_image_of_injective _ sym2_toFinset_injective
  rw [← hinj]
  apply card_le_extremalNumber
  · intro e he
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    exact Sym2.card_toFinset_of_not_isDiag z (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hz))
  · rintro ⟨S, hS, hsub⟩
    have hcf : G.CliqueFree (k - 1 + 1) := turanGraph_cliqueFree (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hcf
    apply hcf S
    refine ⟨?_, hS⟩
    intro a ha b hb hab
    have hmem : ({a, b} : Finset (Fin n)) ∈ S.powersetCard 2 := by
      rw [mem_powersetCard]
      refine ⟨?_, card_pair hab⟩
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨ha, hb⟩
    obtain ⟨z, hz, hzeq⟩ := mem_image.mp (hsub hmem)
    have : z = s(a, b) := sym2_toFinset_injective (hzeq.trans Sym2.toFinset_mk_eq.symm)
    subst this
    exact mem_edgeFinset.mp hz

/-- Turán's theorem for FC's clique extremal number: `ex_2(n, K_k) = #E(T(n, k - 1))`. -/
theorem cliqueExtremalNumber_two_eq (n k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.cliqueExtremalNumber n 2 k = #(turanGraph n (k - 1)).edgeFinset :=
  le_antisymm (cliqueExtremalNumber_two_le n k hk) (le_cliqueExtremalNumber_two n k hk)

/-- A lower bound from the closed form: `(n² - r²)(r - 1) ≤ 2r·T + 2r`. -/
lemma turan_lower (n r : ℕ) (hr : 0 < r) :
    ((n : ℝ) ^ 2 - (r : ℝ) ^ 2) * ((r : ℝ) - 1) ≤
      2 * r * (#(turanGraph n r).edgeFinset : ℝ) + 2 * r := by
  have hT := card_edgeFinset_turanGraph (n := n) (r := r)
  set a := (n ^ 2 - (n % r) ^ 2) * (r - 1)
  have h2r : 0 < 2 * r := by omega
  have hdiv : a < 2 * r * (a / (2 * r)) + 2 * r := by
    have := Nat.div_add_mod a (2 * r)
    have := Nat.mod_lt a h2r
    omega
  have hle : a / (2 * r) ≤ #(turanGraph n r).edgeFinset := by rw [hT]; omega
  have hmod : (n % r) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.mod_lt n hr).le 2
  have hnat : (n ^ 2 - r ^ 2) * (r - 1) ≤ 2 * r * #(turanGraph n r).edgeFinset + 2 * r := by
    have h1 : (n ^ 2 - r ^ 2) * (r - 1) ≤ a := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * r * (a / (2 * r)) ≤ 2 * r * #(turanGraph n r).edgeFinset :=
      Nat.mul_le_mul_left _ hle
    omega
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases le_or_gt (r ^ 2) (n ^ 2) with h | h
  · have hc : (((n ^ 2 - r ^ 2) * (r - 1) : ℕ) : ℝ) ≤
        ((2 * r * #(turanGraph n r).edgeFinset + 2 * r : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h, Nat.cast_sub hr] at hc
    linarith
  · have hlt : (n : ℝ) ^ 2 < (r : ℝ) ^ 2 := by exact_mod_cast h
    have : ((n : ℝ) ^ 2 - (r : ℝ) ^ 2) * ((r : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have : (0 : ℝ) ≤ 2 * r * (#(turanGraph n r).edgeFinset : ℝ) + 2 * r := by positivity
    linarith

/-- `#E(T(n, r)) / n² → (r - 1) / (2r)` for `0 < r`. -/
theorem tendsto_turan_div_sq (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (#(turanGraph n r).edgeFinset : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (((r : ℝ) - 1) / (2 * r))) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set C : ℝ := ((r : ℝ) ^ 2 * ((r : ℝ) - 1) + 2 * r) / (2 * r)
  have hlow : Tendsto (fun n : ℕ ↦ ((r : ℝ) - 1) / (2 * r) - C / (n : ℝ) ^ 2) atTop
      (𝓝 (((r : ℝ) - 1) / (2 * r))) := by
    have h0 : Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (n := 2) two_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact tendsto_const_nhds.div_atTop this
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hl := turan_lower n r hr
    have key : ((r : ℝ) - 1) / (2 * r) - C / (n : ℝ) ^ 2 =
        (((n : ℝ) ^ 2 - (r : ℝ) ^ 2) * ((r : ℝ) - 1) - 2 * r) / (2 * r * (n : ℝ) ^ 2) := by
      simp only [C]
      field_simp
      ring
    rw [key, div_le_div_iff₀ (by positivity) hn']
    have := mul_le_mul_of_nonneg_right hl hn'.le
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hu := mul_card_edgeFinset_turanGraph_le (n := n) (r := r)
    have hu' : (2 * r * #(turanGraph n r).edgeFinset : ℝ) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
      have : ((2 * r * #(turanGraph n r).edgeFinset : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hu
      push_cast [Nat.cast_sub hr] at this
      exact this
    rw [div_le_div_iff₀ hn' (by positivity)]
    nlinarith

/-- `C(n, 2) / n² → 1/2`. -/
lemma tendsto_choose_two_div_sq :
    Tendsto (fun n : ℕ ↦ ((n.choose 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2) * (1 / (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_choose_two]
  field_simp

/-- FC `erdos_712.variants.graph_case_div_sq`. -/
theorem graph_case_div_sq (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1)))) := by
  have hr : 0 < k - 1 := by omega
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpos : (0 : ℝ) < (k : ℝ) - 1 := by rw [← hk']; exact_mod_cast hr
  have := tendsto_turan_div_sq (k - 1) hr
  rw [hk'] at this
  convert this using 2 with n
  · rw [cliqueExtremalNumber_two_eq n k hk]
  · field_simp

/-- FC `erdos_712.variants.graph_case`. -/
theorem graph_case (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)
      atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) := by
  have h := (graph_case_div_sq k hk).div tendsto_choose_two_div_sq (by norm_num)
  have hlim : (1 / 2) * (1 - 1 / ((k : ℝ) - 1)) / (1 / 2) = 1 - 1 / ((k : ℝ) - 1) := by
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn'.ne']

end ErdosSwarm.Erdos712
