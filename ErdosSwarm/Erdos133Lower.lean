import FormalConjectures.ErdosProblems.«133»

/-!
# Erdős Problem 133: the lower bound `f(n) ≥ (1 - o(1))√n`

`Erdos133.f n` is the least `d` such that some triangle-free graph on `Fin n` with diameter `2`
has all degrees `≤ d`. We prove `Erdos133.erdos_133.variants.lower_bound`:
for every `ε > 0`, eventually `(1 - ε)√n ≤ f n`.

1. `card_le_of_diam_eq_two` (the Moore bound). If `G` has diameter `2` and all degrees are at
   most `d`, then fixing a vertex `v`, every vertex is `v`, a neighbour of `v`, or a neighbour
   of a neighbour of `v`, so `n ≤ 1 + d + d * d`.
2. Mathlib's star graph `starGraph 0` is triangle-free, has diameter `2` for `n ≥ 3`, and all
   its degrees are `≤ n - 1`. So the set in the definition of `f n` is nonempty, `f n` is attained
   (`exists_graph_degree_le_f`) and `f n ≤ n - 1` (`f_le_sub_one`).
3. Hence `n ≤ 1 + f n + f n * f n < (f n + 1)²` (`card_le_f`), so `√n - 1 < f n`, and
   `(1 - ε)√n ≤ √n - 1` once `n ≥ 1/ε²`.
-/

namespace ErdosSwarm.Erdos133

open SimpleGraph Finset Filter

open scoped Classical in
/-- The Moore bound for diameter `2`: a graph on `Fin n` with diameter `2` whose degrees are all
at most `d` has `n ≤ 1 + d + d * d`. -/
theorem card_le_of_diam_eq_two {n d : ℕ} (G : SimpleGraph (Fin n)) (hdiam : G.diam = 2)
    (hdeg : ∀ v, G.degree v ≤ d) : n ≤ 1 + d + d * d := by
  have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : G.Connected := connected_of_ediam_ne_top hne
  set v : Fin n := ⟨0, hn⟩
  set N := G.neighborFinset v
  have hcover : (Finset.univ : Finset (Fin n)) ⊆
      insert v (N ∪ N.biUnion fun u => G.neighborFinset u) := by
    intro w _
    have hd : G.dist v w ≤ 2 := hdiam ▸ dist_le_diam hne
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
    rw [← hp] at hd
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset, N]
    match p, hd with
    | .nil, _ => exact Or.inl rfl
    | .cons h .nil, _ => exact Or.inr (Or.inl h)
    | .cons h (.cons h' .nil), _ => exact Or.inr (Or.inr ⟨_, h, h'⟩)
    | .cons _ (.cons _ (.cons _ q)), hd => simp at hd
  have hN : N.card ≤ d := by rw [card_neighborFinset_eq_degree]; exact hdeg v
  have hB : (N.biUnion fun u => G.neighborFinset u).card ≤ d * d := by
    calc (N.biUnion fun u => G.neighborFinset u).card ≤ ∑ u ∈ N, (G.neighborFinset u).card :=
          card_biUnion_le
      _ ≤ ∑ _u ∈ N, d := sum_le_sum fun u _ => by
          rw [card_neighborFinset_eq_degree]; exact hdeg u
      _ = N.card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ d * d := Nat.mul_le_mul_right d hN
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (insert v (N ∪ N.biUnion fun u => G.neighborFinset u)).card := card_le_card hcover
    _ ≤ (N ∪ N.biUnion fun u => G.neighborFinset u).card + 1 := card_insert_le _ _
    _ ≤ N.card + (N.biUnion fun u => G.neighborFinset u).card + 1 := by
          have := card_union_le N (N.biUnion fun u => G.neighborFinset u); omega
    _ ≤ 1 + d + d * d := by omega

/-- The star graph `starGraph 0` on `Fin n` (Mathlib) is triangle-free. -/
theorem star_cliqueFree_three (n : ℕ) [NeZero n] : (starGraph (0 : Fin n)).CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  rw [starGraph_adj] at hab hac hbc
  rcases hab with ⟨hab, ha | hb⟩ <;> rcases hac with ⟨hac, ha' | hc⟩ <;>
    rcases hbc with ⟨hbc, hb' | hc'⟩ <;> simp_all

/-- For `n ≥ 3` the star graph has diameter `2`. -/
theorem star_diam_eq_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (starGraph (0 : Fin n)).diam = 2 := by
  have h1 : (⟨1, by omega⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  have h2 : (⟨2, by omega⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hle : (starGraph (0 : Fin n)).ediam ≤ 2 := by
    rw [ediam_le_iff]
    intro u w
    by_cases huw : u = w
    · simp [huw]
    by_cases hu : u = 0
    · have : (starGraph (0 : Fin n)).Adj u w := (starGraph_adj).2 ⟨huw, Or.inl hu⟩
      rw [edist_eq_one_iff_adj.2 this]; norm_num
    by_cases hw : w = 0
    · have : (starGraph (0 : Fin n)).Adj u w := (starGraph_adj).2 ⟨huw, Or.inr hw⟩
      rw [edist_eq_one_iff_adj.2 this]; norm_num
    have hu0 : (starGraph (0 : Fin n)).Adj u 0 := (starGraph_adj).2 ⟨hu, Or.inr rfl⟩
    have h0w : (starGraph (0 : Fin n)).Adj 0 w := (starGraph_adj).2 ⟨Ne.symm hw, Or.inl rfl⟩
    calc (starGraph (0 : Fin n)).edist u w ≤ (Walk.cons hu0 (Walk.cons h0w Walk.nil)).length := edist_le _
      _ = 2 := by simp
  have hge : 2 ≤ (starGraph (0 : Fin n)).edist ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    have hne0 : (starGraph (0 : Fin n)).edist ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by
      rw [Ne, edist_eq_zero_iff]; exact h12
    have hne1 : (starGraph (0 : Fin n)).edist ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 1 := by
      rw [Ne, edist_eq_one_iff_adj, starGraph_adj]; tauto
    generalize (starGraph (0 : Fin n)).edist ⟨1, by omega⟩ ⟨2, by omega⟩ = x at hne0 hne1
    induction x using ENat.recTopCoe with
    | top => simp
    | coe x =>
      have : x ≠ 0 := by rintro rfl; exact hne0 rfl
      have : x ≠ 1 := by rintro rfl; exact hne1 rfl
      exact_mod_cast (show 2 ≤ x by omega)
  have : (starGraph (0 : Fin n)).ediam = 2 := le_antisymm hle (hge.trans edist_le_ediam)
  rw [diam, this]; rfl

open scoped Classical in
/-- For `n ≥ 3` the minimum in the definition of `f n` is attained: some triangle-free graph
of diameter `2` has all degrees at most `f n`. -/
theorem exists_graph_degree_le_f {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ Erdos133.f n := by
  have : NeZero n := ⟨by omega⟩
  have hmem : n - 1 ∈ {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧
      ∀ v, G.degree v ≤ d} := by
    refine ⟨starGraph (0 : Fin n), star_cliqueFree_three n, star_diam_eq_two hn, fun v => ?_⟩
    have := (starGraph (0 : Fin n)).degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    convert Nat.le_sub_one_of_lt this
  exact Nat.sInf_mem ⟨_, hmem⟩

/-- The star graph gives `f n ≤ n - 1` for `n ≥ 3`. -/
theorem f_le_sub_one {n : ℕ} (hn : 3 ≤ n) : Erdos133.f n ≤ n - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine Nat.sInf_le ⟨starGraph (0 : Fin n), star_cliqueFree_three n, star_diam_eq_two hn, fun v => ?_⟩
  have := (starGraph (0 : Fin n)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  convert (show (starGraph (0 : Fin n)).degree v ≤ n - 1 by omega)

/-- `n ≤ 1 + f n + f n * f n` for `n ≥ 3`. -/
theorem card_le_f {n : ℕ} (hn : 3 ≤ n) : n ≤ 1 + Erdos133.f n + Erdos133.f n * Erdos133.f n := by
  classical
  obtain ⟨G, -, hdiam, hdeg⟩ := exists_graph_degree_le_f hn
  exact card_le_of_diam_eq_two G hdiam (by convert hdeg)

/-- `√n - 1 < f n` for `n ≥ 3`. -/
theorem sqrt_sub_one_lt_f {n : ℕ} (hn : 3 ≤ n) : Real.sqrt n - 1 < Erdos133.f n := by
  have h := card_le_f hn
  have h' : (n : ℝ) < ((Erdos133.f n : ℝ) + 1) ^ 2 := by
    have : n < (Erdos133.f n + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h'
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-- **Erdős #133, lower bound**: `f(n) ≥ (1 - o(1))√n`. -/
theorem lower_bound : type_of% @Erdos133.erdos_133.variants.lower_bound := by
  intro ε hε
  rw [eventually_atTop]
  refine ⟨max 3 ⌈1 / ε ^ 2⌉₊, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_left hn
  have hnε : 1 / ε ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hsq : 1 ≤ ε * Real.sqrt n := by
    have h1 : Real.sqrt (1 / ε ^ 2) ≤ Real.sqrt n := Real.sqrt_le_sqrt hnε
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq hε.le] at h1
    rw [div_le_iff₀ hε] at h1
    linarith
  have := sqrt_sub_one_lt_f hn3
  nlinarith

end ErdosSwarm.Erdos133
