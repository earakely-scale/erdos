import ErdosSwarm.Erdos667Monotone

/-!
# Erdős Problem 667: the right endpoint `c(p, C(p-1, 2) + 1) = 1`

Let `q = C(p-1, 2) + 1` with `p ≥ 2`, and let `G` be a `(p, q)`-locally dense graph on `n`
vertices. A vertex `v` with `p - 1` non-neighbours `T` would give a `p`-set `insert v T` in which
`v` is isolated, so its induced graph has at most `C(p-1, 2)` edges (`two_mul_ncard_le`), less than
`q`. Hence every vertex has at most `p - 2` non-neighbours (`card_nonNeighbors_le`), and the greedy
algorithm (take a vertex, keep only its neighbours) finds a clique `K` with `n ≤ (p - 1)|K|`
(`exists_clique`). So `n ≤ (p - 1) H(n)` (`le_mul_H`), and with `H(n) ≤ n` the ratios
`log H(n) / log n` tend to `1` (`tendsto_ratio`). This gives FC's
`erdos_667.variants.endpoint`.

* `two_mul_ncard_le`: an isolated vertex in `insert v T` leaves at most `|T|(|T|-1)/2` edges.
* `card_nonNeighbors_le`: in a `(p, C(p-1,2)+1)`-locally dense graph, at most `p - 2`
  non-neighbours.
* `exists_clique`: a clique `K ⊆ U` with `|U| ≤ (p - 1)|K|`, for every vertex set `U`.
* `le_mul_H`: `n ≤ (p - 1) H(n; p, C(p-1,2)+1)`.
* `endpoint`: FC's `erdos_667.variants.endpoint`.
-/

namespace ErdosSwarm.Erdos667

open Filter Finset _root_.Erdos667

/-- If `v ∉ T` is adjacent to no vertex of `T`, the graph induced on `insert v T` has at most
`|T|(|T| - 1) / 2` edges: every degree there is `0` (at `v`) or at most `|T| - 1`. -/
theorem two_mul_ncard_le {n : ℕ} (G : SimpleGraph (Fin n)) {v : Fin n} {T : Finset (Fin n)}
    (hv : v ∉ T) (hT : ∀ w ∈ T, ¬ G.Adj v w) :
    2 * (G.induce ((insert v T : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard
      ≤ T.card * (T.card - 1) := by
  classical
  set s : Finset (Fin n) := insert v T with hs
  set G' := G.induce (s : Set (Fin n))
  have hvs : v ∈ (s : Set (Fin n)) := by simp [hs]
  set v' : (s : Set (Fin n)) := ⟨v, hvs⟩
  have hcard : Fintype.card (s : Set (Fin n)) = T.card + 1 := by
    have h : Fintype.card (s : Set (Fin n)) = s.card := by simp
    rw [h, hs, Finset.card_insert_of_notMem hv]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ x : (s : Set (Fin n)), G'.degree x ≤ if x = v' then 0 else T.card - 1 := by
    intro x
    split_ifs with hx
    · rw [Nat.le_zero, SimpleGraph.degree_eq_zero_iff_notMem_support]
      rintro ⟨y, hy⟩
      rw [hx] at hy
      have hy' : G.Adj v y.1 := hy
      have hymem : y.1 ∈ s := y.2
      rcases Finset.mem_insert.mp hymem with h | h
      · exact G.irrefl (h ▸ hy')
      · exact hT _ h hy'
    · have hsub : G'.neighborFinset x ⊆ (Finset.univ.erase x).erase v' := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨G'.ne_of_adj hy |>.symm,
          Finset.mem_univ _⟩⟩
        rintro rfl
        have hxT : x.1 ∈ T := by
          rcases Finset.mem_insert.mp (show x.1 ∈ s from x.2) with h | h
          · exact absurd (Subtype.ext h) hx
          · exact h
        exact hT _ hxT hy.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hx, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
  refine (Finset.sum_le_sum fun x _ => hdeg x).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  rfl

/-- `2 * C(m, 2) = m (m - 1)`. -/
theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- In a `(p, C(p-1, 2) + 1)`-locally dense graph every vertex has at most `p - 2`
non-neighbours other than itself. -/
theorem card_nonNeighbors_le {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) (v : Fin n) :
    (Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w).card ≤ p - 2 := by
  by_contra hlt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w)
      (n := p - 1) (by omega)
  have hv : v ∉ T := fun h => ((Finset.mem_filter.mp (hTsub h)).2.1) rfl
  have hT : ∀ w ∈ T, ¬ G.Adj v w := fun w h => (Finset.mem_filter.mp (hTsub h)).2.2
  have hs : (insert v T).card = p := by rw [Finset.card_insert_of_notMem hv, hTcard]; omega
  have h1 := hG _ hs
  have h2 := two_mul_ncard_le G hv hT
  rw [hTcard] at h2
  have h3 := two_mul_choose_two (p - 1)
  omega

/-- Greedy clique: every vertex set `U` contains a clique `K` with `|U| ≤ (p - 1)|K|`. -/
theorem exists_clique {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) (U : Finset (Fin n)) :
    ∃ K ⊆ U, G.IsClique (K : Set (Fin n)) ∧ U.card ≤ (p - 1) * K.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  set U' := U.filter (G.Adj v) with hU'
  have hU'sub : U' ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have : v ∈ U' := h ▸ hv
    exact G.irrefl (Finset.mem_filter.mp this).2
  obtain ⟨K, hKsub, hK, hKcard⟩ := ih U' hU'sub
  have hvK : v ∉ K := fun h => G.irrefl (Finset.mem_filter.mp (hKsub h)).2
  refine ⟨insert v K, Finset.insert_subset hv (hKsub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hK.insert fun w hw _ => (Finset.mem_filter.mp (hKsub hw)).2
  · -- `U ⊆ insert v U' ∪ nonNeighbours v`
    have hcov : U ⊆ insert v U' ∪ Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w := by
      intro w hw
      by_cases hwv : w = v
      · exact Finset.mem_union_left _ (hwv ▸ Finset.mem_insert_self _ _)
      by_cases hadj : G.Adj v w
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw, hadj⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hadj⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_insert_le v U'
    have h3 := card_nonNeighbors_le hp hG v
    rw [Finset.card_insert_of_notMem hvK, mul_add, mul_one]
    omega

/-- `n ≤ (p - 1) H(n; p, C(p-1, 2) + 1)`. -/
theorem le_mul_H {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    n ≤ (p - 1) * H p (Nat.choose (p - 1) 2 + 1) n := by
  classical
  set m := (n + (p - 2)) / (p - 1) with hm
  have hmn : n ≤ (p - 1) * m := by
    have h1 := Nat.div_add_mod (n + (p - 2)) (p - 1)
    have h2 := Nat.mod_lt (n + (p - 2)) (show 0 < p - 1 by omega)
    rw [← hm] at h1
    omega
  have hm_le : m ≤ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hm, Nat.div_eq_of_lt (by omega)]
      exact Nat.zero_le _
    · rw [hm]
      refine Nat.div_le_of_le_mul ?_
      have h5 : (p - 2) * 1 ≤ (p - 2) * n := Nat.mul_le_mul_left _ hn
      have h6 : (p - 1) * n = (p - 2) * n + n := by
        rw [show p - 1 = (p - 2) + 1 by omega, add_mul, one_mul]
      omega
  have hP : ∀ G : SimpleGraph (Fin n), LocallyDense p (Nat.choose (p - 1) 2 + 1) G →
      ¬ G.CliqueFree m := by
    intro G hG hfree
    obtain ⟨K, -, hK, hKcard⟩ := exists_clique hp hG Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hKcard
    have hmK : m ≤ K.card := by
      rw [hm]
      refine (Nat.div_lt_iff_lt_mul (show 0 < p - 1 by omega)).mpr ?_ |> Nat.lt_succ_iff.mp
      rw [Nat.succ_mul]
      rw [mul_comm] at hKcard
      omega
    exact hfree.mono hmK K ⟨hK, rfl⟩
  have hH : m ≤ H p (Nat.choose (p - 1) 2 + 1) n := by
    unfold H
    exact Nat.le_findGreatest hm_le hP
  exact hmn.trans (Nat.mul_le_mul_left _ hH)

/-- The ratios `log H(n) / log n` tend to `1` at the right endpoint. -/
theorem tendsto_ratio {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ => Real.log (H p (Nat.choose (p - 1) 2 + 1) n) / Real.log n) atTop
      (nhds 1) := by
  set q := Nat.choose (p - 1) 2 + 1
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => 1 - Real.log ((p : ℝ) - 1) / Real.log n) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := Real.log ((p : ℝ) - 1))).div_atTop hlog
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => ratio_le_one p q n)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hmul : (n : ℝ) ≤ ((p : ℝ) - 1) * H p q n := by
    have := le_mul_H hp n
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← hc]
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H p q n := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hkey : Real.log n - Real.log ((p : ℝ) - 1) ≤ Real.log (H p q n) := by
    rw [← Real.log_div (by linarith) hp1.ne']
    refine Real.log_le_log (div_pos (by linarith) hp1) ?_
    rw [div_le_iff₀ hp1]
    linarith
  rw [sub_div' (hc := hlogn.ne'), one_mul]
  exact div_le_div_of_nonneg_right hkey hlogn.le

/-- FC's `erdos_667.variants.endpoint`: `c(p, C(p-1, 2) + 1) = 1` for `p ≥ 2`. -/
theorem endpoint (p : ℕ) (hp : 2 ≤ p) : c p (Nat.choose (p - 1) 2 + 1) = 1 :=
  (tendsto_ratio hp).liminf_eq

end ErdosSwarm.Erdos667
