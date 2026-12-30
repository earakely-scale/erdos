import ErdosSwarm.Erdos530Marginal.BlockLeaf
import ErdosSwarm.Erdos530Marginal.TriangleCount

/-!
# Erdős #530 P9gc: no bound `T √M` on the edges or triangles of final leaves

`TriangleCount.lean` (P9fy) shows that the conditional `1/√2` bound needs deletions only for final
leaves with many triangles or many high degrees. It adds that few triangles and few high degrees in
every final leaf would give `limsup ℓ(N)/√N ≤ 1/√2`. This file shows that this last hypothesis is
false: the block leaves of `BlockLeaf.lean` (P9fa) have too many triangles.

* `exists_leaf_blockHost`: over a Sidon set `B`, with blocks of `K` sites and `2 K < L`, some final
  leaf keeps every site, and all but `70 K² L²` of its blocks are cliques.
* `frequently_leaf_dense`: for every `T` there is an `A` such that, for infinitely many `M`, a host of
  at most `A √M` sites has a final leaf with more than `T √M` triangles and degree sum more than `T √M`.
* `not_forall_few_triangles`, `not_forall_few_edges`: so neither number has a bound `T √M` that holds
  for the final leaves of all hosts of `O(√M)` sites.
* `not_frequently_few_triangles`: the hypothesis of `limsup_le_of_few_triangles` is never satisfied.

**Proof.** Take `K = k²` and `#B ≥ √n`, with sites up to `M = 2 K (n + 1)`, so `√M ≤ 2 k √n`. Since
`L² = O(M^(1/8))`, at least `√M / (4 k)` blocks are cliques. Each has at least `k² - 2` triangles, and
its first site has at least `k² - 2` neighbours. This gives about `k √M / 4` of each.

These leaves satisfy the deletion hypothesis (`frequently_leaf_blocks`), so they are no counterexample
to it, and `limsup_le_of_deletion_triangles` is unaffected. That hypothesis is still open, and no bound
for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530HPerfect ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical

/-- The sites `2 K s + r` with `s ∈ B` and `r < K`. -/
def blockHost (K : ℕ) (B : Finset ℕ) : Finset ℕ := univ.biUnion fun i : Fin K => blockClass K B i

theorem mem_blockHost {K : ℕ} {B : Finset ℕ} {x : ℕ} :
    x ∈ blockHost K B ↔ ∃ r < K, ∃ s ∈ B, 2 * K * s + r = x := by
  simp only [blockHost, mem_biUnion, mem_univ, true_and, mem_blockClass]
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

theorem mem_triangles {V : Type*} {G : SimpleGraph V} {Z Q : Finset V} :
    Q ∈ triangles G Z ↔ Q ⊆ Z ∧ #Q = 3 ∧ G.IsClique (Q : Set V) := by
  rw [triangles, mem_filter, mem_powersetCard, and_assoc]

/-- **Most blocks become cliques.** The all-No run on the blocks over a Sidon set `B` ends in a leaf
that keeps every site and in which all but `70 K² L²` of the blocks are cliques of `K` sites. So it
has at least `(K - 2) (#B - 70 K² L²)` triangles, and its degree sum is at least as large. -/
theorem exists_leaf_blockHost {K L : ℕ} (hK : 2 ≤ K) (hL : 2 * K < L) {B : Finset ℕ}
    (hB : IsSidon (B : Set ℕ)) :
    ∃ P ∈ leavesT (blockHost K B) (Thresholds.final L), P.live = blockHost K B ∧
      ∃ g, #B ≤ g + 70 * K ^ 2 * L ^ 2 ∧ g * (K - 2) ≤ #(triangles P.graph P.live) ∧
        g * (K - 2) ≤ ∑ v ∈ P.live, #(P.live.filter (P.graph.Adj v)) := by
  have hmem : ∀ x ∈ blockHost K B, ∃ r < K, x ∈ blockClass K B r := fun x hx => by
    obtain ⟨r, hr, h⟩ := mem_blockHost.1 hx
    exact ⟨r, hr, mem_blockClass.2 h⟩
  obtain ⟨P, hP, -, hlive, -, -⟩ := exists_leaf_of_blockRelations (by omega : 0 < K) hL
    (C := blockHost K B) fun x hx y hy z hz w hw =>
      adj_of_add_eq_add hB (hmem x hx) (hmem y hy) (hmem z hz) (hmem w hw)
  obtain ⟨R, hR⟩ := exists_isStopped_of_mem_leavesT (by omega : 0 < L) hP
  have hin : ∀ s ∈ B, ∀ r < K, 2 * K * s + r ∈ P.live := fun s hs r hr =>
    hlive ▸ mem_blockHost.2 ⟨r, hr, s, hs, rfl⟩
  -- the blocks with a missing pair at positions `r` and `r + d`
  let D (p : ℕ × ℕ) := B.filter fun s =>
    p.1 + p.2 < K ∧ ¬ P.graph.Adj (2 * K * s + p.1) (2 * K * s + p.1 + p.2)
  have hD : ∀ p ∈ range K ×ˢ Ico 1 K, #(D p) ≤ 70 * L ^ 2 := by
    rintro ⟨r, d⟩ hp
    obtain ⟨-, hd⟩ := mem_product.1 hp
    have hd1 : 1 ≤ d := (mem_Ico.1 hd).1
    have h1 := ncard_nonedge_diff_le hR (d : ℤ)
    have hfin : {p ∈ nonedgePairs (leafGraph P) (leafLive P) | p.2 - p.1 = (d : ℤ)}.Finite :=
      ((leafLive P ×ˢ leafLive P).finite_toSet).subset fun p hp =>
        mem_coe.2 (mem_product.2 hp.1.1)
    have h2 := Set.ncard_le_ncard_of_injOn (s := (D (r, d) : Set ℕ))
      (fun s : ℕ => (((2 * K * s + r : ℕ) : ℤ), ((2 * K * s + r + d : ℕ) : ℤ))) (fun s hs => by
        obtain ⟨hs, hrd, hn⟩ := mem_filter.1 (mem_coe.1 hs)
        dsimp only at hrd hn
        refine ⟨⟨⟨?_, ?_⟩, ?_, fun h => hn ?_⟩, by push_cast; ring⟩
        · exact mem_map_of_mem Nat.castEmbedding (hin s hs r (by omega))
        · exact mem_map_of_mem Nat.castEmbedding (add_assoc (2 * K * s) r d ▸ hin s hs (r + d) hrd)
        · dsimp only
          exact_mod_cast (by omega : 2 * K * s + r < 2 * K * s + r + d)
        · exact (SimpleGraph.map_adj_apply (f := (Nat.castEmbedding : ℕ ↪ ℤ))).1 h)
      (fun s _ t _ h => by
        have h3 := congrArg Prod.fst h
        dsimp only at h3
        have h3 : 2 * K * s + r = 2 * K * t + r := by exact_mod_cast h3
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * K) (Nat.add_right_cancel h3)) hfin
    rw [Set.ncard_coe_finset] at h2
    nlinarith
  let G := B \ (range K ×ˢ Ico 1 K).biUnion D
  have hG : ∀ s ∈ G, ∀ r r', r < r' → r' < K →
      P.graph.Adj (2 * K * s + r) (2 * K * s + r') := by
    intro s hs r r' h h'
    obtain ⟨hs, hn⟩ := mem_sdiff.1 hs
    by_contra hadj
    refine hn (mem_biUnion.2 ⟨(r, r' - r), mem_product.2
      ⟨mem_range.2 (by omega), mem_Ico.2 (by omega)⟩, mem_filter.2 ⟨hs, by dsimp only; omega, ?_⟩⟩)
    dsimp only
    rwa [add_assoc, Nat.add_sub_cancel' h.le]
  have hGB : ∀ s ∈ G, s ∈ B := fun s hs => (mem_sdiff.1 hs).1
  -- a site determines its block and its position
  have hinj : ∀ s t r r', r < K → r' < K → 2 * K * s + r = 2 * K * t + r' → s = t ∧ r = r' := by
    intro s t r r' hr hr' h
    have e := congrArg (· / (2 * K)) h
    simp only [block_div hr, block_div hr'] at e
    subst e
    exact ⟨rfl, Nat.add_left_cancel h⟩
  refine ⟨P, hP, hlive, #G, ?_, ?_, ?_⟩
  · have h1 : #((range K ×ˢ Ico 1 K).biUnion D) ≤ 70 * K ^ 2 * L ^ 2 := by
      refine (card_biUnion_le_card_mul _ _ _ hD).trans ?_
      rw [card_product, card_range, Nat.card_Ico]
      calc _ ≤ K * K * (70 * L ^ 2) := by gcongr; omega
        _ = _ := by ring
    have h2 := le_card_sdiff ((range K ×ˢ Ico 1 K).biUnion D) B
    change #B ≤ #(B \ _) + _
    omega
  · have hc : #(G ×ˢ Ico 2 K) = #G * (K - 2) := by rw [card_product, Nat.card_Ico]
    rw [← hc]
    refine card_le_card_of_injOn
      (fun p => {2 * K * p.1, 2 * K * p.1 + 1, 2 * K * p.1 + p.2}) ?_ ?_
    · rintro ⟨s, r⟩ hp
      obtain ⟨hs, hr⟩ := mem_product.1 (mem_coe.1 hp)
      obtain ⟨hr2, hrK⟩ := mem_Ico.1 hr
      dsimp only at hs hr2 hrK ⊢
      have a1 := hG s hs 0 1 (by omega) (by omega)
      have a2 := hG s hs 0 r (by omega) hrK
      have a3 := hG s hs 1 r (by omega) hrK
      rw [add_zero] at a1 a2
      refine mem_coe.2 (mem_triangles.2 ⟨?_, ?_, ?_⟩)
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hin s (hGB s hs) 0 (by omega)
        · exact hin s (hGB s hs) 1 (by omega)
        · exact hin s (hGB s hs) r hrK
      · exact card_eq_three.2 ⟨_, _, _, a1.ne, a2.ne, a3.ne, rfl⟩
      · have := (SimpleGraph.is3Clique_triple_iff (G := P.graph)).2 ⟨a1, a2, a3⟩
        exact this.isClique
    · rintro ⟨s, r⟩ hp ⟨t, r'⟩ hq h
      obtain ⟨hs, hr⟩ := mem_product.1 (mem_coe.1 hp)
      obtain ⟨ht, hr'⟩ := mem_product.1 (mem_coe.1 hq)
      obtain ⟨hr2, hrK⟩ := mem_Ico.1 hr
      obtain ⟨hr2', hrK'⟩ := mem_Ico.1 hr'
      dsimp only at h hr2 hrK hr2' hrK'
      have hx : 2 * K * s + r ∈
          ({2 * K * t, 2 * K * t + 1, 2 * K * t + r'} : Finset ℕ) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · have := (hinj s t r 0 hrK (by omega) hx).2
        omega
      · have := (hinj s t r 1 hrK (by omega) hx).2
        omega
      · obtain ⟨rfl, rfl⟩ := hinj s t r r' hrK hrK' hx
        rfl
  · have hinj2 : Set.InjOn (fun s => 2 * K * s) (G : Set ℕ) := fun s _ t _ h =>
      (hinj s t 0 0 (by omega) (by omega) h).1
    have hsub : G.image (fun s => 2 * K * s) ⊆ P.live := fun x hx => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      exact hin s (hGB s hs) 0 (by omega)
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    rw [sum_image hinj2, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun s hs => ?_
    have h1 : #((Ico 2 K).image fun r => 2 * K * s + r) = K - 2 := by
      rw [card_image_of_injective _ (add_right_injective _), Nat.card_Ico]
    rw [← h1]
    refine card_le_card fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
    obtain ⟨hr2, hrK⟩ := mem_Ico.1 hr
    exact mem_filter.2 ⟨hin s (hGB s hs) r hrK, hG s hs 0 r (by omega) hrK⟩

/-- **No bound `T m` on the edges or triangles of final leaves.** For every `T` there is an `A` such
that, for infinitely many `M`, some host `C ⊆ [1, M]` with at most `A m` sites, `m = √M`, has a final
leaf with more than `T m` triangles and degree sum more than `T m`. -/
theorem frequently_leaf_dense (T : ℝ) : ∃ A : ℝ, 0 < A ∧ ∃ᶠ M : ℕ in atTop,
    ∃ C ⊆ host M, (C.card : ℝ) ≤ A * m M ∧
      ∃ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        T * m M < (#(triangles P.graph P.live) : ℝ) ∧
        T * m M < ∑ v ∈ P.live, (#(P.live.filter (P.graph.Adj v)) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * |T| + 3)
  have hk3 : (3 : ℝ) ≤ k := by linarith [abs_nonneg T]
  have hk3' : 3 ≤ k := by exact_mod_cast hk3
  have hkT : 4 * k * T + 2 < (k : ℝ) ^ 2 := by nlinarith [le_abs_self T]
  obtain ⟨K, hKk⟩ : ∃ K, K = k ^ 2 := ⟨_, rfl⟩
  have hK9 : 9 ≤ K := by rw [hKk]; nlinarith
  have hKr : (K : ℝ) = (k : ℝ) ^ 2 := by rw [hKk]; push_cast; rfl
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((TerminalBudgetA.tendsto_mu.eventually_ge_atTop 1).and
    ((TerminalBudgetA.tendsto_mu.eventually_gt_atTop ((2 * K : ℕ) : ℝ)).and
      (TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1120 * (k : ℝ) ^ 5))))
  refine ⟨2 * K, by positivity, frequently_atTop.2 fun a => ?_⟩
  obtain ⟨n, han, hn⟩ := frequently_atTop.1 Erdos30.frequently_sqrt_le_h (max (max a a₀) 1)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans han
  have han' : max a a₀ ≤ n := (le_max_left _ _).trans han
  have hnM : n ≤ 2 * K * (n + 1) := by nlinarith
  obtain ⟨B, hBn, hB, hBc⟩ := Erdos30.exists_eq_h n
  obtain ⟨hx1, hxK, hxk⟩ := ha₀ _ ((le_max_right a a₀).trans (han'.trans hnM))
  have hx8 := TerminalBudgetA.mu_pow_eight (2 * K * (n + 1))
  refine ⟨2 * K * (n + 1), (le_max_left a a₀).trans (han'.trans hnM), blockHost K B,
    fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, s, hs, rfl⟩ := mem_blockHost.1 hx
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hBn hs)
    have h3 : 2 * K * 1 ≤ 2 * K * s := Nat.mul_le_mul_left _ h1
    have h4 : 2 * K * s ≤ 2 * K * n := Nat.mul_le_mul_left _ h2
    refine mem_Icc.2 ?_
    rw [mul_add]
    omega
  · have h1 : #(blockHost K B) ≤ K * _root_.Erdos30.h n := by
      have := card_biUnion_le_card_mul univ (fun i : Fin K => blockClass K B i) _
        fun i _ => card_image_le
      simpa [blockHost, hBc] using this
    have h2 := Erdos30.h_le_two_sqrt n
    have h3 : Real.sqrt n ≤ m (2 * K * (n + 1)) := Real.sqrt_le_sqrt (by exact_mod_cast hnM)
    calc ((#(blockHost K B) : ℕ) : ℝ) ≤ K * _root_.Erdos30.h n := by exact_mod_cast h1
      _ ≤ K * (2 * m (2 * K * (n + 1))) := by gcongr; linarith
      _ = _ := by ring
  · obtain ⟨P, hP, -, g, hg, ht, hd⟩ :=
      exists_leaf_blockHost (by omega : 2 ≤ K) (Nat.lt_ceil.2 hxK) hB
    set x := m (2 * K * (n + 1)) ^ (1 / 8 : ℝ) with hx
    set y := m (2 * K * (n + 1)) with hy
    have hL : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hy0 : 0 < y := by rw [← hx8]; positivity
    -- `m ≤ 2 k √n`
    have h1 : y ≤ 2 * k * Real.sqrt n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      push_cast
      rw [hKr]
      nlinarith [sq_nonneg (k : ℝ)]
    -- the defective blocks are few
    have h2 : 4 * k * (70 * (K : ℝ) ^ 2 * (⌈x⌉₊ : ℝ) ^ 2) ≤ y := by
      calc 4 * k * (70 * (K : ℝ) ^ 2 * (⌈x⌉₊ : ℝ) ^ 2)
          ≤ 4 * k * (70 * (K : ℝ) ^ 2 * (2 * x) ^ 2) := by gcongr
        _ = 1120 * (k : ℝ) ^ 5 * x ^ 2 := by rw [hKr]; ring
        _ ≤ x * x ^ 2 := by gcongr
        _ = x ^ 3 := by ring
        _ ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
        _ = y := hx8
    have h3 : Real.sqrt n ≤ g + 70 * (K : ℝ) ^ 2 * (⌈x⌉₊ : ℝ) ^ 2 := by
      refine hn.trans ?_
      rw [← hBc]
      exact_mod_cast hg
    have h4 : y ≤ 4 * k * g := by nlinarith
    have h5 : T * y < ((g * (K - 2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), hKr]
      push_cast
      have h6 : 4 * k * T * y < ((k : ℝ) ^ 2 - 2) * y := by gcongr; linarith
      have h7 : ((k : ℝ) ^ 2 - 2) * y ≤ ((k : ℝ) ^ 2 - 2) * (4 * k * g) := by
        gcongr
        nlinarith
      refine lt_of_mul_lt_mul_left (a := 4 * (k : ℝ)) ?_ (by positivity)
      linarith
    exact ⟨P, hP, h5.trans_le (by exact_mod_cast ht), h5.trans_le (by exact_mod_cast hd)⟩

/-- **No bound on the triangles.** No bound `T m` on the triangles, uniform over the final
leaves of all hosts of `O(m)` sites, holds for large `M`. -/
theorem not_forall_few_triangles (T : ℝ) : ¬ ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
    ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ((triangles P.graph P.live).card : ℝ) ≤ T * m M := fun h => by
  obtain ⟨A, hA, hf⟩ := frequently_leaf_dense T
  obtain ⟨M, ⟨C, hC, hc, P, hP, h1, -⟩, h2⟩ := (hf.and_eventually (h A hA)).exists
  exact absurd (h2 C hC hc P hP) (not_le.2 h1)

/-- **No bound on the edges.** The same for the degree sum. -/
theorem not_forall_few_edges (T : ℝ) : ¬ ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
    ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ) ≤ T * m M := fun h => by
  obtain ⟨A, hA, hf⟩ := frequently_leaf_dense T
  obtain ⟨M, ⟨C, hC, hc, P, hP, -, h1⟩, h2⟩ := (hf.and_eventually (h A hA)).exists
  exact absurd (h2 C hC hc P hP) (not_le.2 h1)

/-- **The hypothesis of `limsup_le_of_few_triangles` is false** for all `r`, `C₀`, `ε` and `η`: it fails
for every `K`. -/
theorem not_frequently_few_triangles (r C₀ : ℕ → ℕ) (ε : ℕ → ℝ) (η : ℕ → ℚ) :
    ¬ ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ K * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤ (K : ℝ) * r K * (η K * (ε K * m M)) := fun h => by
  obtain ⟨K, hK⟩ := h.exists
  refine not_forall_few_triangles ((K : ℝ) * r K * (η K * ε K) / 96) fun A hA => ?_
  filter_upwards [hK A hA] with M hM C hC hc P hP
  linarith [(hM C hC hc P hP).2]

end ErdosSwarm.Erdos530Marginal
