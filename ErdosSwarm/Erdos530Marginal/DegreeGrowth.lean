import ErdosSwarm.Erdos530Marginal.TriangleCount

/-!
# Erdős #530 P9fz: the degree bound may grow faster than `K`

`CliqueGrowth.lean` fixes `C` and lets the clique bound `r` grow with `K`. Its condition `GrowthOK`
depends on `r` and `C` only through `k = (r + 1) (16 C + 1)`, so the growth can also go to the
degree bound `C K`.

* `eventually_growthOK_of_le`: for every large `K`, `GrowthOK r C K` holds for all `r` and `C` with
  `4 k log log K ≤ log K`.
* `eventually_growthOK_degree`: for a fixed `r`, this allows `C = ⌊log K / (128 (r + 1) log log K)⌋`.
* `mul_card_high_le_sum_degree`: the vertices of degree above `D` are at most the degree sum
  over `D`.
* `limsup_le_of_deletion_triangles_degree`: in the conditional `1/√2` bound, deletions are needed
  only for final leaves with more than `η_K ε_K m / 2` sites of degree above
  `K ⌊log K / (256 log log K)⌋`, or with more than `K η_K ε_K m / 96` triangles.
* `limsup_le_of_few_edges_triangles`: if, for infinitely many `K`, every final leaf has degree sum
  at most `K ⌊log K / (256 log log K)⌋ η_K ε_K m / 2` and at most `K η_K ε_K m / 96` triangles, then
  `limsup ℓ(N)/√N ≤ 1/√2`.

The hypothesis of the last theorem is false for every `K`: blocks of cliques give final leaves with
more edges and triangles (`DenseLeaf.lean`, P9gc), so that theorem gives no bound. The deletion
hypothesis remains open. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- **The growth condition for all `r` and `C` at once.** For every large `K`, `GrowthOK r C K`
holds whenever `4 (r + 1) (16 C + 1) log log K ≤ log K`. -/
theorem eventually_growthOK_of_le : ∀ᶠ K : ℕ in atTop, ∀ r C : ℕ,
    4 * (((r : ℝ) + 1) * (16 * C + 1)) * Real.log (Real.log K) ≤ Real.log K → GrowthOK r C K := by
  have hL : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 14, hl.eventually_ge_atTop 4, eventually_gt_atTop 0]
    with K h1 h2 hK r C h
  simp only [Function.comp_apply] at h2
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log K := ⟨_, rfl⟩
  rw [← hLd] at h1 h2 h
  obtain ⟨l, hld⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  rw [← hld] at h2 h
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 1) * (16 * C + 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos _)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkl : 4 * (k : ℝ) * l ≤ L := by rw [hk]; push_cast; exact h
  have hkL : 16 * (k : ℝ) ≤ L := by nlinarith
  have hlog : Real.log (16 * k) ≤ l := hld ▸ Real.log_le_log (by positivity) hkL
  have h8 : Real.log 8 ≤ 7 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hmain : Real.log (8 * (16 * k) ^ (2 * k)) ≤ Real.log K := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, ← hLd]
    push_cast
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * k)
    linarith
  have := (Real.log_le_log_iff (by positivity) (by exact_mod_cast hK)).1 hmain
  unfold GrowthOK
  rw [← hk]
  exact_mod_cast this

/-- For a fixed clique bound `r`, degrees up to `K ⌊log K / (128 (r + 1) log log K)⌋` are allowed for
every large `K`. -/
theorem eventually_growthOK_degree (r : ℕ) : ∀ᶠ K : ℕ in atTop,
    GrowthOK r ⌊Real.log K / (128 * (r + 1) * Real.log (Real.log K))⌋₊ K := by
  have hL : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hL
  have ho := hL.eventually (Real.isLittleO_log_id_atTop.bound
    (by positivity : (0 : ℝ) < 1 / (8 * ((r : ℝ) + 1))))
  filter_upwards [eventually_growthOK_of_le, hL.eventually_ge_atTop 1, hl.eventually_ge_atTop 1, ho]
    with K h h1 h2 h3
  simp only [Function.comp_apply] at h2
  refine h _ _ ?_
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log K := ⟨_, rfl⟩
  rw [← hLd] at h1 h2 h3 ⊢
  obtain ⟨l, hld⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  rw [← hld] at h2 h3 ⊢
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have h3' : 8 * ((r : ℝ) + 1) * l ≤ L := by
    simp only [id, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hL0] at h3
    rwa [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at h3
  have hC := Nat.floor_le (by positivity : 0 ≤ L / (128 * ((r : ℝ) + 1) * l))
  rw [le_div_iff₀ (by positivity)] at hC
  linarith

/-- The vertices of degree above `D` in `G[Z]` number at most the degree sum divided by `D`. -/
theorem mul_card_high_le_sum_degree (G : SimpleGraph V) (Z : Finset V) (D : ℕ) :
    D * (Z.filter fun v => D < (Z.filter (G.Adj v)).card).card ≤
      ∑ v ∈ Z, (Z.filter (G.Adj v)).card := by
  calc D * (Z.filter fun v => D < (Z.filter (G.Adj v)).card).card
      = ∑ _v ∈ Z.filter fun v => D < (Z.filter (G.Adj v)).card, D := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ Z.filter fun v => D < (Z.filter (G.Adj v)).card, (Z.filter (G.Adj v)).card :=
        sum_le_sum fun v hv => (mem_filter.1 hv).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- The degree factor `⌊log K / (256 log log K)⌋`. It tends to infinity with `K`
(`tendsto_degreeFactor`). -/
noncomputable def degreeFactor (K : ℕ) : ℕ := ⌊Real.log K / (256 * Real.log (Real.log K))⌋₊

theorem tendsto_degreeFactor : Tendsto degreeFactor atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    exact h2.inv_tendsto_nhdsGT_zero.congr fun x => by simp [inv_div]
  have h3 := (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
    (by norm_num : (0 : ℝ) < 256)
  refine tendsto_nat_floor_atTop.comp (h3.congr fun K => ?_)
  simp only [Function.comp_apply]
  rw [div_div, mul_comm]

theorem eventually_growthOK_degreeFactor : ∀ᶠ K : ℕ in atTop, GrowthOK 1 (degreeFactor K) K :=
  (eventually_growthOK_degree 1).mono fun K hK => by
    have e : (128 : ℝ) * ((1 : ℕ) + 1) = 256 := by norm_num
    rwa [e] at hK

/-- **Degrees of order `K log K / log log K`.** `limsup_le_of_deletion_triangles` for `r_K = 1` and
`C_K = ⌊log K / (256 log log K)⌋`: only final leaves with more than `η_K ε_K m / 2` live sites of
degree above `C_K K`, or with more than `K η_K ε_K m / 96` triangles, matter. The hypothesis is
open. -/
theorem limsup_le_of_deletion_triangles_degree {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ManyTrianglesOrHigh 1 (degreeFactor K) K (η K * (ε K * m M)) P.graph P.live →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 :=
  limsup_le_of_deletion_triangles (r := fun _ => 1) (.of_forall fun _ => one_pos)
    eventually_growthOK_degreeFactor hε ha hη hlim halim hηlim h

/-- **Few edges and few triangles suffice.** Let `ε_K / √K → 0` and `η_K → 0`, both positive, and
`C_K = ⌊log K / (256 log log K)⌋`. If, for infinitely many `K`, every final leaf has degree sum at
most `C_K K η_K ε_K m / 2` and at most `K η_K ε_K m / 96` triangles, then
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is false for every `K`: blocks of cliques give final leaves
with more edges and triangles (`not_forall_few_triangles` in `DenseLeaf.lean`), so this gives no
bound. -/
theorem limsup_le_of_few_edges_triangles {ε : ℕ → ℝ} {η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (hη : ∀ K, 0 < η K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * (∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ)) ≤
          (degreeFactor K : ℝ) * K * (η K * (ε K * m M)) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤ (K : ℝ) * (η K * (ε K * m M))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_few_triangles (r := fun _ => 1) (.of_forall fun _ => one_pos)
    eventually_growthOK_degreeFactor hε hη hlim hηlim
    ((h.and_eventually ((tendsto_degreeFactor.eventually_gt_atTop 0).and
      (eventually_gt_atTop 0))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hC0, hK0⟩ := hK
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  obtain ⟨h1, h2⟩ := hM C hC hcard P hP
  refine ⟨?_, by rwa [Nat.cast_one, mul_one]⟩
  have hD : (0 : ℝ) < (degreeFactor K : ℝ) * K := by positivity
  have h3 : (degreeFactor K : ℝ) * K * ((P.live.filter fun v =>
      degreeFactor K * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤
      ∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ) := by
    exact_mod_cast mul_card_high_le_sum_degree P.graph P.live (degreeFactor K * K)
  refine le_of_mul_le_mul_left ?_ hD
  linarith

end ErdosSwarm.Erdos530Marginal
