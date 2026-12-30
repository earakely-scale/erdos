import ErdosSwarm.Erdos530Marginal.TrianglePower
import ErdosSwarm.Erdos530Marginal.DegreeGrowth

/-!
# Erdős #530 P9gb: growing degrees and more triangles at the same time

`TrianglePower.lean` gives failing sites many triangles, but for a fixed degree constant `C`.
`DegreeGrowth.lean` lets `C` grow with `K`, but asks only for `K / 16` triangles. Our sufficient
condition for `PowerOK q C K` depends on `q ≥ 1` and `C ≥ 0` only through the product
`(16 C + 1) log (16 q)`, so both can grow.

* `powerOK_of_le`: `PowerOK q C K` holds if `q ≥ 1` and `16 (16 q) ^ (4 (16 C + 1)) ≤ K`.
* `eventually_powerOK_of_le`: for every large `K`, it holds for all `q ≥ 1` and `C` with
  `8 (16 C + 1) log (16 q) ≤ log K`.
* `eventually_powerOK_degreeFactor`: this allows `C = ⌊log K / (256 log log K)⌋`, the degree factor of
  `DegreeGrowth.lean`, with `q = ⌊log K⌋`.
* `eventually_powerOK_sqrt`: it also allows `C = ⌊√(log K) / 16⌋` with `q = ⌊exp (√(log K) / 16)⌋`.
* `limsup_le_of_deletion_triangles_powerOK`: the conditional `1/√2` bound of `TrianglePower.lean` for
  any `q_K` and `C_K` with `PowerOK q_K C_K K`.
* `limsup_le_of_few_edges_triangles_log`: if, for infinitely many `K`, every final leaf has degree sum
  at most `K ⌊log K / (256 log log K)⌋ η_K ε_K m / 2` and at most `K ⌊log K⌋ η_K ε_K m / 96` triangles,
  then `limsup ℓ(N)/√N ≤ 1/√2`. `DegreeGrowth.lean` has this without the factor `⌊log K⌋`.

The hypothesis of the last theorem is false for every `K`: final leaves made of cliques have more
triangles (P9gc), so that theorem gives no bound. The deletion hypothesis is open.
The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Filter

/-- An explicit sufficient condition for `PowerOK q C K`. -/
theorem powerOK_of_le {q C K : ℕ} (hq : 0 < q) (h : 16 * (16 * q) ^ (4 * (16 * C + 1)) ≤ K) :
    PowerOK q C K := by
  refine ⟨hq, Nat.clog 2 (8 * q), Nat.le_pow_clog (by norm_num) _, ?_⟩
  set r := Nat.clog 2 (8 * q) with hr
  have hr2 : 2 ^ r ≤ 16 * q := by
    have h1 : 2 ^ r.pred < 8 * q := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2 : 0 < r := Nat.clog_pos (by norm_num) (by omega)
    have h3 : 2 ^ r = 2 * 2 ^ r.pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  have h1 : 2 ^ (4 * r * (16 * C + 1)) ≤ (16 * q) ^ (4 * (16 * C + 1)) := by
    calc 2 ^ (4 * r * (16 * C + 1)) = (2 ^ r) ^ (4 * (16 * C + 1)) := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left hr2 _
  have h2 : 1 ≤ (16 * q) ^ (4 * (16 * C + 1)) := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The condition on the constants for all `q` and `C` at once.** For every large `K`,
`PowerOK q C K` holds whenever `q ≥ 1` and `8 (16 C + 1) log (16 q) ≤ log K`. -/
theorem eventually_powerOK_of_le : ∀ᶠ K : ℕ in atTop, ∀ q C : ℕ, 0 < q →
    8 * (16 * (C : ℝ) + 1) * Real.log (16 * q) ≤ Real.log K → PowerOK q C K := by
  have hL : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop (2 * Real.log 16), eventually_gt_atTop 0]
    with K h1 hK q C hq h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmain : Real.log (16 * (16 * q) ^ (4 * (16 * C + 1))) ≤ Real.log K := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have := (Real.log_le_log_iff (by positivity) (by exact_mod_cast hK)).1 hmain
  exact powerOK_of_le hq (by exact_mod_cast this)

/-- For large `K`, the degree factor `C = ⌊√(log K) / 16⌋` and `q = ⌊exp (√(log K) / 16)⌋` are
allowed together. -/
theorem eventually_powerOK_sqrt : ∀ᶠ K : ℕ in atTop,
    PowerOK ⌊Real.exp (Real.sqrt (Real.log K) / 16)⌋₊ ⌊Real.sqrt (Real.log K) / 16⌋₊ K := by
  have hL : Tendsto (fun K : ℕ => Real.sqrt (Real.log K)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_powerOK_of_le, hL.eventually_ge_atTop 64] with K h hs
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt (Real.log K) := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have hss : s * s = Real.log K := by
    rw [hsd]
    exact Real.mul_self_sqrt (Real.sqrt_pos.1 (hsd ▸ by linarith)).le
  have hq : 0 < ⌊Real.exp (s / 16)⌋₊ := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  refine h _ _ hq ?_
  have hq' : (0 : ℝ) < ⌊Real.exp (s / 16)⌋₊ := by exact_mod_cast hq
  have hC := Nat.floor_le (by linarith : 0 ≤ s / 16)
  have h16 : Real.log 16 ≤ 3 := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log (16 * ⌊Real.exp (s / 16)⌋₊) ≤ 3 + s / 16 := by
    rw [Real.log_mul (by norm_num) hq'.ne']
    have := Real.log_le_log hq' (Nat.floor_le (Real.exp_pos _).le)
    rw [Real.log_exp] at this
    linarith
  calc 8 * (16 * (⌊s / 16⌋₊ : ℝ) + 1) * Real.log (16 * ⌊Real.exp (s / 16)⌋₊)
      ≤ 8 * (s + 1) * (3 + s / 16) := by
        refine mul_le_mul (by linarith) hlog (Real.log_nonneg ?_) (by linarith)
        have : (1 : ℝ) ≤ ⌊Real.exp (s / 16)⌋₊ := by exact_mod_cast hq
        linarith
    _ ≤ s * s := by nlinarith
    _ = _ := hss

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- For large `K`, the degree factor `⌊log K / (256 log log K)⌋` is allowed together with
`q = ⌊log K⌋`. -/
theorem eventually_powerOK_degreeFactor : ∀ᶠ K : ℕ in atTop,
    PowerOK ⌊Real.log K⌋₊ (degreeFactor K) K := by
  have hL : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hL
  have ho := hL.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 64))
  filter_upwards [eventually_powerOK_of_le, hL.eventually_ge_atTop 1, hl.eventually_ge_atTop 12, ho]
    with K h h1 h2 h3
  simp only [Function.comp_apply] at h2
  unfold degreeFactor
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log K := ⟨_, rfl⟩
  rw [← hLd] at h h1 h2 h3 ⊢
  obtain ⟨l, hld⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  rw [← hld] at h2 h3 ⊢
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have h3' : 64 * l ≤ L := by
    simp only [id, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hL0] at h3
    linarith
  have hq : 0 < ⌊L⌋₊ := Nat.floor_pos.2 h1
  have hq' : (0 : ℝ) < ⌊L⌋₊ := by exact_mod_cast hq
  refine h _ _ hq ?_
  have h16 : Real.log 16 ≤ 3 := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log (16 * ⌊L⌋₊) ≤ 5 / 4 * l := by
    rw [Real.log_mul (by norm_num) hq'.ne']
    have := Real.log_le_log hq' (Nat.floor_le hL0.le)
    linarith
  have hC := Nat.floor_le (by positivity : 0 ≤ L / (256 * l))
  rw [le_div_iff₀ (by positivity)] at hC
  calc 8 * (16 * (⌊L / (256 * l)⌋₊ : ℝ) + 1) * Real.log (16 * ⌊L⌋₊)
      ≤ 8 * (16 * (⌊L / (256 * l)⌋₊ : ℝ) + 1) * (5 / 4 * l) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ L := by linarith

/-- **Many failing sites force many triangles or many high degrees.** If `PowerOK q C K`, `a ≥ 3/4`
and more than `t` vertices fail the occupancy condition for `(b (2 - b), a)`, `b = 1/K`, then more than
`t / 2` vertices have degree above `C K`, or `G[Z]` has more than `K q t / 96` triangles. -/
theorem manyTrianglesOrHigh_of_lt_card_occupancyExcess (G : SimpleGraph ℕ) (Z : Finset ℕ)
    {q C K : ℕ} {a : ℚ} (h : PowerOK q C K) (ha : 3 / 4 ≤ a) {t : ℝ}
    (ht : t < (occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z).card) :
    ManyTrianglesOrHigh q C K t G Z := by
  have hK : 0 < K := by
    obtain ⟨-, r, -, hrK⟩ := h
    exact lt_of_lt_of_le (by positivity) hrK
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hKq : (0 : ℝ) < (K : ℝ) * q := mul_pos (by exact_mod_cast hK) (by exact_mod_cast h.1)
  have h3 : (K : ℝ) * q *
      ((occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z).card : ℝ) ≤
      (K : ℝ) * q * ((Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card : ℝ) +
        48 * ((triangles G Z).card : ℝ) := by
    exact_mod_cast mul_card_occupancyExcess_le G Z h ha
  have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h1) hKq.le
  have h5 := mul_lt_mul_of_pos_left ht hKq
  linarith [not_lt.1 h2]

/-- **The conditional bound for any admissible `q_K` and `C_K`.** Let `PowerOK q_K C_K K` hold for
every large `K`, and let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, all positive. Suppose that, for
infinitely many `K`, the following holds for every final leaf with more than `η_K ε_K m / 2` live sites
of degree above `C_K K`, or with more than `K q_K η_K ε_K m / 96` triangles of live sites: for each
weighting `0 ≤ w ≤ 1` of the live sites of total at least `ε_K m`, some set `X` of live sites carries
at most an `η_K`-fraction of the weight, and the graph without `X` is `(b (2 - b), a_K)`-clique-tight,
`b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_triangles_powerOK {q C₀ : ℕ → ℕ} {ε : ℕ → ℝ} {a η : ℕ → ℚ}
    (hq : ∀ᶠ K in atTop, PowerOK (q K) (C₀ K) K)
    (hε : ∀ K, 0 < ε K) (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ManyTrianglesOrHigh (q K) (C₀ K) K (η K * (ε K * m M)) P.graph P.live →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_occupancy hε ha hη hlim halim hηlim
    ((h.and_eventually (hq.and (halim.eventually
      (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hq, haK⟩ := hK
  have haK' : (3 / 4 : ℚ) < a K := by
    have : (((3 / 4 : ℚ)) : ℝ) < a K := by push_cast; exact haK
    exact_mod_cast this
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB _ h2
  refine hM C hC hcard P hP
    (manyTrianglesOrHigh_of_lt_card_occupancyExcess P.graph P.live hq haK'.le ?_) w hw0 hw1 hwB
  have hη' : (0 : ℝ) ≤ η K := by exact_mod_cast (hη K).le
  calc (η K : ℝ) * (ε K * m M) ≤ η K * ∑ v ∈ P.live, w v := mul_le_mul_of_nonneg_left hwB hη'
    _ < _ := h2
    _ ≤ ∑ _v ∈ occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, (1 : ℝ) :=
        sum_le_sum fun v _ => hw1 v
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- **Few edges, and `log K` times more triangles than in `limsup_le_of_few_edges_triangles`.** Let
`ε_K / √K → 0` and `η_K → 0`, both positive, and `C_K = ⌊log K / (256 log log K)⌋`. If, for infinitely
many `K`, every final leaf has degree sum at most `C_K K η_K ε_K m / 2` and at most
`K ⌊log K⌋ η_K ε_K m / 96` triangles, then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is false
for every `K` (P9gc), so this gives no bound. -/
theorem limsup_le_of_few_edges_triangles_log {ε : ℕ → ℝ} {η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (hη : ∀ K, 0 < η K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * (∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ)) ≤
          (degreeFactor K : ℝ) * K * (η K * (ε K * m M)) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤
          (K : ℝ) * ⌊Real.log K⌋₊ * (η K * (ε K * m M))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_triangles_powerOK (a := fun _ => 1) eventually_powerOK_degreeFactor
    hε (fun _ => one_pos) hη hlim (by simp) hηlim
    ((h.and_eventually ((tendsto_degreeFactor.eventually_gt_atTop 0).and
      (eventually_gt_atTop 0))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hC0, hK0⟩ := hK
  filter_upwards [hK A hA] with M hM C hC hcard P hP hmany
  obtain ⟨h1, h2⟩ := hM C hC hcard P hP
  refine absurd hmany (not_or.2 ⟨not_lt.2 ?_, not_lt.2 h2⟩)
  have hD : (0 : ℝ) < (degreeFactor K : ℝ) * K := by positivity
  have h3 : (degreeFactor K : ℝ) * K * ((P.live.filter fun v =>
      degreeFactor K * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤
      ∑ v ∈ P.live, ((P.live.filter (P.graph.Adj v)).card : ℝ) := by
    exact_mod_cast mul_card_high_le_sum_degree P.graph P.live (degreeFactor K * K)
  refine le_of_mul_le_mul_left ?_ hD
  linarith

end ErdosSwarm.Erdos530Marginal
