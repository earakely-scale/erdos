import ErdosSwarm.Erdos530Marginal.ConditionalDeletion
import ErdosSwarm.Erdos530Marginal.HPerfectMarginals
import ErdosSwarm.Erdos530Replication

/-!
# Erdős #530 P9ei: at small retention only the clique rows matter

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/CONDITIONAL.md`, fact (H), Theorem 1.

Every marginal of a selection rule at retention `b` satisfies `p_v ≤ b`, so the point `p² / c`,
`c = b / (2 - b)`, has all coordinates at most `b (2 - b)`. A row of the stable-set polytope other
than a clique row is therefore needed only if it can fail inside the small box `[0, b (2 - b)]^V`.
`CliqueTight δ G` says that inside `[0, δ]^V` the clique rows cut out the stable-set polytope.

* `HPerfect.cliqueTight`: h-perfect graphs are `2/5`-clique-tight. An odd cycle on `n ≥ 5` vertices
  has `2n/5 ≤ (n - 1)/2`.
* `cliqueTight_of_coloring`: an `r`-colourable finite graph is `1/r`-clique-tight.
* `cliqueTight_of_card_le`, `card_mul_le_of_not_cliqueTight`: a graph that is not `1/r`-clique-tight
  has more than `r` vertices, so `U` contains at most `|U| / (r + 1)` disjoint ones.
* `sum_sq_marg_cliqueTight`: if `G[Y]` is `δ`-clique-tight and `b (2 - b) ≤ δ`, `b = 1/K`, then
  `∑_{v ∈ Y} w_v p_v² ≤ b / (2 - b) · α_w(G[Y])`.
* `oddCycleValue_of_le`: `OddCycleValue b` holds as soon as `b (2 - b) ≤ 2/5`, so for `b ≤ 1/5`.
* `limsup_le_of_deletion_cliqueTight_box`: if for infinitely many `K` every final leaf becomes
  `b (2 - b)`-clique-tight, `b = 1/K`, after deleting `ε_K m` vertices, and `ε_K / √K → 0`, then
  `limsup ℓ(N)/√N ≤ 1/√2`. `limsup_le_of_deletion_cliqueTight` has one fixed `δ > 0` and `ε`.
  `limsup_le_of_deletion_hPerfect` is the h-perfect case, with no hypothesis on odd cycles.

**Not Lean-checked:** the deletion hypothesis itself, which is open. No unconditional bound for
Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
variable {V : Type*}

/-- Inside the box `[0, δ]^V` the clique rows cut out the stable-set polytope. -/
def CliqueTight (δ : ℚ) (G : SimpleGraph V) : Prop :=
  ∀ x : V → ℚ, (∀ v, 0 ≤ x v) → (∀ v, x v ≤ δ) →
    (∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1) → x ∈ stab G

/-- The clique rows cut out the stable-set polytope inside `[0, δ]^V` up to the factor `a`. -/
def ApproxCliqueTight (δ a : ℚ) (G : SimpleGraph V) : Prop :=
  ∀ x : V → ℚ, (∀ v, 0 ≤ x v) → (∀ v, x v ≤ δ) →
    (∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1) → (fun v => x v / a) ∈ stab G

lemma approxCliqueTight_one {δ : ℚ} {G : SimpleGraph V} :
    ApproxCliqueTight δ 1 G ↔ CliqueTight δ G := by
  simp [ApproxCliqueTight, CliqueTight]

lemma CliqueTight.mono {δ δ' : ℚ} {G : SimpleGraph V} (h : CliqueTight δ G) (hδ : δ' ≤ δ) :
    CliqueTight δ' G := fun x h0 h1 h2 => h x h0 (fun v => (h1 v).trans hδ) h2

/-- h-perfect graphs are `2/5`-clique-tight. -/
theorem HPerfect.cliqueTight {G : SimpleGraph V} (hG : HPerfect G) : CliqueTight (2 / 5) G := by
  classical
  refine fun x h0 h1 h2 => hG x ⟨h0, h2, fun v c hc ho => ?_⟩
  have h3 := hc.three_le_length
  have hlen : c.support.tail.length = c.length := by simp
  rcases (show c.length = 3 ∨ 5 ≤ c.length by obtain ⟨k, hk⟩ := ho; omega) with h | h
  · have hcl : G.IsClique (c.support.tail.toFinset : Set V) := by
      cases c with
      | nil => simp at h
      | cons a c =>
        cases c with
        | nil => simp at h
        | cons b c =>
          cases c with
          | nil => simp at h
          | cons d c =>
            cases c with
            | nil =>
              intro s hs t ht hst
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.coe_toFinset,
                List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hs ht
              rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hst
                | assumption
                | (apply SimpleGraph.Adj.symm; assumption)
            | cons e c => simp at h
    have := h2 _ hcl
    rw [List.sum_toFinset _ hc.support_nodup] at this
    rw [h]
    exact this.trans_eq (by norm_num)
  · have hb : (c.support.tail.map x).sum ≤ c.length * (2 / 5 : ℚ) := by
      have := List.sum_le_card_nsmul (c.support.tail.map x) (2 / 5 : ℚ) (by
        intro y hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.1 hy
        exact h1 v)
      rwa [List.length_map, hlen, nsmul_eq_mul] at this
    have h5 : (5 : ℚ) ≤ c.length := by exact_mod_cast h
    linarith

/-- An `r`-colourable finite graph is `1/r`-clique-tight: the constant point `1/r` is an average
of the indicators of the colour classes. -/
theorem cliqueTight_of_coloring [Finite V] {G : SimpleGraph V} {r : ℕ} (hr : 0 < r)
    (C : G.Coloring (Fin r)) : CliqueTight (1 / (r : ℚ)) G := by
  classical
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  refine fun x h0 h1 _ => mem_stab_of_le (y := fun _ => 1 / (r : ℚ)) ?_ h0 h1
  have h := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
    (t := (univ : Finset (Fin r))) (w := fun _ => 1 / (r : ℚ))
    (z := fun i => (C.colorClass i).indicator 1) (fun _ _ => by positivity)
    (by simp [hr'.ne']) fun i _ => subset_convexHull ℚ _ ⟨C.colorClass i, fun u hu v hv _ hadj =>
      C.valid hadj ((show C u = i from hu).trans (show C v = i from hv).symm), rfl⟩
  refine (congrArg (· ∈ stab G) (funext fun v => ?_)).mpr h
  have e : ∀ i, (C.colorClass i).indicator (1 : V → ℚ) v = if C v = i then 1 else 0 := fun i => by
    rw [Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  simp [Finset.sum_apply, e]

/-- A graph on at most `r` vertices is `1/r`-clique-tight. -/
theorem cliqueTight_of_card_le [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 0 < r)
    (h : Fintype.card V ≤ r) : CliqueTight (1 / (r : ℚ)) G :=
  cliqueTight_of_coloring hr ((G.colorable_of_fintype.mono h).some)

/-- Disjoint vertex sets that are not `1/r`-clique-tight have more than `r` vertices each, so
there are at most `|U| / (r + 1)` of them in `U`. -/
theorem card_mul_le_of_not_cliqueTight {G : SimpleGraph V} {r : ℕ} (hr : 0 < r) {U : Finset V}
    {F : Finset (Finset V)} (hU : ∀ Y ∈ F, Y ⊆ U)
    (hd : (F : Set (Finset V)).PairwiseDisjoint id)
    (hF : ∀ Y ∈ F, ¬ CliqueTight (1 / (r : ℚ)) (G.induce (Y : Set V))) :
    F.card * (r + 1) ≤ U.card := by
  classical
  calc F.card * (r + 1) ≤ ∑ Y ∈ F, Y.card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun Y hY => ?_
        by_contra h
        exact hF Y hY (cliqueTight_of_card_le _ hr (by simp; omega))
    _ = (F.biUnion id).card := (card_biUnion hd).symm
    _ ≤ U.card := card_le_card (biUnion_subset.2 hU)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- The odd-cycle value at small retention, from `p_v ≤ b` alone. -/
theorem oddCycleValue_of_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb : b * (2 - b) ≤ 2 / 5) :
    OddCycleValue b := by
  intro k hk sel hsel
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : ∑ v ∈ range (2 * k + 1), marg (range (2 * k + 1)) b sel v ^ 2 ≤ (2 * k + 1) * b ^ 2 := by
    refine (sum_le_card_nsmul _ _ (b ^ 2) fun v hv => ?_).trans_eq (by simp)
    obtain ⟨h0, h1⟩ := marg_mem_Icc hsel hb0 hb1 hv
    exact pow_le_pow_left₀ h0 h1 2
  refine h.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have h1 : (2 * (k : ℝ) + 1) * (b * (2 - b)) ≤ k := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hb0]

/-- **Marginals on approximately clique-tight graphs** have `a` times the clique value at small
retention. -/
theorem sum_sq_marg_approxCliqueTight {G : SimpleGraph ℕ} {U Y : Finset ℕ} (hYU : Y ⊆ U)
    {δ a : ℚ} (ha : 0 < a) (hG : ApproxCliqueTight δ a (G.induce (Y : Set ℕ))) {K : ℕ}
    (hK : 2 ≤ K) (hδ : (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) ≤ δ) {sel : Finset ℕ → Finset ℕ}
    (hsel : Selection G U sel) (w : ℕ → ℕ) :
    ∑ v ∈ Y, (w v : ℝ) * marg U (1 / (K : ℝ)) sel v ^ 2 ≤
      a * ((1 / (K : ℝ)) / (2 - 1 / (K : ℝ))) * alphaW G w Y := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set b : ℝ := 1 / (K : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by
    rw [hb, div_lt_one (by linarith)]
    linarith
  set bq : ℚ := 1 / (K : ℚ) with hbq'
  have hbq : (bq : ℝ) = b := by rw [hb, hbq']; push_cast; rfl
  have hbq0 : 0 < bq := by exact_mod_cast hbq ▸ hb0
  have hbq1 : bq < 1 := by exact_mod_cast hbq ▸ hb1
  set c : ℝ := b / (2 - b) with hc
  have hc0 : 0 < c := div_pos hb0 (by linarith)
  set cq : ℚ := bq / (2 - bq) with hcq'
  have hcq : (cq : ℝ) = c := by rw [hc, hcq', ← hbq]; push_cast; rfl
  have hcq0 : 0 < cq := div_pos hbq0 (by linarith)
  have hp : ∀ v, ∃ p : ℚ, (p : ℝ) = marg U b sel v := fun v => by
    rw [← hbq]
    exact exists_rat_marg U _ sel v
  choose p hp using hp
  have hx := hG (fun v => p v ^ 2 / cq) (fun v => by positivity) (fun v => by
      obtain ⟨h0, h1⟩ := marg_mem_Icc hsel hb0.le hb1.le (hYU v.2)
      rw [← hp] at h0 h1
      rw [← hbq] at h1
      have h0' : 0 ≤ p v := by exact_mod_cast h0
      have h1' : p v ≤ bq := by exact_mod_cast h1
      refine le_trans ?_ hδ
      rw [div_le_iff₀ hcq0]
      have e : bq * (2 - bq) * cq = bq ^ 2 := by
        have : 2 - bq ≠ 0 := by linarith
        rw [hcq']
        field_simp
      rw [e]
      exact pow_le_pow_left₀ h0' h1' 2) (fun A hA => by
      rw [← sum_div, div_le_one hcq0, ← Rat.cast_le (K := ℝ), hcq]
      push_cast
      simp only [hp]
      have := sum_sq_marg_clique (K := A.map (Function.Embedding.subtype _)) (b := b)
        (fun v hv => by
          obtain ⟨a, _, rfl⟩ := mem_map.1 hv
          exact hYU a.2)
        (by
          intro a ha b hb hab
          obtain ⟨a, ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
          obtain ⟨d, hd', rfl⟩ := mem_map.1 (mem_coe.1 hb)
          exact hA ha' hd' fun e => hab (by rw [e])) hsel hb0 hb1
      rwa [sum_map] at this)
  have h' : (∑ v : ↥(Y : Set ℕ), (w v : ℝ) * (marg U b sel v ^ 2 / c / a)) ≤
      alphaW G w Y := by
    have := (Rat.cast_le (K := ℝ)).2 (sum_le_alphaW w hx)
    push_cast at this
    simp only [hp, hcq] at this
    exact this
  rw [sum_subtype Y (p := (· ∈ (Y : Set ℕ))) (fun _ => Iff.rfl)]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e : ∑ v : ↥(Y : Set ℕ), (w v : ℝ) * marg U b sel v ^ 2 =
      a * c * ∑ v : ↥(Y : Set ℕ), (w v : ℝ) * (marg U b sel v ^ 2 / c / a) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    field_simp
  exact e.trans_le (mul_le_mul_of_nonneg_left h' (by positivity))

/-- **Marginals on clique-tight graphs have the clique value** at small retention. -/
theorem sum_sq_marg_cliqueTight {G : SimpleGraph ℕ} {U Y : Finset ℕ} (hYU : Y ⊆ U) {δ : ℚ}
    (hG : CliqueTight δ (G.induce (Y : Set ℕ))) {K : ℕ} (hK : 2 ≤ K)
    (hδ : (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) ≤ δ) {sel : Finset ℕ → Finset ℕ}
    (hsel : Selection G U sel) (w : ℕ → ℕ) :
    ∑ v ∈ Y, (w v : ℝ) * marg U (1 / (K : ℝ)) sel v ^ 2 ≤
      (1 / (K : ℝ)) / (2 - 1 / (K : ℝ)) * alphaW G w Y := by
  simpa using sum_sq_marg_approxCliqueTight hYU one_pos (approxCliqueTight_one.2 hG) hK hδ hsel w

/-- **Conditional theorem.** Suppose that, for infinitely many `K`, every final leaf becomes
clique-tight in the box of side `b (2 - b)`, `b = 1/K`, after deleting `ε_K m` vertices, where
`ε_K / √K → 0`. Then `limsup ℓ(N)/√N ≤ 1/√2`. -/
theorem limsup_le_of_deletion_cliqueTight_box {ε : ℕ → ℝ} (hε : ∀ K, 0 ≤ ε K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_forall_gt fun c hc => ?_
  have h1 : Tendsto (fun K : ℕ => 1 / Real.sqrt (2 - 1 / (K : ℝ))) atTop
      (𝓝 (1 / Real.sqrt 2)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2 |>.sqrt
    rw [sub_zero] at this
    exact tendsto_const_nhds.div this (by positivity)
  have h3 := h1.add hlim
  rw [add_zero] at h3
  obtain ⟨K, hK, hK2, hKc⟩ := (h.and_eventually
    ((eventually_ge_atTop 2).and (h3.eventually (gt_mem_nhds hc)))).exists
  refine eventually_atTop.mp (eventually_ell_lt_of_deletion hK2 (hε K) hKc fun A hA => ?_)
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP
  exact ⟨X, hX, hXc, fun sel hsel w => sum_sq_marg_cliqueTight sdiff_subset hp hK2 le_rfl hsel w⟩

/-- The same with one fixed box `[0, δ]^V`, `δ > 0`, and one fixed `ε`. -/
theorem limsup_le_of_deletion_cliqueTight {ε : ℝ} (hε : 0 ≤ ε) {δ : ℚ} (hδ : 0 < δ)
    (h : ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          CliqueTight δ (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / δ)
  refine limsup_le_of_deletion_cliqueTight_box (ε := fun _ => ε) (fun _ => hε)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    (((eventually_ge_atTop (max 1 K₀)).mono fun K hK A hA => ?_).frequently)
  have hK0 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKδ : (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) ≤ δ := by
    have h1 : 2 / δ < K := hK₀.trans_le (by exact_mod_cast (le_max_right _ _).trans hK)
    have h2 : 2 / (K : ℚ) < δ := by
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ hK0]
      linarith
    have h3 : (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) = 2 / K - (1 / (K : ℚ)) ^ 2 := by ring
    rw [h3]
    nlinarith [sq_nonneg (1 / (K : ℚ))]
  filter_upwards [h A hA] with M hM C hC hcard P hP
  obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP
  exact ⟨X, hX, hXc, hp.mono hKδ⟩

/-- The h-perfect case, with no hypothesis on odd cycles. -/
theorem limsup_le_of_deletion_hPerfect {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          HPerfect (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_cliqueTight hε (δ := 2 / 5) (by norm_num) fun A hA => ?_
  filter_upwards [h A hA] with M hM C hC hcard P hP
  obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP
  exact ⟨X, hX, hXc, hp.cliqueTight⟩

end ErdosSwarm.Erdos530Marginal
