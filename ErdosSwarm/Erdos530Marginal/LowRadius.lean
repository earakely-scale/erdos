import ErdosSwarm.Erdos530Marginal.RandomDeletion

/-!
# Erdős #530 P9fn: only sets with components of logarithmic radius matter

Region growing shows that the weighted deletion hypothesis of `RandomDeletion.lean` is needed only
for sets of live sites whose components have radius `O(log m / η_K)`.

* `LowRadius G Y R`: every component of `G[Y]` has a centre at distance at most `R` from all of it.
* `exists_lowRadius`: if `2 |U| < (1 + η) ^ R`, then for every weighting `w ≥ 0` of positive total
  some `X ⊆ U` carries at most a `2 η`-fraction of `w` and leaves `LowRadius G (U \ X) R`.
* `limsup_le_of_deletion_lowRadius`: the resulting weaker form of the deletion hypothesis.

The hypothesis for sets of low radius is open. The radius grows with `m`, so graphs of logarithmic
diameter are not excluded. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The vertices of `H` that can be reached from `v` by at most `r` steps inside `H`. -/
noncomputable def reach (G : SimpleGraph V) (H : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 => reach G H v r ∪ H.filter fun u => ∃ w ∈ reach G H v r, G.Adj w u

/-- Every component of `G[Y]` has radius at most `R`. -/
def LowRadius (G : SimpleGraph V) (Y : Finset V) (R : ℕ) : Prop :=
  ∀ u : ↥(Y : Set V), ∃ v, (G.induce (Y : Set V)).Reachable v u ∧
    ∀ w, (G.induce (Y : Set V)).Reachable v w → (G.induce (Y : Set V)).dist v w ≤ R

section Reach
variable {G : SimpleGraph V} {H Y : Finset V} {v : V}

lemma reach_mono {r s : ℕ} (h : r ≤ s) : reach G H v r ⊆ reach G H v s := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans subset_union_left

lemma mem_reach_self (r : ℕ) : v ∈ reach G H v r :=
  reach_mono (Nat.zero_le r) (mem_singleton_self v)

lemma reach_subset (hv : v ∈ H) (r : ℕ) : reach G H v r ⊆ H := by
  induction r with
  | zero => exact singleton_subset_iff.2 hv
  | succ r ih => exact union_subset ih (filter_subset _ _)

/-- If no step leaves `Y` inside `H`, then reaching in `H` and in `Y` agree. -/
lemma reach_congr (hYH : Y ⊆ H) {r : ℕ}
    (h : ∀ w ∈ reach G Y v r, ∀ u ∈ H, G.Adj w u → u ∈ Y) {s : ℕ} (hs : s ≤ r + 1) :
    reach G H v s = reach G Y v s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [reach, reach, ih (by omega)]
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, w, hw, hwu⟩
      exact ⟨h w (reach_mono (by omega) hw) u hu hwu, w, hw, hwu⟩
    · rintro ⟨hu, h'⟩
      exact ⟨hYH hu, h'⟩

lemma reach_reach (hv : v ∈ H) (r : ℕ) {s : ℕ} (hs : s ≤ r) :
    reach G (reach G H v r) v s = reach G H v s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [reach, reach, ih (by omega)]
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, h'⟩
      exact ⟨reach_subset hv r hu, h'⟩
    · rintro ⟨hu, h'⟩
      exact ⟨reach_mono hs (mem_union_right _ (mem_filter.2 ⟨hu, h'⟩)), h'⟩

lemma exists_walk_of_mem_reach (hv : v ∈ Y) {r : ℕ} {u : V} (hu : u ∈ reach G Y v r)
    (huY : u ∈ Y) : ∃ p : (G.induce (Y : Set V)).Walk ⟨v, hv⟩ ⟨u, huY⟩, p.length ≤ r := by
  induction r generalizing u with
  | zero =>
    obtain rfl := mem_singleton.1 hu
    exact ⟨.nil, le_rfl⟩
  | succ r ih =>
    rcases mem_union.1 hu with hu | hu
    · obtain ⟨p, hp⟩ := ih hu huY
      exact ⟨p, by omega⟩
    · obtain ⟨-, w, hw, hwu⟩ := mem_filter.1 hu
      obtain ⟨p, hp⟩ := ih hw (reach_subset hv r hw)
      exact ⟨p.concat (induce_adj.2 hwu), by rw [Walk.length_concat]; omega⟩

/-- A criterion for low radius in terms of `reach`. -/
lemma lowRadius_of_reach {R : ℕ} (h : ∀ u ∈ Y, ∃ v ∈ Y, u ∈ reach G Y v R ∧
    reach G Y v (R + 1) ⊆ reach G Y v R) : LowRadius G Y R := by
  rintro ⟨u, hu⟩
  obtain ⟨v, hv, huv, hcl⟩ := h u hu
  obtain ⟨p, -⟩ := exists_walk_of_mem_reach hv huv hu
  refine ⟨⟨v, hv⟩, ⟨p⟩, fun w hw => ?_⟩
  have hmem : ∀ (x y : ↥(Y : Set V)), (G.induce (Y : Set V)).Walk x y →
      x.1 ∈ reach G Y v R → y.1 ∈ reach G Y v R := by
    intro x y q
    induction q with
    | nil => exact id
    | cons hxy _ ih =>
      exact fun hx => ih (hcl (mem_union_right _ (mem_filter.2 ⟨mem_coe.1 (Subtype.prop _), _, hx,
        induce_adj.1 hxy⟩)))
  obtain ⟨q⟩ := hw
  obtain ⟨p', hp'⟩ := exists_walk_of_mem_reach hv (hmem _ _ q (mem_reach_self R)) w.2
  exact (dist_le p').trans hp'

/-- **Region growing.** If the total weight is less than `(1 + η) ^ R` times the weight of `v`,
then some ball of radius `r < R` around `v` has a light boundary. -/
lemma exists_light_boundary {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {η : ℝ} (hη : 0 < η) {R : ℕ}
    (hv : v ∈ H) (hR : ∑ u ∈ H, w u < (1 + η) ^ R * w v) :
    ∃ r < R, ∑ u ∈ reach G H v (r + 1) \ reach G H v r, w u ≤ η * ∑ u ∈ reach G H v r, w u := by
  by_contra! hc
  have key : ∀ r ≤ R, (1 + η) ^ r * w v ≤ ∑ u ∈ reach G H v r, w u := by
    intro r
    induction r with
    | zero => intro _; simp [reach]
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hc r (by omega)
      have h3 := sum_sdiff (f := w) (reach_mono (G := G) (H := H) (v := v) (Nat.le_succ r))
      rw [pow_succ]
      nlinarith
  have h1 := key R le_rfl
  have h2 := sum_le_sum_of_subset_of_nonneg (reach_subset (G := G) hv R) fun u _ _ => hw u
  linarith

end Reach

/-- Region growing, repeated until every vertex is in a ball or in a boundary. -/
theorem exists_lowRadius_aux {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {η : ℝ}
    (hη : 0 < η) {R : ℕ} (H : Finset V) (hR : ∀ v ∈ H, ∑ u ∈ H, w u < (1 + η) ^ R * w v) :
    ∃ X ⊆ H, ∑ u ∈ X, w u ≤ η * ∑ u ∈ H, w u ∧ ∀ u ∈ H \ X, ∃ v ∈ H \ X,
      u ∈ reach G (H \ X) v R ∧ reach G (H \ X) v (R + 1) ⊆ reach G (H \ X) v R := by
  induction H using Finset.strongInduction with
  | H H ih =>
  rcases H.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  obtain ⟨r, hr, hlight⟩ := exists_light_boundary (G := G) hw hη hv (hR v hv)
  set B := reach G H v r with hB
  set B' := reach G H v (r + 1) with hB'
  have hBB' : B ⊆ B' := reach_mono (Nat.le_succ r)
  have hB'H : B' ⊆ H := reach_subset hv _
  have hvB : v ∈ B := mem_reach_self r
  obtain ⟨X, hXH, hX, hlow⟩ := ih (H \ B') (sdiff_ssubset hB'H ⟨v, hBB' hvB⟩) fun u hu =>
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun u _ _ => hw u).trans_lt
      (hR u (mem_sdiff.1 hu).1)
  have hXB' : Disjoint (B' \ B) X :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hXH disjoint_sdiff)
  -- the new set is the ball together with the old set, without edges between them
  have hset : H \ (B' \ B ∪ X) = B ∪ (H \ B') \ X := by
    ext u
    have a1 := @hBB' u
    have a2 := @hB'H u
    have a3 := @hXH u
    simp only [mem_sdiff, mem_union] at *
    tauto
  have hno : ∀ x ∈ B, ∀ y ∈ H, G.Adj x y → y ∈ B' := fun x hx y hy hxy =>
    mem_union_right _ (mem_filter.2 ⟨hy, x, hx, hxy⟩)
  refine ⟨B' \ B ∪ X, union_subset (sdiff_subset.trans hB'H) (hXH.trans sdiff_subset), ?_, ?_⟩
  · rw [sum_union hXB']
    have h1 := sum_sdiff (f := w) hB'H
    have h2 := sum_le_sum_of_subset_of_nonneg hBB' fun u _ _ => hw u
    nlinarith
  rw [hset]
  intro u hu
  rcases mem_union.1 hu with hu | hu
  · have hcB : ∀ s, reach G (B ∪ (H \ B') \ X) v s = reach G B v s := fun s => by
      refine reach_congr subset_union_left (r := s) (fun x hx y hy hxy => ?_) (Nat.le_succ s)
      rcases mem_union.1 hy with hy | hy
      · exact hy
      · have hy' := mem_sdiff.1 (mem_sdiff.1 hy).1
        exact absurd (hno x (reach_subset hvB s hx) y hy'.1 hxy) hy'.2
    have hall : B ⊆ reach G B v R := by
      have := reach_reach (G := G) hv r le_rfl
      rw [← hB] at this
      exact this.symm.subset.trans (reach_mono hr.le)
    refine ⟨v, mem_union_left _ hvB, ?_, ?_⟩
    · rw [hcB]; exact hall hu
    · rw [hcB, hcB]; exact (reach_subset hvB _).trans hall
  · obtain ⟨z, hz, huz, hcl⟩ := hlow u hu
    have hcX : ∀ s, reach G (B ∪ (H \ B') \ X) z s = reach G ((H \ B') \ X) z s := fun s => by
      refine reach_congr subset_union_right (r := s) (fun x hx y hy hxy => ?_) (Nat.le_succ s)
      rcases mem_union.1 hy with hy | hy
      · have hx' := mem_sdiff.1 (mem_sdiff.1 (reach_subset hz s hx)).1
        exact absurd (hno y hy x hx'.1 hxy.symm) hx'.2
      · exact hy
    refine ⟨z, mem_union_right _ hz, ?_, ?_⟩
    · rw [hcX]; exact huz
    · rw [hcX, hcX]; exact hcl

/-- **Light sets that leave low radius.** If `2 |U| < (1 + η) ^ R`, then for every weighting `w ≥ 0`
of positive total some `X ⊆ U` carries at most a `2 η`-fraction of `w`, and every component of
`G[U \ X]` has radius at most `R`. -/
theorem exists_lowRadius (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {η : ℝ}
    (hη : 0 < η) {R : ℕ} (U : Finset V) (hU : 0 < ∑ u ∈ U, w u)
    (hR : 2 * (U.card : ℝ) < (1 + η) ^ R) :
    ∃ X ⊆ U, ∑ u ∈ X, w u ≤ 2 * η * ∑ u ∈ U, w u ∧ LowRadius G (U \ X) R := by
  have hc : (0 : ℝ) < U.card := by
    rcases U.eq_empty_or_nonempty with rfl | h
    · simp at hU
    · exact_mod_cast h.card_pos
  set T := ∑ u ∈ U, w u with hT
  have hsum : ∑ u ∈ U, (w u + T / U.card) = 2 * T := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne', ← hT]
    ring
  have hT0 : 0 < T / U.card := div_pos hU hc
  obtain ⟨X, hXU, hX, hlow⟩ := exists_lowRadius_aux (G := G) (w := fun u => w u + T / U.card)
    (fun u => add_nonneg (hw u) hT0.le) hη (R := R) U fun v _ => by
      rw [hsum]
      have h1 : 2 * T = 2 * U.card * (T / U.card) := by field_simp
      have h2 := mul_lt_mul_of_pos_right hR hT0
      have h3 : 0 ≤ (1 + η) ^ R * w v := mul_nonneg (by positivity) (hw v)
      rw [mul_add]
      linarith
  refine ⟨X, hXU, ?_, lowRadius_of_reach hlow⟩
  rw [hsum] at hX
  have := sum_le_sum fun u (_ : u ∈ X) => le_add_of_nonneg_right (a := w u) hT0.le
  linarith

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- `3 log m / η` steps are enough for region growing in a graph with at most `A m` vertices. -/
lemma two_mul_lt_pow {A η m : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hm : 1 ≤ m) (hA : 2 * A < m) :
    2 * (A * m) < (1 + η) ^ ⌈3 * Real.log m / η⌉₊ := by
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm
  have h1 : 2 / 3 * η ≤ Real.log (1 + η) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hη.le)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2 : 2 * Real.log m ≤ ⌈3 * Real.log m / η⌉₊ * Real.log (1 + η) := by
    calc 2 * Real.log m = 3 * Real.log m / η * (2 / 3 * η) := by field_simp
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) h1 (by positivity) (Nat.cast_nonneg _)
  have h3 : m ^ 2 ≤ (1 + η) ^ ⌈3 * Real.log m / η⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact_mod_cast h2
  nlinarith

/-- **Only sets of logarithmic radius matter.** Let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with
`ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every final leaf has the following
property. Let `Y` be a set of live sites such that all components of the graph on `Y` have radius at
most `3 log m / η_K`. Then for every weighting `0 ≤ w ≤ 1` of total at least `ε_K m` on `Y`, some
`X ⊆ Y` carries at most `η_K` of the weight, and the graph on `Y \ X` is `(b (2 - b), a_K)`-tight,
`b = 1/K`. Then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_lowRadius {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ Y ⊆ P.live, LowRadius P.graph Y ⌈3 * Real.log (m M) / η K⌉₊ →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ Y, w v →
        ∃ X ⊆ Y, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ Y, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((Y \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hη1 : ∀ᶠ K in atTop, (η K : ℝ) ≤ 1 / 4 :=
    (hηlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ => le_of_lt
  refine limsup_le_of_deletion_weighted (ε := fun K => 2 * ε K) (η := fun K => 3 * η K)
    (fun K => mul_pos two_pos (hε K)) ha (fun K => mul_pos three_pos (hη K)) ?_ halim ?_
    ((h.and_eventually hη1).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  · simpa only [mul_zero, mul_div_assoc] using hlim.const_mul 2
  · simpa only [mul_zero, Rat.cast_mul, Rat.cast_ofNat] using hηlim.const_mul 3
  have hmt : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hη0 : (0 : ℝ) < η K := by exact_mod_cast hη K
  filter_upwards [hK A hA, hmt.eventually_ge_atTop 1, hmt.eventually_gt_atTop (2 * A)]
    with M hM hm1 hmA C hC hcard P hP w hw0 hw1 hwB
  have hεm : 0 < ε K * m M := mul_pos (hε K) (by linarith)
  have hlive : (P.live.card : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have hU : 0 < ∑ v ∈ P.live, w v := by linarith
  obtain ⟨X₁, hX₁, hw₁, hlow⟩ := exists_lowRadius P.graph hw0 hη0 P.live hU
    (lt_of_le_of_lt (by linarith) (two_mul_lt_pow (A := A) hη0 (by linarith) hm1 hmA))
  have hsplit := sum_sdiff (f := w) hX₁
  have hsmall : 2 * (η K : ℝ) * ∑ v ∈ P.live, w v ≤ 1 / 2 * ∑ v ∈ P.live, w v :=
    mul_le_mul_of_nonneg_right (by linarith) hU.le
  obtain ⟨X₂, hX₂, hw₂, ht⟩ := hM C hC hcard P hP (P.live \ X₁) sdiff_subset hlow w hw0 hw1
    (by linarith)
  refine ⟨X₁ ∪ X₂, union_subset hX₁ (hX₂.trans sdiff_subset), ?_, ?_⟩
  · rw [sum_union (disjoint_of_subset_right hX₂ disjoint_sdiff)]
    have h1 : ∑ v ∈ P.live \ X₁, w v ≤ ∑ v ∈ P.live, w v :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun v _ _ => hw0 v
    have h2 := mul_le_mul_of_nonneg_left h1 hη0.le
    push_cast
    linarith
  · have e : P.live \ (X₁ ∪ X₂) = (P.live \ X₁) \ X₂ := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rwa [e]

end ErdosSwarm.Erdos530Marginal
