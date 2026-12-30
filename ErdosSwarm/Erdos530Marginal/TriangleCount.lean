import ErdosSwarm.Erdos530Marginal.CliquePacking

/-!
# Erdős #530 P9fy. Counting triangles and high degrees in final leaves

Assume `GrowthOK r C K` and `a ≥ 3/4` as in `CliquePacking.lean`. A site failing the
occupancy condition has degree above `C K` or more than `K / (8 (r + 1))` pairwise disjoint
cliques of size `r + 1` in its neighbourhood. Each edge in these cliques gives a different
triangle through that site. Summing over a set `S` of sites of the second kind counts each
triangle at most three times, giving `K r #S ≤ 48 #(triangles G Z)`.

For `limsup_le_of_deletion_triangles`, only final leaves with more than `η_K ε_K m / 2` live
sites of degree above `C_K K` or more than `K r_K η_K ε_K m / 96` triangles need the weighted
deletion hypothesis. If infinitely many `K` avoid both exceptions for all final leaves,
`limsup_le_of_few_triangles` gives `limsup ℓ(N)/√N ≤ 1/√2`. For fixed `C`,
`limsup_le_of_few_triangles_log` takes `r_K` of order `log K / log log K`.

The hypothesis of the last two theorems is false: `DenseLeaf.lean` (P9gc) gives final leaves with
more triangles. The deletion hypothesis remains open. No unconditional bound changes. The upper bound
on the limsup remains `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- The triangles of `G[Z]`, as sets of three pairwise adjacent vertices. -/
noncomputable def triangles (G : SimpleGraph V) (Z : Finset V) : Finset (Finset V) :=
  (Z.powersetCard 3).filter fun Q : Finset V => G.IsClique (Q : Set V)

/-- Disjoint cliques of `r + 1` neighbours of `v` give `(r + 1) r / 2` triangles at `v` each. -/
theorem card_packing_mul_le_card_triangles {G : SimpleGraph V} {Z : Finset V} {r : ℕ} {v : V}
    (hv : v ∈ Z) {P : Finset (Finset V)}
    (hP : IsCliquePacking G (Z.filter (G.Adj v)) (r + 1) P) :
    P.card * ((r + 1) * r) ≤ 2 * ((triangles G Z).filter fun Q => v ∈ Q).card := by
  -- The cliques are disjoint, so their families of two-element subsets are disjoint.
  have hdis : (P : Set (Finset V)).PairwiseDisjoint fun Q => Q.powersetCard 2 := by
    intro Q hQ R hR hQR
    refine disjoint_left.2 fun e heQ heR => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 heQ
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by omega)
    exact disjoint_left.1 (hP.2 hQ hR hQR) (h1 hx) ((mem_powersetCard.1 heR).1 hx)
  have hcard : (P.biUnion fun Q => Q.powersetCard 2).card = P.card * (r + 1).choose 2 := by
    rw [card_biUnion hdis]
    exact sum_const_nat fun Q hQ => by rw [card_powersetCard, (hP.1 Q hQ).2.2]
  have hnot : ∀ e ∈ P.biUnion fun Q => Q.powersetCard 2, v ∉ e := fun e he h => by
    obtain ⟨Q, hQ, he⟩ := mem_biUnion.1 he
    exact G.irrefl (mem_filter.1 ((hP.1 Q hQ).1 ((mem_powersetCard.1 he).1 h))).2
  -- Adjoin the centre to each edge. Erasing it recovers the edge.
  have hle : (P.biUnion fun Q => Q.powersetCard 2).card ≤
      ((triangles G Z).filter fun Q => v ∈ Q).card := by
    refine card_le_card_of_injOn (fun e : Finset V => insert v e) (fun e he => ?_)
      fun e he f hf h => ?_
    · have hve := hnot e he
      obtain ⟨Q, hQ, he⟩ := mem_biUnion.1 he
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 he
      obtain ⟨h3, h4, -⟩ := hP.1 Q hQ
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2
        ⟨insert_subset hv ((h1.trans h3).trans (filter_subset _ _)), ?_⟩, ?_⟩,
        mem_insert_self _ _⟩)
      · rw [card_insert_of_notMem hve, h2]
      · rw [coe_insert]
        exact (h4.subset (coe_subset.2 h1)).insert fun u hu _ => (mem_filter.1 (h3 (h1 hu))).2
    · rw [← erase_insert (hnot e he), ← erase_insert (hnot f hf)]
      exact congrArg (fun U => U.erase v) h
  have hch : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (by simpa [mul_comm] using (Nat.even_mul_succ_self r).two_dvd)
  calc P.card * ((r + 1) * r) = 2 * (P.card * (r + 1).choose 2) := by rw [← hch]; ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (hcard ▸ hle)

/-- **Counting triangles.** If each vertex of `S ⊆ Z` has more than `K / (8 (r + 1))` pairwise
disjoint cliques of `r + 1` neighbours in `Z`, then `K r #S ≤ 48 #(triangles G Z)`. -/
theorem mul_card_le_card_triangles {G : SimpleGraph V} {S Z : Finset V} {r K : ℕ} (hSZ : S ⊆ Z)
    (hS : ∀ v ∈ S, ∃ P, IsCliquePacking G (Z.filter (G.Adj v)) (r + 1) P ∧
      K < 8 * ((r + 1) * P.card)) :
    K * r * S.card ≤ 48 * (triangles G Z).card := by
  have hv : ∀ v ∈ S, K * r ≤ 16 * ((triangles G Z).filter fun Q => v ∈ Q).card := fun v hvS => by
    obtain ⟨P, hP, hK⟩ := hS v hvS
    calc K * r ≤ 8 * ((r + 1) * P.card) * r := Nat.mul_le_mul_right r hK.le
      _ = 8 * (P.card * ((r + 1) * r)) := by ring
      _ ≤ 8 * (2 * ((triangles G Z).filter fun Q => v ∈ Q).card) :=
        Nat.mul_le_mul_left 8 (card_packing_mul_le_card_triangles (hSZ hvS) hP)
      _ = _ := by ring
  -- Reverse the incidence sum. Each triangle meets S in at most three vertices.
  have hcount : ∑ v ∈ S, ((triangles G Z).filter fun Q => v ∈ Q).card ≤
      (triangles G Z).card * 3 := by
    calc ∑ v ∈ S, ((triangles G Z).filter fun Q => v ∈ Q).card
        = ∑ Q ∈ triangles G Z, (S.filter fun v => v ∈ Q).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v Q => v ∈ Q)
      _ ≤ (triangles G Z).card * 3 := sum_le_card_nsmul _ _ _ fun Q hQ => by
          have h1 : S.filter (fun v => v ∈ Q) ⊆ Q := fun v hv => (mem_filter.1 hv).2
          exact (card_le_card h1).trans (mem_powersetCard.1 (mem_filter.1 hQ).1).2.le
  calc K * r * S.card = ∑ _v ∈ S, K * r := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ S, 16 * ((triangles G Z).filter fun Q => v ∈ Q).card := sum_le_sum hv
    _ = 16 * ∑ v ∈ S, ((triangles G Z).filter fun Q => v ∈ Q).card := by rw [mul_sum]
    _ ≤ 16 * ((triangles G Z).card * 3) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

/-- The vertices of `packingSites` are few when `G[Z]` has few high degrees and few triangles. -/
theorem mul_card_packingSites_le (G : SimpleGraph V) (Z : Finset V) (r C K : ℕ) :
    K * r * (packingSites r C K G Z).card ≤
      K * r * (Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card +
        48 * (triangles G Z).card := by
  let S : Finset V := Z.filter fun v => ∃ P, IsCliquePacking G (Z.filter (G.Adj v)) (r + 1) P ∧
    K < 8 * ((r + 1) * P.card)
  have hsub : packingSites r C K G Z ⊆
      (Z.filter fun v => C * K < (Z.filter (G.Adj v)).card) ∪ S := fun v hv => by
    obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
    exact mem_union.2 (hv.imp (fun h => mem_filter.2 ⟨hvZ, h⟩) fun h => mem_filter.2 ⟨hvZ, h⟩)
  have h1 := mul_card_le_card_triangles (S := S) (filter_subset _ _) fun v hv => (mem_filter.1 hv).2
  calc K * r * (packingSites r C K G Z).card
      ≤ K * r * ((Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card + S.card) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))
    _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left h1 _

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- `G[Z]` has more than `B / 2` vertices of degree above `C K`, or more than `K r B / 96`
triangles. -/
def ManyTrianglesOrHigh (r C K : ℕ) (B : ℝ) (G : SimpleGraph ℕ) (Z : Finset ℕ) : Prop :=
  B < 2 * ((Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card : ℝ) ∨
    (K : ℝ) * r * B < 96 * ((triangles G Z).card : ℝ)

/-- If more than `B` vertices are in `packingSites` and `r, K ≥ 1`, there are many high degrees or
many triangles. -/
lemma manyTrianglesOrHigh_of_lt_card {r C K : ℕ} {B : ℝ} {G : SimpleGraph ℕ} {Z : Finset ℕ}
    (hr : 0 < r) (hK : 0 < K) (h : B < (packingSites r C K G Z).card) :
    ManyTrianglesOrHigh r C K B G Z := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hKr : (0 : ℝ) < (K : ℝ) * r := by positivity
  have h3 : (K : ℝ) * r * (packingSites r C K G Z).card ≤
      (K : ℝ) * r * ((Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card : ℝ) +
        48 * ((triangles G Z).card : ℝ) := by
    exact_mod_cast mul_card_packingSites_le G Z r C K
  have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h1) hKr.le
  have h5 := mul_lt_mul_of_pos_left h hKr
  linarith [not_lt.1 h2]

/-- **Only final leaves with many triangles or many high degrees matter.** Let `r_K ≥ 1` and
`GrowthOK (r K) (C K) K` hold for every large `K`, let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with
`ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, the following holds for every final
leaf with more than `η_K ε_K m / 2` live sites of degree above `C_K K`, or with more than
`K r_K η_K ε_K m / 96` triangles of live sites. For each weighting `0 ≤ w ≤ 1` of the live sites of
total at least `ε_K m`, some set `X` of live sites carries at most an `η_K`-fraction of the weight,
and the graph without `X` is `(b (2 - b), a_K)`-clique-tight, `b = 1/K`. Under these assumptions
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_triangles {r C₀ : ℕ → ℕ} (hr : ∀ᶠ K in atTop, 0 < r K)
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) (C₀ K) K) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ManyTrianglesOrHigh (r K) (C₀ K) K (η K * (ε K * m M)) P.graph P.live →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_packing hrC hε ha hη hlim halim hηlim
    ((h.and_eventually (hr.and (eventually_gt_atTop 0))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hr0, hK0⟩ := hK
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB _ h2
  refine hM C hC hcard P hP (manyTrianglesOrHigh_of_lt_card hr0 hK0 ?_) w hw0 hw1 hwB
  -- A site carries at most one unit of weight.
  have hη' : (0 : ℝ) ≤ η K := by exact_mod_cast (hη K).le
  calc (η K : ℝ) * (ε K * m M) ≤ η K * ∑ v ∈ P.live, w v := mul_le_mul_of_nonneg_left hwB hη'
    _ < ∑ v ∈ packingSites (r K) (C₀ K) K P.graph P.live, w v := h2
    _ ≤ ∑ _v ∈ packingSites (r K) (C₀ K) K P.graph P.live, (1 : ℝ) := sum_le_sum fun v _ => hw1 v
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- **Few triangles and few high degrees suffice.** Let `r_K`, `C_K`, `ε_K` and `η_K` be as in
`limsup_le_of_deletion_triangles`. If, for infinitely many `K`, every final leaf has at most
`η_K ε_K m / 2` live sites of degree above `C_K K` and at most `K r_K η_K ε_K m / 96` triangles of
live sites, then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is false for every `K`
(`not_frequently_few_triangles` in `DenseLeaf.lean`), so this gives no bound. -/
theorem limsup_le_of_few_triangles {r C₀ : ℕ → ℕ} (hr : ∀ᶠ K in atTop, 0 < r K)
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) (C₀ K) K) {ε : ℕ → ℝ} {η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (hη : ∀ K, 0 < η K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ K * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤ (K : ℝ) * r K * (η K * (ε K * m M))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_triangles (a := fun _ => 1) hr hrC hε (fun _ => one_pos) hη hlim
    (by simp) hηlim (h.mono fun K hK A hA => ?_)
  filter_upwards [hK A hA] with M hM C hC hcard P hP hmany
  obtain ⟨h1, h2⟩ := hM C hC hcard P hP
  exact absurd hmany (not_or.2 ⟨not_lt.2 h1, not_lt.2 h2⟩)

/-- `limsup_le_of_few_triangles` for a fixed `C` and `r_K = ⌊log K / ((64 C + 4) log log K)⌋`. The
hypothesis is false here too. -/
theorem limsup_le_of_few_triangles_log (C₀ : ℕ) {ε : ℕ → ℝ} {η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (hη : ∀ K, 0 < η K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤
          (K : ℝ) * ⌊Real.log K / ((64 * C₀ + 4) * Real.log (Real.log K))⌋₊ *
            (η K * (ε K * m M))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hr : Tendsto (fun K : ℕ => ⌊Real.log K / ((64 * C₀ + 4) * Real.log (Real.log K))⌋₊)
      atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      exact h2.inv_tendsto_nhdsGT_zero.congr fun x => by simp [inv_div]
    have h3 := (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
      (by positivity : (0 : ℝ) < 64 * C₀ + 4)
    refine tendsto_nat_floor_atTop.comp (h3.congr fun K => ?_)
    simp only [Function.comp_apply]
    rw [div_div, mul_comm]
  exact limsup_le_of_few_triangles (C₀ := fun _ => C₀) (hr.eventually_gt_atTop 0)
    (eventually_growthOK_log C₀) hε hη hlim hηlim h

end ErdosSwarm.Erdos530Marginal
