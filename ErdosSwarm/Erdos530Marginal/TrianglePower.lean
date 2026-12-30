import ErdosSwarm.Erdos530Marginal.TriangleCount

/-!
# Erdős #530 P9ga: a failing site lies in more than a power `K ^ (1 + c)` of triangles

`TriangleCount.lean` shows that a site failing the occupancy condition has more than `C K` neighbours
or lies in at least `K r / 16` triangles, where `r` is about `log K / log log K`. It uses only that
the neighbours cannot be made free of `(r + 1)`-cliques by setting `K / 8` of them aside. Here we set
aside the neighbours with at least `q` neighbours in the neighbourhood. In the rest every set `F`
contains an independent set of size at least `#F / q`, and the occupancy bound of
`OccupancyCore.lean` allows `q` to be a power of `K`.

* `exists_indep_of_degree_lt`: if each vertex of `T` has fewer than `q` neighbours in `T`, every
  `F ⊆ T` contains an independent set of size at least `#F / q`.
* `PowerOK q C K`: the condition on the constants. For fixed `C` and every large `K` it holds for
  `q = ⌊K ^ (1 / (8 (16 C + 1)))⌋` (`eventually_powerOK`).
* `mul_le_card_triangles_of_mem_occupancyExcess`: if `PowerOK q C K` and `a ≥ 3/4`, a failing site
  with at most `C K` neighbours lies in at least `K q / 16` triangles.
* `limsup_le_of_deletion_triangles_power`: for a fixed `C`, the weighted deletion hypothesis is needed
  only for final leaves with more than `η_K ε_K m / 2` sites of degree above `C K`, or with more than
  `K q_K η_K ε_K m / 96` triangles, `q_K = ⌊K ^ (1 / (8 (16 C + 1)))⌋`.
* `limsup_le_of_few_triangles_power`: if, for infinitely many `K`, no final leaf is of this kind, then
  `limsup ℓ(N)/√N ≤ 1/√2`.

The hypothesis of the last theorem is false for every `K`: some final leaves have more sites of high
degree (`not_frequently_few_triangles_power` in `HighDegree.lean`, P9ge). The deletion hypothesis is
open. The unconditional upper bound on the limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- If each vertex of `T` has fewer than `q` neighbours in `T`, then every `F ⊆ T` contains an
independent set of size at least `#F / q`: a maximal independent subset of `F` will do. -/
lemma exists_indep_of_degree_lt {G : SimpleGraph V} {T : Finset V} {q : ℕ}
    (hT : ∀ u ∈ T, (T.filter (G.Adj u)).card < q) :
    ∀ F ⊆ T, ∃ I ⊆ F, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ F.card ≤ q * I.card := by
  intro F hF
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (F.powerset.filter fun I : Finset V => ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) card
    ⟨∅, mem_filter.2 ⟨by simp, by simp⟩⟩
  obtain ⟨hIF, hind⟩ := mem_filter.1 hI
  have hIF := mem_powerset.1 hIF
  refine ⟨I, hIF, hind, ?_⟩
  have hcov : F ⊆ I.biUnion fun u => insert u (T.filter (G.Adj u)) := fun w hw => by
    by_contra hcon
    have hno : ∀ u ∈ I, w ≠ u ∧ ¬ G.Adj u w := fun u hu =>
      ⟨fun h => hcon (mem_biUnion.2 ⟨u, hu, mem_insert.2 (.inl h)⟩), fun h =>
        hcon (mem_biUnion.2 ⟨u, hu, mem_insert.2 (.inr (mem_filter.2 ⟨hF hw, h⟩))⟩)⟩
    have hwI : w ∉ I := fun h => (hno w h).1 rfl
    have hnew : ∀ u ∈ insert w I, ∀ x ∈ insert w I, ¬ G.Adj u x := fun u hu x hx h => by
      rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hx with hx' | hx'
      · exact G.irrefl (hu'.trans hx'.symm ▸ h)
      · exact (hno x hx').2 (hu' ▸ h).symm
      · exact (hno u hu').2 (hx' ▸ h)
      · exact hind u hu' x hx' h
    have := hmax (insert w I) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hw hIF), hnew⟩)
    rw [card_insert_of_notMem hwI] at this
    omega
  calc F.card ≤ (I.biUnion fun u => insert u (T.filter (G.Adj u))).card := card_le_card hcov
    _ ≤ I.card * q := card_biUnion_le_card_mul _ _ _ fun u hu =>
        (card_insert_le _ _).trans (hT u (hF (hIF hu)))
    _ = _ := mul_comm _ _

/-- The edges among the neighbours of `v` are the triangles at `v`. -/
lemma sum_card_common_le {G : SimpleGraph V} {Z : Finset V} {v : V} (hv : v ∈ Z) :
    ∑ u ∈ Z.filter (G.Adj v), ((Z.filter (G.Adj v)).filter (G.Adj u)).card ≤
      2 * ((triangles G Z).filter fun Q => v ∈ Q).card := by
  set N := Z.filter (G.Adj v) with hN
  set R := (triangles G Z).filter fun Q => v ∈ Q with hR
  have hvN : v ∉ N := fun h => G.irrefl (mem_filter.1 h).2
  have hle : ∀ u ∈ N, (N.filter (G.Adj u)).card ≤ (R.filter fun Q => u ∈ Q).card := fun u hu => by
    obtain ⟨huZ, hvu⟩ := mem_filter.1 hu
    refine card_le_card_of_injOn (fun w => insert v (insert u {w})) (fun w hw => ?_)
      fun w hw x hx h => ?_
    · obtain ⟨hwN, huw⟩ := mem_filter.1 (mem_coe.1 hw)
      obtain ⟨hwZ, hvw⟩ := mem_filter.1 hwN
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨?_,
        card_eq_three.2 ⟨v, u, w, hvu.ne, hvw.ne, huw.ne, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩)
      · exact insert_subset hv (insert_subset huZ (singleton_subset_iff.2 hwZ))
      · exact (is3Clique_iff.2 ⟨v, u, w, hvu, hvw, huw, rfl⟩).isClique
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    · obtain ⟨hwN, huw⟩ := mem_filter.1 (mem_coe.1 hw)
      have hmem : w ∈ insert v (insert u ({x} : Finset V)) := by
        have h' : insert v (insert u ({w} : Finset V)) = insert v (insert u {x}) := h
        rw [← h']
        simp
      rcases mem_insert.1 hmem with rfl | hmem
      · exact absurd hwN hvN
      rcases mem_insert.1 hmem with rfl | hmem
      · exact absurd huw (G.irrefl)
      exact mem_singleton.1 hmem
  calc ∑ u ∈ N, (N.filter (G.Adj u)).card ≤ ∑ u ∈ N, (R.filter fun Q => u ∈ Q).card :=
        sum_le_sum hle
    _ = ∑ Q ∈ R, (N.filter fun u => u ∈ Q).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u Q => u ∈ Q)
    _ ≤ R.card * 2 := sum_le_card_nsmul _ _ _ fun Q hQ => by
        obtain ⟨hQ, hvQ⟩ := mem_filter.1 hQ
        have h1 : N.filter (fun u => u ∈ Q) ⊆ Q.erase v := fun u hu => by
          obtain ⟨huN, huQ⟩ := mem_filter.1 hu
          exact mem_erase.2 ⟨fun h => hvN (h ▸ huN), huQ⟩
        refine (card_le_card h1).trans ?_
        rw [card_erase_of_mem hvQ, (mem_powersetCard.1 (mem_filter.1 hQ).1).2]
    _ = _ := mul_comm _ _

/-- The condition on the constants: the occupancy constant `2 ^ (4 r (16 C + 1)) + 1` for
independent sets of proportion `1 / q`, `8 q ≤ 2 ^ r`, is at most `K / 8`. -/
def PowerOK (q C K : ℕ) : Prop :=
  0 < q ∧ ∃ r, 8 * q ≤ 2 ^ r ∧ 8 * (2 ^ (4 * r * (16 * C + 1)) + 1) ≤ K

/-- **Failing sites lie in many triangles.** If `PowerOK q C K` and `a ≥ 3/4`, then each vertex that
fails the occupancy condition for `(b (2 - b), a)`, `b = 1/K`, and has at most `C K` neighbours in
`Z` lies in at least `K q / 16` triangles of `G[Z]`. -/
theorem mul_le_card_triangles_of_mem_occupancyExcess [hdec : DecidableEq V] {G : SimpleGraph V}
    {Z : Finset V} {q C K : ℕ} {a : ℚ} (h : PowerOK q C K) (ha : 3 / 4 ≤ a) {v : V}
    (hv : v ∈ occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z)
    (hd : (Z.filter (G.Adj v)).card ≤ C * K) :
    K * q ≤ 16 * ((triangles G Z).filter fun Q => v ∈ Q).card := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨hq, r, hr, hrK⟩ := h
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hrK
  set N := Z.filter (G.Adj v) with hN
  -- The neighbours to set aside.
  set B := N.filter fun u => q ≤ (N.filter (G.Adj u)).card with hB
  have hBK : K < 8 * B.card := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have hall := exists_indep_of_degree_lt (G := G) (T := N \ B) (q := q) fun u hu => by
      obtain ⟨huN, huB⟩ := mem_sdiff.1 hu
      refine lt_of_le_of_lt (card_le_card (filter_subset_filter _ sdiff_subset)) ?_
      exact not_le.1 fun h => huB (mem_filter.2 ⟨huN, h⟩)
    refine hv (OccupancyRestorable.of_hall hq hr (Nat.succ_pos (16 * C)) sdiff_subset hall ?_)
    have hK' : (0 : ℚ) < K := by exact_mod_cast hK
    have hK1 : (1 : ℚ) ≤ K := by exact_mod_cast hK
    have h1 : ((N \ B).card : ℚ) ≤ C * K := by
      exact_mod_cast (card_le_card sdiff_subset).trans hd
    have hrow := occupancy_row_le (C := C) (α := 2 ^ (4 * r * (16 * C + 1)) + 1) hK' (by positivity)
      (by exact_mod_cast hrK) (Nat.cast_nonneg _) h1
    have hE : ((N \ (N \ B)).card : ℚ) ≤ K / 8 := by
      have h2 : 8 * (N \ (N \ B)).card ≤ K := by
        rw [sdiff_sdiff_right_self]
        exact (Nat.mul_le_mul_left 8 (card_le_card inter_subset_right)).trans hcon
      have h3 : (8 : ℚ) * (N \ (N \ B)).card ≤ K := by exact_mod_cast h2
      linarith
    have h4 : (1 : ℚ) / K * (2 - 1 / K) ≤ 1 / K * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [(by positivity : (0 : ℚ) < 1 / K)]) (by positivity)
    have h5 := mul_le_mul hE h4 (mul_nonneg (by positivity) (by
      rw [sub_nonneg, div_le_iff₀ hK']
      linarith)) (by positivity)
    have h6 : (K : ℚ) / 8 * (1 / K * 2) = 1 / 4 := by field_simp; norm_num
    rw [h6] at h5
    have h7 := (add_le_add hrow h5).trans ((by norm_num : (1 / 2 : ℚ) + 1 / 4 ≤ 3 / 4).trans ha)
    rwa [← add_mul] at h7
  have hsum : B.card * q ≤ ∑ u ∈ N, (N.filter (G.Adj u)).card :=
    (card_nsmul_le_sum _ _ _ fun u hu => (mem_filter.1 hu).2).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  calc K * q ≤ 8 * B.card * q := Nat.mul_le_mul_right q hBK.le
    _ = 8 * (B.card * q) := mul_assoc _ _ _
    _ ≤ 8 * (2 * ((triangles G Z).filter fun Q => v ∈ Q).card) :=
        Nat.mul_le_mul_left 8 (hsum.trans (sum_card_common_le hvZ))
    _ = _ := by ring

/-- The failing sites are few when `G[Z]` has few high degrees and few triangles. -/
theorem mul_card_occupancyExcess_le [hdec : DecidableEq V] (G : SimpleGraph V) (Z : Finset V)
    {q C K : ℕ} {a : ℚ} (h : PowerOK q C K) (ha : 3 / 4 ≤ a) :
    K * q * (occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z).card ≤
      K * q * (Z.filter fun v => C * K < (Z.filter (G.Adj v)).card).card +
        48 * (triangles G Z).card := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set X := occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z with hX
  let H : Finset V := Z.filter fun v => C * K < (Z.filter (G.Adj v)).card
  have hv : ∀ v ∈ X \ H, K * q ≤ 16 * ((triangles G Z).filter fun Q => v ∈ Q).card := fun v hv => by
    obtain ⟨hvX, hvH⟩ := mem_sdiff.1 hv
    exact mul_le_card_triangles_of_mem_occupancyExcess h ha hvX
      (not_lt.1 fun h => hvH (mem_filter.2 ⟨(mem_filter.1 hvX).1, h⟩))
  have hcount : ∑ v ∈ X \ H, ((triangles G Z).filter fun Q => v ∈ Q).card ≤
      (triangles G Z).card * 3 := by
    calc ∑ v ∈ X \ H, ((triangles G Z).filter fun Q => v ∈ Q).card
        = ∑ Q ∈ triangles G Z, ((X \ H).filter fun v => v ∈ Q).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v Q => v ∈ Q)
      _ ≤ (triangles G Z).card * 3 := sum_le_card_nsmul _ _ _ fun Q hQ => by
          have h1 : (X \ H).filter (fun v => v ∈ Q) ⊆ Q := fun v hv => (mem_filter.1 hv).2
          exact (card_le_card h1).trans (mem_powersetCard.1 (mem_filter.1 hQ).1).2.le
  have h1 : K * q * (X \ H).card ≤ 48 * (triangles G Z).card := by
    calc K * q * (X \ H).card = ∑ _v ∈ X \ H, K * q := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ X \ H, 16 * ((triangles G Z).filter fun Q => v ∈ Q).card := sum_le_sum hv
      _ = 16 * ∑ v ∈ X \ H, ((triangles G Z).filter fun Q => v ∈ Q).card := by rw [mul_sum]
      _ ≤ 16 * ((triangles G Z).card * 3) := Nat.mul_le_mul_left _ hcount
      _ = _ := by ring
  have h2 : X.card ≤ H.card + (X \ H).card := by
    rw [add_comm]
    exact card_le_card_sdiff_add_card
  calc K * q * X.card ≤ K * q * (H.card + (X \ H).card) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left h1 _

/-- For a fixed `C`, `q` may be the power `⌊K ^ (1 / (8 (16 C + 1)))⌋` for every large `K`. -/
theorem eventually_powerOK (C : ℕ) : ∀ᶠ K : ℕ in atTop,
    PowerOK ⌊(K : ℝ) ^ (1 / (8 * (16 * C + 1)) : ℝ)⌋₊ C K := by
  have hsq : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsq.eventually_ge_atTop (8 * 16 ^ (4 * (16 * C + 1)) + 8),
    eventually_ge_atTop 1] with K hK hK1
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set x : ℝ := (K : ℝ) ^ (1 / (8 * (16 * C + 1)) : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hK1' (by positivity)
  set q := ⌊x⌋₊ with hq
  have hq0 : 0 < q := Nat.floor_pos.2 hx1
  have hqx : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
  refine ⟨hq0, Nat.clog 2 (8 * q), Nat.le_pow_clog (by norm_num) _, ?_⟩
  set r := Nat.clog 2 (8 * q) with hr
  have hr2 : 2 ^ r ≤ 16 * q := by
    have h1 : 2 ^ r.pred < 8 * q := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2 : 0 < r := Nat.clog_pos (by norm_num) (by omega)
    have h3 : 2 ^ r = 2 * 2 ^ r.pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  have hxp : x ^ (4 * (16 * C + 1)) = Real.sqrt K := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    norm_num
  have h1 : (2 : ℝ) ^ (4 * r * (16 * C + 1)) ≤ 16 ^ (4 * (16 * C + 1)) * Real.sqrt K := by
    have h2 : (2 : ℝ) ^ r ≤ 16 * x := by
      have : ((2 ^ r : ℕ) : ℝ) ≤ ((16 * q : ℕ) : ℝ) := by exact_mod_cast hr2
      push_cast at this
      linarith
    calc (2 : ℝ) ^ (4 * r * (16 * C + 1)) = (2 ^ r) ^ (4 * (16 * C + 1)) := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ (16 * x) ^ (4 * (16 * C + 1)) := pow_le_pow_left₀ (by positivity) h2 _
      _ = _ := by rw [mul_pow, hxp]
  have hs : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.2 hK1'
  have h3 : (8 : ℝ) * (2 ^ (4 * r * (16 * C + 1)) + 1) ≤ K := by
    calc (8 : ℝ) * (2 ^ (4 * r * (16 * C + 1)) + 1)
        ≤ 8 * (16 ^ (4 * (16 * C + 1)) * Real.sqrt K + Real.sqrt K) := by gcongr
      _ = (8 * 16 ^ (4 * (16 * C + 1)) + 8) * Real.sqrt K := by ring
      _ ≤ Real.sqrt K * Real.sqrt K := by gcongr
      _ = K := hs
  exact_mod_cast h3

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only final leaves with a power of `K` more triangles, or many high degrees, matter.** Fix `C`
and let `q_K = ⌊K ^ (1 / (8 (16 C + 1)))⌋`, `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with `ε_K` and
`η_K` positive. Suppose that, for infinitely many `K`, the following holds for every final leaf with
more than `η_K ε_K m / 2` live sites of degree above `C K`, or with more than `K q_K η_K ε_K m / 96`
triangles of live sites: for each weighting `0 ≤ w ≤ 1` of the live sites of total at least `ε_K m`,
some set `X` of live sites carries at most an `η_K`-fraction of the weight, and the graph without `X`
is `(b (2 - b), a_K)`-clique-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The
hypothesis is open. -/
theorem limsup_le_of_deletion_triangles_power (C₀ : ℕ) {ε : ℕ → ℝ} {a η : ℕ → ℚ}
    (hε : ∀ K, 0 < ε K) (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ManyTrianglesOrHigh ⌊(K : ℝ) ^ (1 / (8 * (16 * C₀ + 1)) : ℝ)⌋₊ C₀ K (η K * (ε K * m M))
          P.graph P.live →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_occupancy hε ha hη hlim halim hηlim
    ((h.and_eventually ((eventually_powerOK C₀).and ((halim.eventually
      (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).and (eventually_gt_atTop 0)))).mono
        fun K hK A hA => ?_)
  obtain ⟨hK, hq, haK, hK0⟩ := hK
  have haK' : (3 / 4 : ℚ) < a K := by
    have : (((3 / 4 : ℚ)) : ℝ) < a K := by push_cast; exact haK
    exact_mod_cast this
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB _ h2
  refine hM C hC hcard P hP ?_ w hw0 hw1 hwB
  set q := ⌊(K : ℝ) ^ (1 / (8 * (16 * C₀ + 1)) : ℝ)⌋₊ with hqdef
  set Y := occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live with hY
  have hη' : (0 : ℝ) ≤ η K := by exact_mod_cast (hη K).le
  have hcardY : (η K : ℝ) * (ε K * m M) < Y.card := by
    calc (η K : ℝ) * (ε K * m M) ≤ η K * ∑ v ∈ P.live, w v := mul_le_mul_of_nonneg_left hwB hη'
      _ < ∑ v ∈ Y, w v := h2
      _ ≤ ∑ _v ∈ Y, (1 : ℝ) := sum_le_sum fun v _ => hw1 v
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hKq : (0 : ℝ) < (K : ℝ) * q := mul_pos (by exact_mod_cast hK0) (by exact_mod_cast hq.1)
  have h3 : (K : ℝ) * q * Y.card ≤
      (K : ℝ) * q * ((P.live.filter fun v => C₀ * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) +
        48 * ((triangles P.graph P.live).card : ℝ) := by
    exact_mod_cast mul_card_occupancyExcess_le P.graph P.live hq haK'.le
  have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h1) hKq.le
  have h5 := mul_lt_mul_of_pos_left hcardY hKq
  linarith [not_lt.1 h2]

/-- **Few high degrees and fewer than `K ^ (1 + c)` triangles per site suffice.** Fix `C`, and let
`q_K`, `ε_K` and `η_K` be as in `limsup_le_of_deletion_triangles_power`. If, for infinitely many `K`,
every final leaf has at most `η_K ε_K m / 2` live sites of degree above `C K` and at most
`K q_K η_K ε_K m / 96` triangles of live sites, then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is
false for every `K` (`not_frequently_few_triangles_power` in `HighDegree.lean`), so this gives no
bound. -/
theorem limsup_le_of_few_triangles_power (C₀ : ℕ) {ε : ℕ → ℝ} {η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (hη : ∀ K, 0 < η K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((P.live.filter fun v =>
          C₀ * K < (P.live.filter (P.graph.Adj v)).card).card : ℝ) ≤ η K * (ε K * m M) ∧
        96 * ((triangles P.graph P.live).card : ℝ) ≤
          (K : ℝ) * ⌊(K : ℝ) ^ (1 / (8 * (16 * C₀ + 1)) : ℝ)⌋₊ * (η K * (ε K * m M))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_triangles_power C₀ (a := fun _ => 1) hε (fun _ => one_pos) hη hlim
    (by simp) hηlim (h.mono fun K hK A hA => ?_)
  filter_upwards [hK A hA] with M hM C hC hcard P hP hmany
  obtain ⟨h1, h2⟩ := hM C hC hcard P hP
  exact absurd hmany (not_or.2 ⟨not_lt.2 h1, not_lt.2 h2⟩)

end ErdosSwarm.Erdos530Marginal
