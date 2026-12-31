import ErdosSwarm.Erdos530Marginal.PopularPath

/-!
# Erdős #530 P9gm: popular components are cliques in leaves of bounded average degree

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, question (P1) of §7. It asks
whether, after a harmless deletion, the components of the graph of popular edges become cliques of `G`.
For general leaves only popular paths of at most three edges are controlled (`PopularPath.lean`, P9gk).

**Lean-checked here**, with `m = √M` and an edge called popular if at least `θ = ⌈c m⌉` ordered pairs of
adjacent live sites share its difference or its sum:
* `card_walkBad_le`: if `N` labels are popular, then at most `(1 + N)^(2R) · 140 L²` sites reach two
  distinct sites that are not adjacent by popular walks of at most `R` steps.
* `isClique_component`: the popular component of every other site with fewer than `R` neighbours is a
  clique of `G`.
* `card_popularDegree_le_of_degreeSum`: if the average degree is at most `D` and `c` is small, then at
  most `√(48 d + 24) m` live sites have at most `d` popular neighbours.
* `exists_componentCliques`: so for fixed `A`, `D`, `ε`, in leaves of average degree at most `D` of hosts
  of at most `A m` sites, all but `(√(48 d + 24) + ε) m` live sites lie in popular components that are
  cliques of at least `d + 2` sites.
* `limsup_le_of_deletion_components`: for leaves of average degree at most `D K`, for any function `D`,
  one may assume this in the deletion hypothesis of `limsup_le_of_deletion_band_host`.

**Proof.** With bounded average degree, a constant number of labels are popular for `θ` of order `m`.
So the walks of at most `R` steps have a constant number of composite labels, and at most `140 L²`
ordered pairs of non-adjacent sites have a given label. This is `o(m)` for every fixed `R`. If a
component is not exhausted after `R` steps, a shortest path gives its start `R` neighbours, and few
sites have so many.

This answers (P1) only for leaves of average degree bounded in terms of `K` and `δ`. For leaves whose
average degree grows with `M` it stays open. Edges that are not popular can still join different
components (question (P2)), also for bounded degree. The deletion hypothesis is open, and no
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_degree
  final_quadruples)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (risingPairs)
open scoped Classical Topology

open private exists_mem_popularLabels from ErdosSwarm.Erdos530Marginal.PopularPath

/-- The graph of popular edges between sites of `U`. -/
def popularOn (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) : SimpleGraph ℕ where
  Adj x y := x ∈ U ∧ y ∈ U ∧ (popularGraph G U θ).Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- The labels of the end pairs of walks of at most `j` steps with labels in `Λ`. -/
noncomputable def walkLabels (Λ : Finset (Bool × ℤ)) : ℕ → Finset (Bool × ℤ)
  | 0 => {(true, 0)}
  | j + 1 => walkLabels Λ j ∪ (Λ ×ˢ walkLabels Λ j).image fun q =>
      (q.1.1 == q.2.1, if q.2.1 then q.1.2 + q.2.2 else q.2.2 - q.1.2)

theorem card_walkLabels_le (Λ : Finset (Bool × ℤ)) (j : ℕ) : #(walkLabels Λ j) ≤ (1 + #Λ) ^ j := by
  induction j with
  | zero => simp [walkLabels]
  | succ j ih =>
    rw [walkLabels]
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    rw [card_product, pow_succ]
    calc _ = #(walkLabels Λ j) * (1 + #Λ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem exists_mem_walkLabels {G : SimpleGraph ℕ} {U : Finset ℕ} {θ : ℕ} (j : ℕ) {v a : ℕ}
    (p : (popularOn G U θ).Walk v a) (hp : p.length ≤ j) :
    ∃ l ∈ walkLabels (popularLabels G U θ) j, pairLabel l.1 (v, a) = l.2 := by
  induction j generalizing v with
  | zero =>
    obtain rfl := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
    exact ⟨(true, 0), by simp [walkLabels], by simp [pairLabel]⟩
  | succ j ih =>
    cases p with
    | nil =>
      obtain ⟨l, hl, h⟩ := ih SimpleGraph.Walk.nil (Nat.zero_le _)
      exact ⟨l, mem_union_left _ hl, h⟩
    | @cons _ w _ h q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      obtain ⟨⟨β, c⟩, hl, h2⟩ := ih q (by omega)
      obtain ⟨⟨β', c'⟩, hl', h1⟩ := exists_mem_popularLabels h.1 (mem_filter.2 ⟨h.2.1, h.2.2⟩)
      refine ⟨_, mem_union_right _ (mem_image.2
        ⟨((β', c'), β, c), mem_product.2 ⟨hl', hl⟩, rfl⟩), ?_⟩
      dsimp only at h1 h2 ⊢
      subst h1 h2
      cases β <;> cases β' <;> simp [pairLabel] <;> ring

theorem mem_of_walk {G : SimpleGraph ℕ} {U : Finset ℕ} {θ v a : ℕ} (hv : v ∈ U)
    (p : (popularOn G U θ).Walk v a) : a ∈ U := by
  induction p with
  | nil => exact hv
  | cons h _ ih => exact ih h.2.1

/-- The sites from which popular walks of at most `R` steps reach two distinct sites that are not
adjacent. -/
noncomputable def walkBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ R : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a b, a ≠ b ∧ ¬ G.Adj a b ∧
    (∃ p : (popularOn G U θ).Walk v a, p.length ≤ R) ∧
      ∃ p : (popularOn G U θ).Walk v b, p.length ≤ R

/-- **Few sites reach an open pair by given labels.** Outside at most `#S · #T · 140 L²` live sites `v`, two
distinct live sites whose pairs with `v` have labels in `S` and in `T` are adjacent. -/
theorem card_openPair_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (S T : Finset (Bool × ℤ)) :
    #(P.live.filter fun v => ∃ a ∈ P.live, ∃ b ∈ P.live, a ≠ b ∧ ¬ P.graph.Adj a b ∧
      (∃ l ∈ S, pairLabel l.1 (v, a) = l.2) ∧ ∃ l ∈ T, pairLabel l.1 (v, b) = l.2) ≤
      #S * #T * (140 * L ^ 2) := by
  let D (l : (Bool × ℤ) × Bool × ℤ) := P.live.filter fun v => ∃ x ∈ P.live, ∃ y ∈ P.live,
    pairLabel l.1.1 (v, x) = l.1.2 ∧ pairLabel l.2.1 (v, y) = l.2.2 ∧ x ≠ y ∧ ¬ P.graph.Adj x y
  have hD : ∀ l ∈ S ×ˢ T, #(D l) ≤ 140 * L ^ 2 := by
    rintro ⟨⟨b, c⟩, b', c'⟩ -
    refine le_trans ?_ (card_nonedge_label_le hL hP (b == b')
      (if b = b' then c' - c else c + c'))
    refine card_le_card_of_forall_subsingleton (fun v p => pairLabel b (v, p.1) = c)
      (fun v hv => ?_) fun p _ v hv w hw => ?_
    · obtain ⟨-, x, hx, y, hy, h1, h2, hne, hn⟩ := mem_filter.1 hv
      refine ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hne, hn, ?_⟩, h1⟩
      dsimp only at h1 h2
      subst h1 h2
      cases b <;> cases b' <;> simp [pairLabel] <;> ring
    · have h : pairLabel b (v, p.1) = pairLabel b (w, p.1) := hv.2.trans hw.2.symm
      cases b <;> simpa [pairLabel] using h
  rw [← card_product]
  refine (card_le_card fun v hv => ?_).trans (card_biUnion_le_card_mul _ _ _ hD)
  obtain ⟨hv, a, ha, b, hb, hne, hn, ⟨l, hl, h1⟩, l', hl', h2⟩ := mem_filter.1 hv
  exact mem_biUnion.2 ⟨(l, l'), mem_product.2 ⟨hl, hl'⟩,
    mem_filter.2 ⟨hv, a, ha, b, hb, h1, h2, hne, hn⟩⟩

/-- **Few sites see an open popular walk, explicit form.** -/
theorem card_walkBad_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ R : ℕ) :
    #(walkBad P.graph P.live θ R) ≤
      (1 + #(popularLabels P.graph P.live θ)) ^ (2 * R) * (140 * L ^ 2) := by
  set T := walkLabels (popularLabels P.graph P.live θ) R
  refine (card_le_card fun v hv => ?_).trans ((card_openPair_le hL hP T T).trans ?_)
  · obtain ⟨hv, a, b, hne, hn, ⟨p, hp⟩, q, hq⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hv, a, mem_of_walk hv p, b, mem_of_walk hv q, hne, hn,
      exists_mem_walkLabels R p hp, exists_mem_walkLabels R q hq⟩
  · refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ _ := Nat.mul_le_mul (card_walkLabels_le _ R) (card_walkLabels_le _ R)
      _ = _ := by ring

/-- **A site of small degree reaches its popular component in few steps**, unless it sees an open
popular walk: otherwise a shortest path would give it `R` neighbours. -/
theorem exists_short_walk {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R v x : ℕ} (hv : v ∈ U)
    (h : v ∉ walkBad G U θ R) (hdeg : #(U.filter (G.Adj v)) < R)
    (hx : (popularOn G U θ).Reachable v x) :
    ∃ p : (popularOn G U θ).Walk v x, p.length ≤ R := by
  obtain ⟨p, hp, -⟩ := hx.exists_path_of_dist
  refine ⟨p, not_lt.1 fun hR => hdeg.not_ge ?_⟩
  have hc : #(Finset.Icc 1 R) = R := by simp
  rw [← hc]
  refine card_le_card_of_injOn p.getVert (fun i hi => ?_) fun i hi j hj hij => ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_coe.1 hi)
    have hne : v ≠ p.getVert i := fun he => by
      have := hp.getVert_injOn (by simp : 0 ∈ {i | i ≤ p.length})
        (show i ∈ {i | i ≤ p.length} from h2.trans hR.le) (by rwa [p.getVert_zero])
      omega
    refine mem_coe.2 (mem_filter.2 ⟨mem_of_walk hv (p.take i), ?_⟩)
    by_contra hn
    refine h (mem_filter.2 ⟨hv, v, p.getVert i, hne, hn, ⟨.nil, Nat.zero_le _⟩, p.take i, ?_⟩)
    exact (p.take_length i).trans_le ((min_le_left _ _).trans h2)
  · exact hp.getVert_injOn ((mem_Icc.1 (mem_coe.1 hi)).2.trans hR.le)
      ((mem_Icc.1 (mem_coe.1 hj)).2.trans hR.le) hij

/-- **The popular component of every other site of small degree is a clique.** -/
theorem isClique_component {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R v : ℕ} (hv : v ∈ U)
    (h : v ∉ walkBad G U θ R) (hdeg : #(U.filter (G.Adj v)) < R) :
    G.IsClique {x | (popularOn G U θ).Reachable v x} := by
  intro a ha b hb hab
  by_contra hn
  exact h (mem_filter.2 ⟨hv, a, b, hab, hn, exists_short_walk hv h hdeg ha,
    exists_short_walk hv h hdeg hb⟩)

/-- **Sites of small popular degree, explicit form.** For `n = #X` live sites of a final leaf:
`(n (n - 1))² ≤ M (20864 L³ n + 32 θ D(X) + 12 n D_θ(X) + 4 n²)`, where `D` and `D_θ` are the degree
sums on `X` of the graph and of its popular edges. -/
theorem card_mul_pred_sq_le_popular_degreeSum {M L : ℕ} (hL : 1024 ≤ L) {C : Finset ℕ} {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
    (hM : X ⊆ Icc 1 M) (θ : ℕ) :
    (#X * (#X - 1)) ^ 2 ≤ M * (20864 * L ^ 3 * #X + 32 * θ * degreeSum P.graph X +
      12 * #X * degreeSum (popularGraph P.graph P.live θ) X + 4 * #X ^ 2) := by
  have h1 := card_mul_pred_sq_le hM
  have h2 := two_mul_card_additiveQuadruples_le (popularGraph P.graph P.live θ) X
  have h3 : #(edgeFreeQuadruples P.graph X) ≤ 1024 * #X * L ^ 3 := by
    exact_mod_cast final_quadruples hL hP hX
  have h3' := card_edgeFree_popular_le_degreeSum hL hP hX θ
  have h4 := two_mul_card_risingPairs_eq (popularGraph P.graph P.live θ) X
  have h8 : degreeSum P.graph X ≤ #X * L := by
    refine (sum_le_card_nsmul X _ L fun v hv => ?_).trans_eq (smul_eq_mul ..)
    exact (card_le_card (filter_subset_filter _ hX)).trans (final_degree hL hP v (hX hv))
  have h9 := Nat.mul_le_mul_right (4480 * L ^ 2) h8
  have h5 : 16 * #(additiveQuadruples X) ≤ 20864 * L ^ 3 * #X + 32 * θ * degreeSum P.graph X +
      12 * #X * degreeSum (popularGraph P.graph P.live θ) X := by
    rw [← h4]
    linarith
  have h6 := Nat.mul_le_mul_left M h5
  have h7 : 4 * M * (#X * (#X - 1)) ≤ 4 * M * (#X * #X) := by gcongr; omega
  calc _ ≤ _ := h1
    _ ≤ _ := by linarith

/-- **Few sites have a small popular degree if the threshold is small against the degree sum.**
Eventually in `M`: in every final leaf and for every `θ` with `32 θ D(U) ≤ M`, where `D(U)` is the degree
sum, for every `d` at most `√(48 d + 24) m` live sites have at most `d` popular neighbours. -/
theorem card_popularDegree_le_of_mul_le :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∀ θ : ℕ, 32 * (θ : ℝ) * degreeSum P.graph P.live ≤ m M ^ 2 → ∀ d : ℕ,
        (#(P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ d) : ℝ) ≤
          Real.sqrt (48 * d + 24) * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64)] with M hμ C hC P hP θ hθ d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  set X := P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ d with hX
  set x := m M ^ (1 / 8 : ℝ) with hx
  set L := ⌈x⌉₊ with hLdef
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hL1 : x ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
    linarith
  have hL : 1024 ≤ L := by
    have : (1024 : ℝ) ≤ L := le_trans (le_trans (by norm_num) hμ) hL1
    exact_mod_cast this
  have hM2 : m M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  have hxm : x ≤ m M := by
    rw [← hμ8]
    exact le_self_pow₀ hx1 (by norm_num)
  have hm2 : 2 ≤ m M := le_trans (le_trans (by norm_num) hμ) hxm
  have herr : 20864 * (L : ℝ) ^ 3 ≤ m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL2 3
      linarith [mul_pow 2 x 3]
    have b : (166912 : ℝ) ≤ x ^ 5 :=
      le_trans (le_trans (by norm_num) hμ) (le_self_pow₀ hx1 (by norm_num))
    have e : 166912 * x ^ 3 ≤ x ^ 8 := by
      rw [show x ^ 8 = x ^ 5 * x ^ 3 by ring]
      gcongr
    rw [← hμ8]
    linarith
  have hXU : X ⊆ P.live := filter_subset _ _
  -- the unpopular edges
  have hS : 32 * (θ : ℝ) * degreeSum P.graph X ≤ m M ^ 2 := by
    have h1 : (degreeSum P.graph X : ℝ) ≤ degreeSum P.graph P.live := by
      exact_mod_cast (sum_le_sum fun v _ => card_le_card (filter_subset_filter _ hXU)).trans
        (sum_le_sum_of_subset hXU)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hθ
  have key := card_mul_pred_sq_le_popular_degreeSum hL hP hXU
    (hXU.trans ((live_subset_of_mem_leavesT hP).trans hC)) θ
  have hd : (degreeSum (popularGraph P.graph P.live θ) X : ℝ) ≤ #X * d := by
    have : degreeSum (popularGraph P.graph P.live θ) X ≤ #X * d := by
      refine (sum_le_card_nsmul X _ d fun v hv => ?_).trans_eq (smul_eq_mul ..)
      refine (card_le_card fun w hw => ?_).trans (mem_filter.1 hv).2
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
    exact_mod_cast this
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  clear_value X
  rcases le_or_gt (#X : ℝ) (m M) with hna | hna
  · exact hna.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_sqrt.2 (by linarith)))
  have h0 : 1 ≤ #X := by
    have : (1 : ℝ) < #X := by linarith
    exact_mod_cast this.le
  have key' : ((#X : ℝ) * (#X - 1)) ^ 2 ≤ m M ^ 2 * (20864 * L ^ 3 * #X +
      32 * θ * degreeSum P.graph X +
        12 * #X * degreeSum (popularGraph P.graph P.live θ) X + 4 * #X ^ 2) := by
    rw [hM2]
    have := (Nat.cast_le (α := ℝ)).2 key
    push_cast [Nat.cast_sub h0] at this
    exact this
  generalize 32 * (θ : ℝ) * degreeSum P.graph X = S at *
  generalize (degreeSum (popularGraph P.graph P.live θ) X : ℝ) = E at *
  generalize (#X : ℝ) = n at *
  generalize 20864 * (L : ℝ) ^ 3 = F at *
  generalize (d : ℝ) = d at *
  generalize m M = a at *
  have hn0 : 0 < n := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : (n / 2) ^ 2 ≤ (n - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : F * n + S + 12 * n * E + 4 * n ^ 2 ≤ n ^ 2 * (12 * d + 6) := by
    have a1 : F * n ≤ n * n := by gcongr; linarith
    have a2 : a ^ 2 ≤ n ^ 2 := by gcongr
    have a3 : 12 * n * E ≤ 12 * n * (n * d) := by gcongr
    linarith
  have h3 : (n - 1) ^ 2 ≤ a ^ 2 * (12 * d + 6) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n ^ 2)
    calc _ = (n * (n - 1)) ^ 2 := by ring
      _ ≤ _ := key'
      _ ≤ a ^ 2 * (n ^ 2 * (12 * d + 6)) := by gcongr
      _ = _ := by ring
  linarith

/-- **Few sites have a small popular degree in a leaf of bounded average degree.** Let
`128 A D c ≤ 1`. Eventually in `M`: in a final leaf with at most `A m` live sites and average degree at
most `D`, for every `d` at most `√(48 d + 24) m` live sites have at most `d` neighbours along edges
that are popular for `θ = ⌈c m⌉`. -/
theorem card_popularDegree_le_of_degreeSum {A D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          (#(P.live.filter fun v => #(popularNbrs P.graph P.live ⌈c * m M⌉₊ v) ≤ d) : ℝ) ≤
            Real.sqrt (48 * d + 24) * m M := by
  filter_upwards [card_popularDegree_le_of_mul_le,
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (max 1 (128 * A * D))]
    with M h hμ C hC hcard P hP hdeg d
  refine h C hC P hP _ ?_ d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hxm : m M ^ (1 / 8 : ℝ) ≤ m M := by
    conv_rhs => rw [← hμ8]
    exact le_self_pow₀ (le_trans (le_max_left _ _) hμ) (by norm_num)
  have hm : 128 * A * D ≤ m M := (le_max_right _ _).trans (hμ.trans hxm)
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hθ : (⌈c * m M⌉₊ : ℝ) ≤ c * m M + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  calc _ ≤ 32 * (c * m M + 1) * (D * (A * m M)) := by gcongr; exact hdeg.trans (by gcongr)
    _ = 1 / 4 * (128 * A * D * c) * m M ^ 2 + 1 / 4 * (128 * A * D) * m M := by ring
    _ ≤ 1 / 4 * 1 * m M ^ 2 + 1 / 4 * m M * m M := by gcongr
    _ ≤ _ := by nlinarith

/-- Outside `B`, the component of every site of `U` in the graph of popular edges is a clique of `G`
with at least `D` sites. So these components are disjoint cliques, and an edge of `G` between two of
them is not popular: fewer than `θ` ordered pairs of adjacent sites share its difference, and the same
holds for its sum. -/
structure ComponentCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ : ℕ) (D : ℝ) : Prop where
  clique : ∀ v ∈ U \ B, G.IsClique {x | (popularOn G U θ).Reachable v x}
  card : ∀ v ∈ U \ B, D ≤ #(U.filter ((popularOn G U θ).Reachable v))

/-- **Popular components are cliques in leaves of bounded average degree.** Let `128 A D c ≤ 1` and
`ε > 0`. Eventually in `M`: in every final leaf of average degree at most `D` of a host of at most `A m`
sites, for every `d`, all but `(√(48 d + 24) + ε) m` live sites lie in a component of the graph of
popular edges, `θ = ⌈c m⌉`, that is a clique with at least `d + 2` sites. -/
theorem exists_componentCliques {A D c ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            ComponentCliques P.graph P.live B ⌈c * m M⌉₊ (d + 2) := by
  -- the number of steps, and a bound on the number of popular labels
  set R := ⌈2 * (D * A) / ε⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * (D * A) / c⌉₊ with hN
  filter_upwards [card_popularDegree_le_of_degreeSum hD hc hc1,
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1024 : ℝ),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (2 * ((1 + N) ^ (2 * R) * 560) / ε)]
    with M h1 hμ hμN C hC hcard P hP hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  set θ := ⌈c * m M⌉₊ with hθ
  set x := m M ^ (1 / 8 : ℝ) with hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hL : 1024 ≤ ⌈x⌉₊ := by exact_mod_cast hμ.trans (Nat.le_ceil x)
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
    linarith
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have hS : (degreeSum P.graph P.live : ℝ) ≤ D * A * m M := by
    rw [mul_assoc]
    exact hdeg.trans (by gcongr)
  set B₁ := P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ d with hB₁
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  set B₃ := walkBad P.graph P.live θ R with hB₃
  have hc2 : (#B₂ : ℝ) ≤ ε / 2 * m M := by
    have h2 : #B₂ * R ≤ degreeSum P.graph P.live :=
      (card_nsmul_le_sum B₂ (fun v => #(P.live.filter (P.graph.Adj v))) R fun v hv =>
        (mem_filter.1 hv).2).trans (sum_le_sum_of_subset (filter_subset _ _))
    have h3 : (#B₂ : ℝ) * R ≤ D * A * m M := le_trans (by exact_mod_cast h2) hS
    have h4 : 2 * (D * A) / ε ≤ R := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h4
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 hR0 : (0 : ℝ) < R)
    have := mul_le_mul_of_nonneg_right h4 hm0.le
    linarith
  have hΛ : #(popularLabels P.graph P.live θ) ≤ N := by
    have h2 := mul_card_popularLabels_le P.graph P.live θ
    have h3 : #(adjPairs P.graph P.live) = degreeSum P.graph P.live := by
      simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
    rw [h3] at h2
    have h4 : (#(popularLabels P.graph P.live θ) : ℝ) * (c * m M) ≤ 2 * (D * A) * m M := by
      calc _ ≤ (#(popularLabels P.graph P.live θ) : ℝ) * θ := by gcongr; exact Nat.le_ceil _
        _ ≤ degreeSum P.graph P.live * 2 := by exact_mod_cast h2
        _ ≤ _ := by linarith
    have h5 : (#(popularLabels P.graph P.live θ) : ℝ) ≤ 2 * (D * A) / c := by
      rw [le_div_iff₀ hc]
      refine le_of_mul_le_mul_right ?_ hm0
      linarith
    exact_mod_cast h5.trans (Nat.le_ceil _)
  have hc3 : (#B₃ : ℝ) ≤ ε / 2 * m M := by
    have h2 : #B₃ ≤ (1 + N) ^ (2 * R) * (140 * ⌈x⌉₊ ^ 2) :=
      (card_walkBad_le (by omega) hP θ R).trans (by gcongr)
    rw [div_le_iff₀ hε] at hμN
    calc (#B₃ : ℝ) ≤ (1 + N) ^ (2 * R) * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
      _ ≤ (1 + N) ^ (2 * R) * (140 * (2 * x) ^ 2) := by gcongr
      _ = 1 / 2 * (2 * ((1 + N) ^ (2 * R) * 560)) * x ^ 2 := by ring
      _ ≤ 1 / 2 * (x * ε) * x ^ 2 := by gcongr
      _ = ε / 2 * x ^ 3 := by ring
      _ ≤ ε / 2 * x ^ 8 := by gcongr; norm_num
      _ = _ := by rw [hμ8]
  refine ⟨B₁ ∪ (B₂ ∪ B₃), union_subset (filter_subset _ _) (union_subset (filter_subset _ _)
    (filter_subset _ _)), ?_, ?_⟩
  · have h2 := h1 C hC hcard P hP hdeg d
    have h3 : (#(B₁ ∪ (B₂ ∪ B₃)) : ℝ) ≤ #B₁ + (#B₂ + #B₃) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    linarith
  · have hB : ∀ v ∈ P.live \ (B₁ ∪ (B₂ ∪ B₃)), v ∈ P.live ∧
        d < #(popularNbrs P.graph P.live θ v) ∧ #(P.live.filter (P.graph.Adj v)) < R ∧ v ∉ B₃ := by
      intro v hv
      obtain ⟨hv, h2⟩ := mem_sdiff.1 hv
      rw [mem_union, mem_union, not_or, not_or] at h2
      exact ⟨hv, not_le.1 fun h => h2.1 (mem_filter.2 ⟨hv, h⟩),
        not_le.1 fun h => h2.2.1 (mem_filter.2 ⟨hv, h⟩), h2.2.2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨hv, -, h2, h3⟩ := hB v hv
      exact isClique_component hv h3 h2
    · obtain ⟨hv, h2, -⟩ := hB v hv
      have h3 : v ∉ popularNbrs P.graph P.live θ v := fun h => (mem_filter.1 h).2.1.ne rfl
      have h4 : insert v (popularNbrs P.graph P.live θ v) ⊆
          P.live.filter ((popularOn P.graph P.live θ).Reachable v) := by
        refine insert_subset (mem_filter.2 ⟨hv, .refl _⟩) fun w hw => ?_
        obtain ⟨hw, h⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨hw, SimpleGraph.Adj.reachable
          (show (popularOn P.graph P.live θ).Adj v w from ⟨hv, hw, h⟩)⟩
      have h5 := card_le_card h4
      rw [card_insert_of_notMem h3] at h5
      exact_mod_cast (by omega : d + 2 ≤ _)

/-- **Leaves of bounded average degree may be assumed to have clique components.** As
`limsup_le_of_deletion_band_host`, but for leaves of average degree at most `D K` the deletion
hypothesis is asked only if, for some `c > 0`, the popular components, `θ = ⌈c m⌉`, are cliques of at
least `δ² K / 200` sites outside at most `δ √K m` sites. Here `D` is any function of `K`. The hypothesis
is open for these leaves and for leaves of larger average degree. -/
theorem limsup_le_of_deletion_components (D : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ 1280 * Real.sqrt K * D K * c ≤ 1 ∧
      ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            ComponentCliques P.graph P.live B ⌈c * m M⌉₊ (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hs : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (hs.eventually_ge_atTop (1 + 30 / δ))).mono fun K ⟨⟨c, hc, hc1, hK⟩, hK1⟩ => ?_
  set s := Real.sqrt K with hsdef
  have hs30 : 30 ≤ δ * s := by
    have : 30 / δ ≤ s := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  have hs0 : 0 < s := by
    have : 0 < 30 / δ := by positivity
    linarith
  have hsK : s ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  -- a positive bound on the average degree
  set E := max (D K) (1 / (1280 * s * c)) with hE
  have hE0 : 0 < E := lt_max_of_lt_right (by positivity)
  have hE1 : 128 * (10 * s) * E * c ≤ 1 := by
    rcases max_cases (D K) (1 / (1280 * s * c)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hE, h1]; linarith
    · rw [hE, h1]; exact le_of_eq (by field_simp; norm_num)
  set d := ⌊δ ^ 2 * K / 200⌋₊
  have hd : (d : ℝ) ≤ δ ^ 2 * K / 200 := Nat.floor_le (by positivity)
  have hd2 : δ ^ 2 * K / 200 ≤ d + 2 := by linarith [Nat.lt_floor_add_one (δ ^ 2 * K / 200)]
  filter_upwards [hK, exists_componentCliques (by positivity : 0 < 10 * s) hE0 hc hE1
    (by positivity : 0 < δ * s / 3)] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP (hdeg.trans (by gcongr; exact le_max_left _ _)) d
  refine ⟨B, hB, hBc.trans ?_, h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
