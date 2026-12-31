import ErdosSwarm.Erdos530Marginal.PopularComponent

/-!
# Erdős #530 P9go: only edges with rare labels can join two clique components partially

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, question (P2) of §7. In
leaves of bounded average degree the components of the graph of popular edges are cliques of `G` outside
a harmless set (`PopularComponent.lean`, P9gm), where popular means that at least `⌈c m⌉` ordered pairs
of adjacent live sites share the difference or the sum, `m = √M`. Question (P2) is about the edges
between different components.

**Lean-checked here**:
* `card_joinBad_le`: explicit bound for the sites `v` that reach two distinct non-adjacent sites, one by
  a short popular walk, the other by a short walk with one edge of a second threshold `θ'`.
* `exists_joinedCliques`: fix `A`, `D`, `c`, `ε` with `128 A D c ≤ 1`. There is a constant `C'` such that
  in every final leaf of average degree at most `D` of a host of at most `A m` sites, for every `d`,
  outside at most `(√(48 d + 24) + ε) m` live sites the popular components are cliques of at least
  `d + 2` sites, and two of them are completely joined as soon as one edge between them has a label
  shared by at least `⌈C' m^(1/4)⌉` ordered pairs of adjacent live sites.
* `limsup_le_of_deletion_joined`: for leaves of average degree at most `D K`, for any function `D`, one
  may assume this in the deletion hypothesis of `limsup_le_of_deletion_band_host`.

**Proof.** Popular walks of boundedly many steps have a bounded number of composite labels. At most
`2 D A m / θ'` labels reach the second threshold, so walks with one such edge have `O(m / θ')` composite
labels. For each label at most `140 L²` ordered pairs of non-adjacent live sites have it. So
`O(m L² / θ')` sites are exceptional, which is at most `ε m` for `θ' = C' m^(1/4)`, as `L ~ m^(1/8)`.

So for bounded average degree, (P2) is reduced to edges with labels shared by `O(m^(1/4))` pairs. For
their number only the trivial bound `O(m)` is known here. Being completely joined is a relation
between two components and is not shown to be transitive. (P2), (P1) for growing average degree, and the
deletion hypothesis stay open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

open private exists_mem_popularLabels from ErdosSwarm.Erdos530Marginal.PopularPath

/-- The label of `(v, b)` if `(v, w)` has label `p` and `(w, b)` has label `q`. -/
def composeLabel (p q : Bool × ℤ) : Bool × ℤ :=
  (p.1 == q.1, if q.1 then p.2 + q.2 else q.2 - p.2)

theorem pairLabel_composeLabel {p q : Bool × ℤ} {v w b : ℕ} (h1 : pairLabel p.1 (v, w) = p.2)
    (h2 : pairLabel q.1 (w, b) = q.2) :
    pairLabel (composeLabel p q).1 (v, b) = (composeLabel p q).2 := by
  obtain ⟨β', c'⟩ := p
  obtain ⟨β, c⟩ := q
  dsimp only at h1 h2
  subst h1 h2
  cases β <;> cases β' <;> simp [pairLabel, composeLabel] <;> ring

/-- The sites `v` with two distinct sites `a`, `b` that are not adjacent, where a `θ`-popular walk of at
most `R` steps leads from `v` to `a`, and one of at most `R` steps, a `θ'`-popular edge and one of at most
`2 R` steps lead from `v` to `b`. -/
noncomputable def joinBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' R : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a b, a ≠ b ∧ ¬ G.Adj a b ∧
    (∃ p : (popularOn G U θ).Walk v a, p.length ≤ R) ∧
      ∃ x y, (popularOn G U θ').Adj x y ∧ (∃ p : (popularOn G U θ).Walk v x, p.length ≤ R) ∧
        ∃ p : (popularOn G U θ).Walk y b, p.length ≤ 2 * R

/-- **Few sites see an open walk with one edge of the second threshold, explicit form.** -/
theorem card_joinBad_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ θ' R : ℕ) :
    #(joinBad P.graph P.live θ θ' R) ≤ (1 + #(popularLabels P.graph P.live θ)) ^ (4 * R) *
      #(popularLabels P.graph P.live θ') * (140 * L ^ 2) := by
  set Λ := popularLabels P.graph P.live θ
  set Λ' := popularLabels P.graph P.live θ'
  set T := (walkLabels Λ R ×ˢ Λ' ×ˢ walkLabels Λ (2 * R)).image fun q =>
    composeLabel q.1 (composeLabel q.2.1 q.2.2) with hT
  refine (card_le_card fun v hv => ?_).trans
    ((card_openPair_le hL hP (walkLabels Λ R) T).trans ?_)
  · obtain ⟨hv, a, b, hne, hn, ⟨p, hp⟩, x, y, hxy, ⟨q, hq⟩, r, hr⟩ := mem_filter.1 hv
    obtain ⟨l₁, hl₁, h₁⟩ := exists_mem_walkLabels R q hq
    obtain ⟨l₂, hl₂, h₂⟩ :=
      exists_mem_popularLabels hxy.1 (mem_filter.2 ⟨hxy.2.1, hxy.2.2⟩)
    obtain ⟨l₃, hl₃, h₃⟩ := exists_mem_walkLabels (2 * R) r hr
    exact mem_filter.2 ⟨hv, a, mem_of_walk hv p, b, mem_of_walk hxy.2.1 r, hne, hn,
      exists_mem_walkLabels R p hp, _, mem_image.2 ⟨(l₁, l₂, l₃),
        mem_product.2 ⟨hl₁, mem_product.2 ⟨hl₂, hl₃⟩⟩, rfl⟩,
      pairLabel_composeLabel h₁ (pairLabel_composeLabel h₂ h₃)⟩
  · refine Nat.mul_le_mul_right _ ?_
    have h1 : #T ≤ (1 + #Λ) ^ R * (#Λ' * (1 + #Λ) ^ (2 * R)) := by
      refine card_image_le.trans ?_
      rw [card_product, card_product]
      gcongr <;> exact card_walkLabels_le _ _
    calc _ ≤ (1 + #Λ) ^ R * ((1 + #Λ) ^ R * (#Λ' * (1 + #Λ) ^ (2 * R))) :=
          Nat.mul_le_mul (card_walkLabels_le _ R) h1
      _ = _ := by ring

/-- **Two popular components are completely joined** if they are cliques, their sites `v`, `w` have small
degree, `v` is not in `joinBad`, and some edge between them reaches the second threshold. -/
theorem isClique_union_components {G : SimpleGraph ℕ} {U : Finset ℕ} {θ θ' R v w x y : ℕ}
    (hv : v ∈ U) (hw : w ∈ U) (hbad : v ∉ joinBad G U θ θ' R)
    (hcv : G.IsClique {z | (popularOn G U θ).Reachable v z})
    (hcw : G.IsClique {z | (popularOn G U θ).Reachable w z})
    (hdv : #(U.filter (G.Adj v)) < R) (hdw : #(U.filter (G.Adj w)) < R)
    (hx : (popularOn G U θ).Reachable v x) (hy : (popularOn G U θ).Reachable w y)
    (hxy : (popularOn G U θ').Adj x y) :
    G.IsClique {z | (popularOn G U θ).Reachable v z ∨ (popularOn G U θ).Reachable w z} := by
  have hnot : ∀ u, G.IsClique {z | (popularOn G U θ).Reachable u z} → u ∉ walkBad G U θ R := by
    intro u hu hb
    obtain ⟨-, a, b, hab, hn, ⟨p, -⟩, q, -⟩ := mem_filter.1 hb
    exact hn (hu p.reachable q.reachable hab)
  have key : ∀ a b, (popularOn G U θ).Reachable v a → (popularOn G U θ).Reachable w b → a ≠ b →
      G.Adj a b := by
    intro a b ha hb hab
    by_contra hn
    obtain ⟨p, hp⟩ := exists_short_walk hv (hnot v hcv) hdv ha
    obtain ⟨q, hq⟩ := exists_short_walk hv (hnot v hcv) hdv hx
    obtain ⟨r, hr⟩ := exists_short_walk hw (hnot w hcw) hdw hy
    obtain ⟨s, hs⟩ := exists_short_walk hw (hnot w hcw) hdw hb
    refine hbad (mem_filter.2 ⟨hv, a, b, hab, hn, ⟨p, hp⟩, x, y, hxy, ⟨q, hq⟩,
      r.reverse.append s, ?_⟩)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  rintro a (ha | ha) b (hb | hb) hab
  · exact hcv ha hb hab
  · exact key a b ha hb hab
  · exact (key b a hb ha hab.symm).symm
  · exact hcw ha hb hab

/-- The popular components outside `B` are cliques of at least `D` sites, and two of them are completely
joined if some edge between them has a label shared by at least `θ'` ordered pairs of adjacent sites. -/
structure JoinedCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ θ' : ℕ) (D : ℝ) : Prop
    extends ComponentCliques G U B θ D where
  join : ∀ v ∈ U \ B, ∀ w ∈ U \ B, ∀ x y, (popularOn G U θ).Reachable v x →
    (popularOn G U θ).Reachable w y → (popularOn G U θ').Adj x y →
      G.IsClique {z | (popularOn G U θ).Reachable v z ∨ (popularOn G U θ).Reachable w z}

/-- **Only edges with rare labels join clique components partially.** Let `128 A D c ≤ 1` and `ε > 0`.
There is a constant `C'` such that, eventually in `M`, in every final leaf of average degree at most `D`
of a host of at most `A m` sites, for every `d`, outside at most `(√(48 d + 24) + ε) m` live sites the
components of the graph of popular edges, `θ = ⌈c m⌉`, are cliques of at least `d + 2` sites, and two of
them are completely joined if one edge between them is popular for `θ' = ⌈C' m^(1/4)⌉`. -/
theorem exists_joinedCliques {A D c ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            JoinedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊ (d + 2) := by
  -- the number of steps, and a bound on the number of popular labels
  set R := ⌈3 * (D * A) / ε⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * (D * A) / c⌉₊ with hN
  set C' : ℝ := 3 * ((1 + N) ^ (4 * R) * (2 * (D * A)) * 560) / ε with hC'
  have hC0 : 0 < C' := by positivity
  refine ⟨C', hC0, ?_⟩
  filter_upwards [exists_componentCliques hA hD hc hc1 (by positivity : 0 < ε / 3),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ)] with M h1 hx1 C hC hcard P hP hdeg d
  obtain ⟨B₁, hB₁, hB₁c, hcl⟩ := h1 C hC hcard P hP hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0' : 0 ≤ m M := Real.sqrt_nonneg _
  have hquart : m M ^ (1 / 4 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0']
    norm_num
  rw [hquart]
  set x := m M ^ (1 / 8 : ℝ) with hx
  set θ := ⌈c * m M⌉₊ with hθ
  set θ' := ⌈C' * x ^ 2⌉₊ with hθ'
  have hx0 : 0 < x := by linarith
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have hS : (degreeSum P.graph P.live : ℝ) ≤ D * A * m M := by
    rw [mul_assoc]
    exact hdeg.trans (by gcongr)
  -- the number of labels at a threshold
  have hlab : ∀ (t : ℕ) (r : ℝ), 0 < r → r ≤ t →
      (#(popularLabels P.graph P.live t) : ℝ) ≤ 2 * (D * A) * m M / r := by
    intro t r hr hrt
    have h2 := mul_card_popularLabels_le P.graph P.live t
    have h3 : #(adjPairs P.graph P.live) = degreeSum P.graph P.live := by
      simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
    rw [h3] at h2
    rw [le_div_iff₀ hr]
    calc _ ≤ (#(popularLabels P.graph P.live t) : ℝ) * t := by gcongr
      _ ≤ degreeSum P.graph P.live * 2 := by exact_mod_cast h2
      _ ≤ _ := by linarith
  have hΛ : #(popularLabels P.graph P.live θ) ≤ N := by
    have h2 := hlab θ (c * m M) (by positivity) (Nat.le_ceil _)
    rw [mul_div_mul_right _ _ hm0.ne'] at h2
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hΛ' := hlab θ' (C' * x ^ 2) (by positivity) (Nat.le_ceil _)
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  set B₃ := joinBad P.graph P.live θ θ' R with hB₃
  have hc2 : (#B₂ : ℝ) ≤ ε / 3 * m M := by
    have h2 : #B₂ * R ≤ degreeSum P.graph P.live :=
      (card_nsmul_le_sum B₂ (fun v => #(P.live.filter (P.graph.Adj v))) R fun v hv =>
        (mem_filter.1 hv).2).trans (sum_le_sum_of_subset (filter_subset _ _))
    have h3 : (#B₂ : ℝ) * R ≤ D * A * m M := le_trans (by exact_mod_cast h2) hS
    have h4 : 3 * (D * A) / ε ≤ R := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h4
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 hR0 : (0 : ℝ) < R)
    have := mul_le_mul_of_nonneg_right h4 hm0.le
    linarith
  have hc3 : (#B₃ : ℝ) ≤ ε / 3 * m M := by
    have h2 := card_joinBad_le (Nat.ceil_pos.2 hx0) hP θ θ' R
    calc (#B₃ : ℝ) ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (4 * R) *
          #(popularLabels P.graph P.live θ') * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
      _ ≤ (1 + N) ^ (4 * R) * (2 * (D * A) * m M / (C' * x ^ 2)) * (140 * (2 * x) ^ 2) := by
        gcongr
      _ = ε / 3 * m M := by
        rw [hC']
        field_simp
        ring
  refine ⟨B₁ ∪ (B₂ ∪ B₃), union_subset hB₁ (union_subset (filter_subset _ _)
    (filter_subset _ _)), ?_, ?_⟩
  · have h3 : (#(B₁ ∪ (B₂ ∪ B₃)) : ℝ) ≤ #B₁ + (#B₂ + #B₃) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    linarith
  · have hB : ∀ v ∈ P.live \ (B₁ ∪ (B₂ ∪ B₃)), v ∈ P.live \ B₁ ∧ v ∈ P.live ∧
        #(P.live.filter (P.graph.Adj v)) < R ∧ v ∉ B₃ := by
      intro v hv
      obtain ⟨hv, h2⟩ := mem_sdiff.1 hv
      rw [mem_union, mem_union, not_or, not_or] at h2
      exact ⟨mem_sdiff.2 ⟨hv, h2.1⟩, hv, not_le.1 fun h => h2.2.1 (mem_filter.2 ⟨hv, h⟩), h2.2.2⟩
    refine ⟨⟨fun v hv => hcl.clique v (hB v hv).1, fun v hv => hcl.card v (hB v hv).1⟩,
      fun v hv w hw a b ha hb hab => ?_⟩
    obtain ⟨hv₁, hv, hdv, hv₃⟩ := hB v hv
    obtain ⟨hw₁, hw, hdw, -⟩ := hB w hw
    exact isClique_union_components hv hw hv₃ (hcl.clique v hv₁) (hcl.clique w hw₁) hdv hdw ha hb hab

/-- **In leaves of bounded average degree, clique components may be assumed to be joined completely or
only by edges with rare labels.** As `limsup_le_of_deletion_components`, with `JoinedCliques` in place of
`ComponentCliques`: the deletion hypothesis has to hold for some `c > 0` and every `C' > 0`. The
hypothesis is open for these leaves and for leaves of larger average degree. -/
theorem limsup_le_of_deletion_joined (D : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ 1280 * Real.sqrt K * D K * c ≤ 1 ∧
      ∀ C' : ℝ, 0 < C' → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            JoinedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊
              (δ ^ 2 * K / 200)) →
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
  obtain ⟨C', hC', h2⟩ := exists_joinedCliques (by positivity : 0 < 10 * s) hE0 hc hE1
    (by positivity : 0 < δ * s / 3)
  filter_upwards [hK C' hC', h2] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP (hdeg.trans (by gcongr; exact le_max_left _ _)) d
  refine ⟨B, hB, hBc.trans ?_, ⟨h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩, h3.join⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
