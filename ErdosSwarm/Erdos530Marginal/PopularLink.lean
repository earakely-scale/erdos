import ErdosSwarm.Erdos530Marginal.PopularJoin

/-!
# Erdős #530 P9gr: components linked by few edges with medium labels form one clique

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, question (P2) of §7. In
leaves of bounded average degree the components of the graph of popular edges are cliques of `G` outside
a harmless set (`PopularComponent.lean`, P9gm), and one edge that reaches the much lower threshold
`C' m^(1/4)` joins two of them completely (`PopularJoin.lean`, P9go), `m = √M`. P9go does not say
whether two components that are both joined to a third one are joined to each other.

**Lean-checked here.** Say that `z` is `k`-linked to `v` if one gets from `v` to `z` along popular edges
and at most `k` edges of a second threshold `θ'` (`Linked`).
* `card_linkBad_le`: explicit bound for the sites that reach two distinct non-adjacent sites in this way
  with at most `R` popular steps between the edges of the second threshold.
* `isClique_linked`: for every other site with fewer than `R` neighbours, the sites `k`-linked to it form
  a clique of `G`. There is no bound on the popular steps, and no condition on the other components.
* `exists_linkedCliques`: fix `k ≥ 1`, `A`, `D`, `c`, `ε` with `128 A D c ≤ 1`. There is a constant `C'`
  such that in every final leaf of average degree at most `D` of a host of at most `A m` sites, for
  every `d`, this holds with `θ' = ⌈C' m^(1 - 3/(8k))⌉` for all but `(√(48 d + 24) + ε) m` live sites,
  and their popular components have at least `d + 2` sites.
* `LinkedCliques.isClique_union`: so for `k = 1`, `θ' = ⌈C' m^(5/8)⌉`, two components that are both joined
  to the component of such a site by an edge of the second threshold are completely joined to each other.
* `limsup_le_of_deletion_linked`: in the deletion hypothesis of `limsup_le_of_deletion_band_host` one may
  assume this for leaves of average degree at most `D K`, for any functions `D` and `k ≥ 1` of `K`.

**Proof.** At most `2 D A m / θ' = O(m^(3/(8k)))` labels reach the second threshold and `O(1)` labels are
popular. So there are `O(m^(3/8))` composite labels for `k`-linked pairs, `O(m^(3/4))` pairs of them, and
at most `140 L²` ordered pairs of non-adjacent live sites have a given label. As `L ~ m^(1/8)`, this is
at most `ε m` if `C'` is large. If a popular segment were longer than `R`, its first `R + 1` sites would
all be the start or neighbours of it, and the start has fewer than `R` neighbours.

For `k = 1` the threshold is higher than in P9go. Edges with labels shared by fewer than `θ'` pairs are
not controlled here. (P2), (P1) for growing average degree, and the deletion hypothesis stay open, and no
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

open private exists_mem_popularLabels from ErdosSwarm.Erdos530Marginal.PopularPath

/-- `Linked G U θ θ' k v b`: one gets from `v` to `b` along `θ`-popular edges and at most `k` edges that are
popular for `θ'`. -/
def Linked (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, v, b => (popularOn G U θ).Reachable v b
  | k + 1, v, b => Linked G U θ θ' k v b ∨ ∃ x y, Linked G U θ θ' k v x ∧ (popularOn G U θ').Adj x y ∧
      (popularOn G U θ).Reachable y b

/-- As `Linked`, with at most `R` popular steps before, between and after the edges popular for `θ'`. -/
def ShortLinked (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' R : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, v, b => ∃ p : (popularOn G U θ).Walk v b, p.length ≤ R
  | k + 1, v, b => ShortLinked G U θ θ' R k v b ∨ ∃ x y, ShortLinked G U θ θ' R k v x ∧
      (popularOn G U θ').Adj x y ∧ ∃ p : (popularOn G U θ).Walk y b, p.length ≤ R

/-- The labels of the pairs in `ShortLinked`, for the label sets `Λ` and `Λ'` of the two thresholds. -/
noncomputable def linkLabels (Λ Λ' : Finset (Bool × ℤ)) (R : ℕ) : ℕ → Finset (Bool × ℤ)
  | 0 => walkLabels Λ R
  | k + 1 => linkLabels Λ Λ' R k ∪ (linkLabels Λ Λ' R k ×ˢ Λ' ×ˢ walkLabels Λ R).image fun q =>
      composeLabel q.1 (composeLabel q.2.1 q.2.2)

theorem card_linkLabels_le (Λ Λ' : Finset (Bool × ℤ)) (R k : ℕ) :
    #(linkLabels Λ Λ' R k) ≤ (1 + #Λ) ^ (R * (k + 1)) * (1 + #Λ') ^ k := by
  induction k with
  | zero => simpa [linkLabels] using card_walkLabels_le Λ R
  | succ k ih =>
    have h1 : 1 ≤ (1 + #Λ) ^ R := Nat.one_le_pow _ _ (by omega)
    rw [linkLabels]
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    rw [card_product, card_product]
    calc _ ≤ #(linkLabels Λ Λ' R k) * (1 + #Λ) ^ R +
          #(linkLabels Λ Λ' R k) * (#Λ' * (1 + #Λ) ^ R) := by
          gcongr
          · exact Nat.le_mul_of_pos_right _ h1
          · exact card_walkLabels_le _ _
      _ = #(linkLabels Λ Λ' R k) * ((1 + #Λ) ^ R * (1 + #Λ')) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem ShortLinked.mem {G : SimpleGraph ℕ} {U : Finset ℕ} {θ θ' R k v b : ℕ} (hv : v ∈ U)
    (h : ShortLinked G U θ θ' R k v b) : b ∈ U := by
  induction k generalizing b with
  | zero => exact mem_of_walk hv h.choose
  | succ k ih =>
    obtain h | ⟨x, y, -, hxy, p, -⟩ := h
    · exact ih h
    · exact mem_of_walk hxy.2.1 p

theorem ShortLinked.exists_label {G : SimpleGraph ℕ} {U : Finset ℕ} {θ θ' R k v b : ℕ}
    (h : ShortLinked G U θ θ' R k v b) :
    ∃ l ∈ linkLabels (popularLabels G U θ) (popularLabels G U θ') R k,
      pairLabel l.1 (v, b) = l.2 := by
  induction k generalizing b with
  | zero =>
    obtain ⟨p, hp⟩ := h
    exact exists_mem_walkLabels R p hp
  | succ k ih =>
    obtain h | ⟨x, y, h, hxy, p, hp⟩ := h
    · obtain ⟨l, hl, h1⟩ := ih h
      exact ⟨l, mem_union_left _ hl, h1⟩
    · obtain ⟨l₁, hl₁, h₁⟩ := ih h
      obtain ⟨l₂, hl₂, h₂⟩ := exists_mem_popularLabels hxy.1 (mem_filter.2 ⟨hxy.2.1, hxy.2.2⟩)
      obtain ⟨l₃, hl₃, h₃⟩ := exists_mem_walkLabels R p hp
      exact ⟨_, mem_union_right _ (mem_image.2 ⟨(l₁, l₂, l₃),
        mem_product.2 ⟨hl₁, mem_product.2 ⟨hl₂, hl₃⟩⟩, rfl⟩),
        pairLabel_composeLabel h₁ (pairLabel_composeLabel h₂ h₃)⟩

/-- The sites `v` with two distinct sites that are not adjacent and both `ShortLinked` to `v`. -/
noncomputable def linkBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' R k : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a b, a ≠ b ∧ ¬ G.Adj a b ∧ ShortLinked G U θ θ' R k v a ∧
    ShortLinked G U θ θ' R k v b

/-- **Few sites are linked to an open pair, explicit form.** -/
theorem card_linkBad_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ θ' R k : ℕ) :
    #(linkBad P.graph P.live θ θ' R k) ≤ (1 + #(popularLabels P.graph P.live θ)) ^ (2 * (R * (k + 1))) *
      (1 + #(popularLabels P.graph P.live θ')) ^ (2 * k) * (140 * L ^ 2) := by
  set T := linkLabels (popularLabels P.graph P.live θ) (popularLabels P.graph P.live θ') R k
  refine (card_le_card fun v hv => ?_).trans ((card_openPair_le hL hP T T).trans ?_)
  · obtain ⟨hv, a, b, hne, hn, ha, hb⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hv, a, ha.mem hv, b, hb.mem hv, hne, hn, ha.exists_label, hb.exists_label⟩
  · refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ _ := Nat.mul_le_mul (card_linkLabels_le _ _ R k) (card_linkLabels_le _ _ R k)
      _ = _ := by ring

theorem ShortLinked.refl (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' R k v : ℕ) :
    ShortLinked G U θ θ' R k v v := by
  induction k with
  | zero => exact ⟨.nil, Nat.zero_le _⟩
  | succ k ih => exact .inl ih

/-- A popular walk whose first `R` steps stay among `v` and its neighbours can be replaced by one of at most
`R` steps if `v` has fewer than `R` neighbours. -/
theorem exists_short_walk_of_forall {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R v y b : ℕ} (hy : y ∈ U)
    (hdeg : #(U.filter (G.Adj v)) < R)
    (h : ∀ z, (∃ p : (popularOn G U θ).Walk y z, p.length ≤ R) → z = v ∨ G.Adj v z)
    (hb : (popularOn G U θ).Reachable y b) :
    ∃ p : (popularOn G U θ).Walk y b, p.length ≤ R := by
  obtain ⟨p, hp, -⟩ := hb.exists_path_of_dist
  refine ⟨p, not_lt.1 fun hR => ?_⟩
  have h1 : #(range (R + 1)) ≤ #(insert v (U.filter (G.Adj v))) := by
    refine card_le_card_of_injOn p.getVert (fun i hi => ?_) fun i hi j hj hij => ?_
    · have hi' := mem_range.1 (mem_coe.1 hi)
      refine mem_coe.2 (mem_insert.2 ((h _ ⟨p.take i, ?_⟩).imp_right fun h2 =>
        mem_filter.2 ⟨mem_of_walk hy (p.take i), h2⟩))
      exact (p.take_length i).trans_le ((min_le_left _ _).trans (by omega))
    · have hi' := mem_range.1 (mem_coe.1 hi)
      have hj' := mem_range.1 (mem_coe.1 hj)
      exact hp.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) hij
  have h2 := card_insert_le v (U.filter (G.Adj v))
  rw [card_range] at h1
  omega

/-- **Links from a site of small degree are short**, unless it is in `linkBad`. -/
theorem Linked.short {G : SimpleGraph ℕ} {U : Finset ℕ} {θ θ' R k v b : ℕ} (hv : v ∈ U)
    (hbad : v ∉ linkBad G U θ θ' R k) (hdeg : #(U.filter (G.Adj v)) < R)
    (h : Linked G U θ θ' k v b) : ShortLinked G U θ θ' R k v b := by
  have key : ∀ z, ShortLinked G U θ θ' R k v z → z = v ∨ G.Adj v z := fun z hz => by
    by_contra hn
    rw [not_or] at hn
    exact hbad (mem_filter.2 ⟨hv, v, z, Ne.symm hn.1, hn.2, .refl .., hz⟩)
  clear hbad
  induction k generalizing b with
  | zero => exact exists_short_walk_of_forall hv hdeg key h
  | succ k ih =>
    have key' := fun z hz => key z (.inl hz)
    obtain h | ⟨x, y, hx, hxy, hb⟩ := h
    · exact .inl (ih h key')
    · have hx' := ih hx key'
      exact .inr ⟨x, y, hx', hxy, exists_short_walk_of_forall hxy.2.1 hdeg
        (fun z hz => key z (.inr ⟨x, y, hx', hxy, hz⟩)) hb⟩

/-- **The sites linked to a site of small degree form a clique**, unless it is in `linkBad`. -/
theorem isClique_linked {G : SimpleGraph ℕ} {U : Finset ℕ} {θ θ' R k v : ℕ} (hv : v ∈ U)
    (hbad : v ∉ linkBad G U θ θ' R k) (hdeg : #(U.filter (G.Adj v)) < R) :
    G.IsClique {z | Linked G U θ θ' k v z} := by
  intro a ha b hb hab
  by_contra hn
  exact hbad (mem_filter.2 ⟨hv, a, b, hab, hn, Linked.short hv hbad hdeg ha,
    Linked.short hv hbad hdeg hb⟩)

/-- The popular components outside `B` are cliques of at least `D` sites, and for `v` outside `B` all sites
that are `k`-linked to `v` form one clique. -/
structure LinkedCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ θ' k : ℕ) (D : ℝ) : Prop
    extends ComponentCliques G U B θ D where
  link : ∀ v ∈ U \ B, G.IsClique {z | Linked G U θ θ' k v z}

/-- **Being joined by an edge of the second threshold is transitive through sites outside `B`.** If edges
popular for `θ'` lead from the popular component of `v` to those of `w₁` and `w₂`, then the union of the
three components is a clique. Only `v` has to be outside `B`. -/
theorem LinkedCliques.isClique_union {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ θ' : ℕ} {D : ℝ}
    (h : LinkedCliques G U B θ θ' 1 D) {v w₁ w₂ x₁ y₁ x₂ y₂ : ℕ} (hv : v ∈ U \ B)
    (hx₁ : (popularOn G U θ).Reachable v x₁) (hxy₁ : (popularOn G U θ').Adj x₁ y₁)
    (hy₁ : (popularOn G U θ).Reachable w₁ y₁)
    (hx₂ : (popularOn G U θ).Reachable v x₂) (hxy₂ : (popularOn G U θ').Adj x₂ y₂)
    (hy₂ : (popularOn G U θ).Reachable w₂ y₂) :
    G.IsClique {z | (popularOn G U θ).Reachable v z ∨ (popularOn G U θ).Reachable w₁ z ∨
      (popularOn G U θ).Reachable w₂ z} := by
  refine (h.link v hv).subset ?_
  rintro z (hz | hz | hz)
  · exact .inl hz
  · exact .inr ⟨x₁, y₁, hx₁, hxy₁, hy₁.symm.trans hz⟩
  · exact .inr ⟨x₂, y₂, hx₂, hxy₂, hy₂.symm.trans hz⟩

/-- **Components linked by at most `k` edges with medium labels form one clique.** Let `k ≥ 1`,
`128 A D c ≤ 1` and `ε > 0`. There is a constant `C'` such that, eventually in `M`, in every final leaf of
average degree at most `D` of a host of at most `A m` sites, for every `d`, for all but
`(√(48 d + 24) + ε) m` live sites `v` the popular component of `v`, `θ = ⌈c m⌉`, is a clique of at least
`d + 2` sites, and all sites that are `k`-linked to `v` for `θ' = ⌈C' m^(1 - 3/(8k))⌉` form one clique. -/
theorem exists_linkedCliques {A D c ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            LinkedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 - 3 / (8 * k) : ℝ)⌉₊ k (d + 2) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set R := ⌈3 * (D * A) / ε⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * (D * A) / c⌉₊ with hN
  set T : ℝ := (1 + N) ^ (2 * (R * (k + 1))) * 560 with hT
  have hT0 : 0 < T := by positivity
  set q : ℝ := min 1 (ε / (3 * T)) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hqT : q ^ (2 * k) * T ≤ ε / 3 := by
    have h1 : q ^ (2 * k) ≤ q := pow_le_of_le_one hq0.le (min_le_left _ _) (by omega)
    have h2 : q * (3 * T) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h1 hT0.le
    linarith
  have hC0 : 0 < 4 * (D * A) / q := by positivity
  refine ⟨4 * (D * A) / q, hC0, ?_⟩
  have hm : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [exists_componentCliques hA hD hc hc1 (by positivity : 0 < ε / 3),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ),
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 / (8 * k))).comp hm).eventually_ge_atTop
      (2 / q)] with M h1 hx1 hy C hC hcard P hP hdeg d
  obtain ⟨B₁, hB₁, hB₁c, hcl⟩ := h1 C hC hcard P hP hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0' : 0 ≤ m M := Real.sqrt_nonneg _
  set θ' := ⌈4 * (D * A) / q * m M ^ (1 - 3 / (8 * k) : ℝ)⌉₊ with hθ'
  have hx0 : 0 < m M ^ (1 / 8 : ℝ) := by linarith
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hyx : (m M ^ (3 / (8 * k) : ℝ)) ^ (2 * k) = (m M ^ (1 / 8 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0', ← Real.rpow_natCast, ← Real.rpow_mul hm0']
    congr 1
    push_cast
    field_simp
    norm_num
  have hyθ : m M ^ (1 - 3 / (8 * k) : ℝ) = m M / m M ^ (3 / (8 * k) : ℝ) := by
    rw [Real.rpow_sub hm0, Real.rpow_one]
  replace hy : 2 / q ≤ m M ^ (3 / (8 * k) : ℝ) := hy
  set x := m M ^ (1 / 8 : ℝ) with hx
  set y := m M ^ (3 / (8 * k) : ℝ) with hydef
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  set θ := ⌈c * m M⌉₊ with hθ
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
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
  have hΛ' : 1 + (#(popularLabels P.graph P.live θ') : ℝ) ≤ q * y := by
    have h2 := hlab θ' (4 * (D * A) / q * (m M / y)) (by positivity) (by
      rw [hθ', hyθ]; exact Nat.le_ceil _)
    have h3 : 2 * (D * A) * m M / (4 * (D * A) / q * (m M / y)) = q * y / 2 := by
      field_simp
      norm_num
    rw [h3] at h2
    rw [div_le_iff₀ hq0] at hy
    linarith
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  set B₃ := linkBad P.graph P.live θ θ' R k with hB₃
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
    have h2 := card_linkBad_le (Nat.ceil_pos.2 hx0) hP θ θ' R k
    calc (#B₃ : ℝ) ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (2 * (R * (k + 1))) *
          (1 + (#(popularLabels P.graph P.live θ') : ℝ)) ^ (2 * k) * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by
          exact_mod_cast h2
      _ ≤ (1 + N) ^ (2 * (R * (k + 1))) * (q * y) ^ (2 * k) * (140 * (2 * x) ^ 2) := by gcongr
      _ = q ^ (2 * k) * T * (y ^ (2 * k) * x ^ 2) := by rw [hT, mul_pow]; ring
      _ = q ^ (2 * k) * T * x ^ 8 := by rw [hyx]; ring
      _ ≤ ε / 3 * x ^ 8 := by gcongr
      _ = _ := by rw [hμ8]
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
      fun v hv => ?_⟩
    obtain ⟨-, hv, hdv, hv₃⟩ := hB v hv
    exact isClique_linked hv hv₃ hdv

/-- **In leaves of bounded average degree, components linked by at most `k` edges with medium labels may be
assumed to form one clique.** As `limsup_le_of_deletion_joined`, with `LinkedCliques` in place of
`JoinedCliques`: the deletion hypothesis has to hold for some `c > 0` and every `C' > 0`. Here `D` and
`k ≥ 1` are any functions of `K`. The hypothesis is open for these leaves and for leaves of larger average
degree. -/
theorem limsup_le_of_deletion_linked (D : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ K, 0 < k K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ 1280 * Real.sqrt K * D K * c ≤ 1 ∧
      ∀ C' : ℝ, 0 < C' → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            LinkedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 - 3 / (8 * k K) : ℝ)⌉₊ (k K)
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
  obtain ⟨C', hC', h2⟩ := exists_linkedCliques (by positivity : 0 < 10 * s) hE0 hc hE1
    (by positivity : 0 < δ * s / 3) (hk K)
  filter_upwards [hK C' hC', h2] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP (hdeg.trans (by gcongr; exact le_max_left _ _)) d
  refine ⟨B, hB, hBc.trans ?_, ⟨h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩, h3.link⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
