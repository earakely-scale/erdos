import ErdosSwarm.Erdos530Marginal.LargeCliques

/-!
# Erdős #530 P9gk: large final leaves are closed along paths of three popular edges

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 5 for paths of three
edges. An edge is popular if at least `θ` ordered pairs of adjacent live sites share its difference or
its sum (`PopularClique.lean`). P9gg treats paths of two popular edges.

**Lean-checked here**, with `m = √M` and `n` live sites:
* `cube_mul_card_popularPathBad_le`: at most `1120 n³ L⁵ / θ³` sites `v` have popular edges `a v`,
  `v w`, `w b` with `a ≠ b` not adjacent.
* `isClique_popularNbrs_union`: so for a popular edge between two sites that are not exceptional, the
  popular neighbours of its two ends together form one clique.
* `eventually_card_popularPathBad_le`: with `θ = ⌈c m^(7/8)⌉` and a host of at most `A m` sites, there
  are at most `35840 (A / c)³ m` such `v`.
* `card_popularDegree_le_const`: with the same `θ`, at most `√(48 D + 512 c + 20) m` live sites have at
  most `D` popular neighbours.
* `exists_pathClosed`: in hosts of at most `a √K m` sites, `K` large, both hold outside `δ √K m` sites,
  with popular degree at least `δ² K / 200`.
* `limsup_le_of_deletion_paths`: in the deletion hypothesis of `limsup_le_of_deletion_band` one may
  assume this structure, and hosts of at most `10 √K m` sites.

**Proof.** Three popular labels along a path `a, v, w, b` determine the difference or the sum of `a` and
`b`. At most `2 n L / θ` labels are popular, and at most `140 L²` ordered pairs of non-adjacent sites
have a given label. With `θ` of order `m^(7/8)` this gives a constant times `m`, and the constant is
small against `√K` if `c = √K` and the host has `O(√K m)` sites. That bound on the host comes from the
proof of the conditional theorem (`eventually_ell_lt_of_deletion_sidon_host`).

Paths of four popular edges are not controlled, nor are edges that are not popular. The deletion
hypothesis is open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_degree)
open scoped Classical Topology

/-- The sites `v` with popular edges `a v`, `v w`, `w b` such that `a` and `b` are distinct and not
adjacent. -/
noncomputable def popularPathBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a ∈ popularNbrs G U θ v, ∃ w ∈ popularNbrs G U θ v,
    ∃ b ∈ popularNbrs G U θ w, a ≠ b ∧ ¬ G.Adj a b

/-- Popular edges have a popular label. -/
private lemma exists_mem_popularLabels {G : SimpleGraph ℕ} {U : Finset ℕ} {θ v x : ℕ} (hv : v ∈ U)
    (hx : x ∈ popularNbrs G U θ v) : ∃ l ∈ popularLabels G U θ, pairLabel l.1 (v, x) = l.2 := by
  obtain ⟨hx, -, b, hb⟩ := mem_filter.1 hx
  exact ⟨(b, pairLabel b (v, x)), mem_filter.2 ⟨mem_image.2
    ⟨(b, v, x), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hv, hx⟩⟩, rfl⟩, hb⟩, rfl⟩

/-- **Few middles of open popular paths, explicit form.** -/
theorem cube_mul_card_popularPathBad_le {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ : ℕ) :
    θ ^ 3 * #(popularPathBad P.graph P.live θ) ≤ 1120 * #P.live ^ 3 * L ^ 5 := by
  set Λ := popularLabels P.graph P.live θ with hΛ
  -- the middles of open paths with three given labels
  let D (l : (Bool × ℤ) × (Bool × ℤ) × Bool × ℤ) := P.live.filter fun v =>
    ∃ a ∈ P.live, ∃ w ∈ P.live, ∃ b ∈ P.live, pairLabel l.1.1 (v, a) = l.1.2 ∧
      pairLabel l.2.1.1 (v, w) = l.2.1.2 ∧ pairLabel l.2.2.1 (w, b) = l.2.2.2 ∧
        a ≠ b ∧ ¬ P.graph.Adj a b
  have hD : ∀ l ∈ Λ ×ˢ Λ ×ˢ Λ, #(D l) ≤ 140 * L ^ 2 := by
    rintro ⟨⟨β₁, c₁⟩, ⟨β₂, c₂⟩, β₃, c₃⟩ -
    refine le_trans ?_ (card_nonedge_label_le (by omega : 0 < L) hP (β₁ == (β₂ == β₃))
      (c₃ + (if β₃ then c₂ else -c₂) + if β₁ = (β₂ == β₃) then -c₁ else c₁))
    refine card_le_card_of_forall_subsingleton (fun v p => pairLabel β₁ (v, p.1) = c₁)
      (fun v hv => ?_) fun p _ v hv w hw => ?_
    · obtain ⟨-, a, ha, w, -, b, hb, h1, h2, h3, hne, hn⟩ := mem_filter.1 hv
      refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hne, hn, ?_⟩, h1⟩
      dsimp only at h1 h2 h3
      subst h1 h2 h3
      cases β₁ <;> cases β₂ <;> cases β₃ <;> simp [pairLabel] <;> ring
    · have h : pairLabel β₁ (v, p.1) = pairLabel β₁ (w, p.1) := hv.2.trans hw.2.symm
      cases β₁ <;> simpa [pairLabel] using h
  have hsub : popularPathBad P.graph P.live θ ⊆ (Λ ×ˢ Λ ×ˢ Λ).biUnion D := by
    intro v hv
    obtain ⟨hv, a, ha, w, hw, b, hb, hne, hn⟩ := mem_filter.1 hv
    have hwU := (mem_filter.1 hw).1
    obtain ⟨l₁, hl₁, h₁⟩ := exists_mem_popularLabels hv ha
    obtain ⟨l₂, hl₂, h₂⟩ := exists_mem_popularLabels hv hw
    obtain ⟨l₃, hl₃, h₃⟩ := exists_mem_popularLabels hwU hb
    exact mem_biUnion.2 ⟨(l₁, l₂, l₃), mem_product.2 ⟨hl₁, mem_product.2 ⟨hl₂, hl₃⟩⟩,
      mem_filter.2 ⟨hv, a, (mem_filter.1 ha).1, w, hwU, b, (mem_filter.1 hb).1, h₁, h₂, h₃,
        hne, hn⟩⟩
  have h1 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hD)
  rw [card_product, card_product] at h1
  have h2 : #Λ * θ ≤ 2 * (#P.live * L) := by
    have h3 : #(adjPairs P.graph P.live) ≤ #P.live * L := by
      have h4 : #(adjPairs P.graph P.live) = ∑ v ∈ P.live, #(P.live.filter (P.graph.Adj v)) := by
        simp only [adjPairs, card_eq_sum_ones, sum_filter, sum_product]
      rw [h4]
      exact sum_le_card_nsmul _ _ _ (final_degree hL hP)
    have h4 := mul_card_popularLabels_le P.graph P.live θ
    rw [← hΛ] at h4
    omega
  calc θ ^ 3 * #(popularPathBad P.graph P.live θ)
      ≤ θ ^ 3 * (#Λ * (#Λ * #Λ) * (140 * L ^ 2)) := Nat.mul_le_mul_left _ h1
    _ = (#Λ * θ) ^ 3 * (140 * L ^ 2) := by ring
    _ ≤ (2 * (#P.live * L)) ^ 3 * (140 * L ^ 2) := by gcongr
    _ = _ := by ring

/-- **The popular neighbours of both ends of a popular edge form one clique**, unless one of the ends
is exceptional. -/
theorem isClique_popularNbrs_union {G : SimpleGraph ℕ} {U : Finset ℕ} {θ v w : ℕ} (hv : v ∈ U)
    (hw : w ∈ U) (h1 : v ∉ popularBad G U θ) (h2 : w ∉ popularBad G U θ)
    (h3 : v ∉ popularPathBad G U θ) (h : (popularGraph G U θ).Adj v w) :
    G.IsClique ((popularNbrs G U θ v ∪ popularNbrs G U θ w : Finset ℕ) : Set ℕ) := by
  have key : ∀ a ∈ popularNbrs G U θ v, ∀ b ∈ popularNbrs G U θ w, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hn
    exact h3 (mem_filter.2 ⟨hv, a, ha, w, mem_filter.2 ⟨hw, h⟩, b, hb, hab, hn⟩)
  intro a ha b hb hab
  rcases mem_union.1 (mem_coe.1 ha) with ha | ha <;> rcases mem_union.1 (mem_coe.1 hb) with hb | hb
  · exact isClique_insert_popularNbrs hv h1 (.inr ha) (.inr hb) hab
  · exact key a ha b hb hab
  · exact (key b hb a ha hab.symm).symm
  · exact isClique_insert_popularNbrs hw h2 (.inr ha) (.inr hb) hab

private lemma popularNbrs_eq (G : SimpleGraph ℕ) (U : Finset ℕ) (θ v : ℕ) :
    U.filter ((popularGraph G U θ).Adj v) = popularNbrs G U θ v :=
  filter_congr fun _ _ => Iff.rfl

/-- The threshold `⌈c m^(7/8)⌉`. -/
noncomputable def pathThreshold (c : ℝ) (M : ℕ) : ℕ := ⌈c * m M ^ (7 / 8 : ℝ)⌉₊

private lemma rpow_seven (M : ℕ) : m M ^ (7 / 8 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
  norm_num

/-- **Few middles of open popular paths.** With threshold `c m^(7/8)` and a host of at most `A m`
sites, there are at most `35840 (A / c)³ m` of them. -/
theorem eventually_card_popularPathBad_le {A c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, ∀ C : Finset ℕ, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (#(popularPathBad P.graph P.live (pathThreshold c M)) : ℝ) ≤
          35840 * (A / c) ^ 3 * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1024 : ℝ)] with M hμ C hC P hP
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hθ : c * (m M ^ (1 / 8 : ℝ)) ^ 7 ≤ pathThreshold c M := by
    rw [← rpow_seven]
    exact Nat.le_ceil _
  set x := m M ^ (1 / 8 : ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hL : 1024 ≤ ⌈x⌉₊ := by exact_mod_cast hμ.trans (Nat.le_ceil x)
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
  have h1 : (pathThreshold c M : ℝ) ^ 3 * #(popularPathBad P.graph P.live (pathThreshold c M)) ≤
      1120 * (#P.live : ℝ) ^ 3 * (⌈x⌉₊ : ℝ) ^ 5 := by
    exact_mod_cast cube_mul_card_popularPathBad_le hL hP (pathThreshold c M)
  have hn : (#P.live : ℝ) ≤ A * x ^ 8 := by
    rw [hμ8]
    exact le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hC
  have hA : 0 ≤ A * x ^ 8 := (Nat.cast_nonneg _).trans hn
  rw [← hμ8]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (c * x ^ 7) ^ 3)
  calc _ ≤ (pathThreshold c M : ℝ) ^ 3 * _ := by gcongr
    _ ≤ _ := h1
    _ ≤ 1120 * (A * x ^ 8) ^ 3 * (2 * x) ^ 5 := by gcongr
    _ = _ := by field_simp; ring

/-- **Few sites have a small popular degree**, with threshold `c m^(7/8)`. Eventually in `M`: for every
`D`, at most `√(48 D + 512 c + 20) m` live sites of a final leaf have at most `D` popular
neighbours. -/
theorem card_popularDegree_le_const {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ D : ℕ,
        (#(P.live.filter fun v => #(popularNbrs P.graph P.live (pathThreshold c M) v) ≤ D) : ℝ) ≤
          Real.sqrt (48 * D + 512 * c + 20) * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 / c)] with M hμ hμc C hC P hP D
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hθ : (pathThreshold c M : ℝ) ≤ c * (m M ^ (1 / 8 : ℝ)) ^ 7 + 1 := by
    rw [← rpow_seven]
    exact (Nat.ceil_lt_add_one (mul_nonneg hc.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))).le
  set X := P.live.filter fun v => #(popularNbrs P.graph P.live (pathThreshold c M) v) ≤ D with hX
  set θ := pathThreshold c M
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
  have hm1 : 1 ≤ m M := by rw [← hμ8]; exact one_le_pow₀ hx1
  have hm2 : 2 ≤ m M := by
    rw [← hμ8]
    exact le_trans (le_trans (by norm_num) hμ) (le_self_pow₀ hx1 (by norm_num))
  -- the two error terms
  have herr : 20864 * (L : ℝ) ^ 3 + 32 * (L * θ) ≤ (128 * c + 1) * m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL2 3
      linarith [mul_pow 2 x 3]
    have b : (166912 : ℝ) ≤ x ^ 5 :=
      le_trans (le_trans (by norm_num) hμ) (le_self_pow₀ hx1 (by norm_num))
    have e : 166912 * x ^ 3 ≤ x ^ 8 := by
      rw [show x ^ 8 = x ^ 5 * x ^ 3 by ring]
      gcongr
    have d : 1 ≤ c * x ^ 7 := by
      rw [div_le_iff₀ hc] at hμc
      have := le_self_pow₀ hx1 (by norm_num : (7 : ℕ) ≠ 0)
      nlinarith
    have f : (L : ℝ) * θ ≤ 2 * x * (2 * (c * x ^ 7)) := by
      gcongr
      linarith
    rw [← hμ8]
    linarith
  have hXU : X ⊆ P.live := filter_subset _ _
  have key := card_mul_pred_sq_le_popular hL hP hXU (hXU.trans ((live_subset_of_mem_leavesT hP).trans hC)) θ
  have hD : (degreeSum (popularGraph P.graph P.live θ) X : ℝ) ≤ #X * D := by
    have : degreeSum (popularGraph P.graph P.live θ) X ≤ #X * D := by
      refine (sum_le_card_nsmul X _ D fun v hv => ?_).trans_eq (smul_eq_mul ..)
      refine (card_le_card fun w hw => ?_).trans (mem_filter.1 hv).2
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
    exact_mod_cast this
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  clear_value X
  rcases le_or_gt (#X : ℝ) (m M) with hna | hna
  · exact hna.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_sqrt.2 (by linarith)))
  have h0 : 1 ≤ #X := by
    have : (1 : ℝ) < #X := hm1.trans_lt hna
    exact_mod_cast this.le
  have key' : (#X : ℝ) * (#X - 1) ^ 2 ≤ m M ^ 2 * (20864 * L ^ 3 + 32 * (L * θ) +
      12 * degreeSum (popularGraph P.graph P.live θ) X + 4 * #X) := by
    rw [hM2]
    have := (Nat.cast_le (α := ℝ)).2 key
    push_cast [Nat.cast_sub h0] at this
    exact this
  generalize (degreeSum (popularGraph P.graph P.live θ) X : ℝ) = S at *
  generalize (#X : ℝ) = n at *
  generalize 20864 * (L : ℝ) ^ 3 + 32 * (L * θ) = E at *
  generalize (D : ℝ) = d at *
  generalize m M = a at *
  have hn0 : 0 < n := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : (n / 2) ^ 2 ≤ (n - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : E + 12 * S + 4 * n ≤ n * (128 * c + 12 * d + 5) := by
    have : (128 * c + 1) * a ≤ (128 * c + 1) * n := by gcongr
    linarith
  have h3 : (n - 1) ^ 2 ≤ a ^ 2 * (128 * c + 12 * d + 5) := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc _ ≤ _ := key'
      _ ≤ a ^ 2 * (n * (128 * c + 12 * d + 5)) := by gcongr
      _ = _ := by ring
  linarith

/-- All but few sites of a leaf `(G, U)` lie in cliques formed by a subgraph `H`: outside an
exceptional set `B`, every site has at least `D` neighbours in `H` and forms a clique of `G` with
them, and for every edge of `H` the neighbours of its two ends in `H` together form a clique of `G`.
Also, the first and the last site of a path `a, v, w, b` in `H` are equal or adjacent in `G` if `v` is
not in `B`, even if `w` is. -/
structure PathClosed (G H : SimpleGraph ℕ) (U B : Finset ℕ) (D : ℝ) : Prop where
  le : H ≤ G
  degree : ∀ v ∈ U \ B, D ≤ #(U.filter (H.Adj v))
  clique : ∀ v ∈ U \ B, G.IsClique (insert v (U.filter (H.Adj v)) : Set ℕ)
  union : ∀ v ∈ U \ B, ∀ w ∈ U \ B, H.Adj v w →
    G.IsClique ((U.filter (H.Adj v) ∪ U.filter (H.Adj w) : Finset ℕ) : Set ℕ)
  path : ∀ v ∈ U \ B, ∀ a ∈ U, ∀ w ∈ U, ∀ b ∈ U, H.Adj v a → H.Adj v w → H.Adj w b → a ≠ b → G.Adj a b

/-- **Large final leaves are closed along paths of three popular edges.** For every `a, δ > 0` and all
large `K`, eventually in `M`: every final leaf of every host of at most `a √K m` sites has a subgraph
`H` as in `PathClosed`, with at most `δ √K m` exceptional sites and `D = δ² K / 200`. -/
theorem exists_pathClosed {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ a * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ H, ∃ B ⊆ P.live, (#B : ℝ) ≤ δ * Real.sqrt K * m M ∧
          PathClosed P.graph H P.live B (δ ^ 2 * K / 200) := by
  have hs : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop 1, hs.eventually_ge_atTop (100000 / δ ^ 2),
    hs.eventually_ge_atTop (3 * (35840 * a ^ 3 + 1) / δ)] with K hK1 hK2 hK3
  set s := Real.sqrt K with hsdef
  have hs0 : 0 < s := by linarith
  have hsK : s ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  have hθ : Tendsto (fun M : ℕ => (pathThreshold s M : ℝ) / m M ^ (3 / 4 : ℝ)) atTop atTop := by
    have hm : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hm)
    filter_upwards [hm.eventually_gt_atTop 0] with M hM
    rw [Function.comp_apply, le_div_iff₀ (by positivity), ← Real.rpow_add hM]
    refine le_trans ?_ (Nat.le_ceil _)
    norm_num
    exact le_mul_of_one_le_left (by positivity) hK1
  filter_upwards [card_popularDegree_le_const hs0,
    eventually_card_popularBad_le hθ (by positivity : 0 < a * s) one_pos,
    eventually_card_popularPathBad_le (A := a * s) hs0] with M h1 h2 h3 C hC hcard P hP
  set θ := pathThreshold s M
  set D := ⌊δ ^ 2 * K / 200⌋₊
  have hD : (D : ℝ) ≤ δ ^ 2 * K / 200 := Nat.floor_le (by positivity)
  set B₁ := P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ D with hB₁
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  refine ⟨popularGraph P.graph P.live θ,
    B₁ ∪ (popularBad P.graph P.live θ ∪ popularPathBad P.graph P.live θ),
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)), ?_, ?_⟩
  · have h4 : Real.sqrt (48 * D + 512 * s + 20) ≤ 2 / 3 * (δ * s) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, hsK]
      rw [div_le_iff₀ (by positivity)] at hK2
      have h5 : 100000 * s ≤ δ ^ 2 * K := by
        rw [← hsK]
        nlinarith
      linarith
    have h5 : 35840 * a ^ 3 + 1 ≤ 1 / 3 * (δ * s) := by
      rw [div_le_iff₀ hδ] at hK3
      linarith
    have h6 := h1 C hC P hP D
    have h7 := h2 C hcard P hP
    have h8 := h3 C hcard P hP
    rw [mul_div_cancel_right₀ _ hs0.ne'] at h8
    have h9 := mul_le_mul_of_nonneg_right h4 hm0
    have h10 := mul_le_mul_of_nonneg_right h5 hm0
    have h11 : (#(B₁ ∪ (popularBad P.graph P.live θ ∪ popularPathBad P.graph P.live θ)) : ℝ) ≤
        #B₁ + (#(popularBad P.graph P.live θ) + #(popularPathBad P.graph P.live θ)) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    linarith
  · have hB : ∀ v ∈ P.live \ (B₁ ∪ (popularBad P.graph P.live θ ∪ popularPathBad P.graph P.live θ)),
        v ∈ P.live ∧ v ∉ B₁ ∧ v ∉ popularBad P.graph P.live θ ∧
          v ∉ popularPathBad P.graph P.live θ := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
      exact ⟨h1, fun h => h2 (mem_union_left _ h),
        fun h => h2 (mem_union_right _ (mem_union_left _ h)),
        fun h => h2 (mem_union_right _ (mem_union_right _ h))⟩
    refine ⟨fun _ _ h => h.1, fun v hv => ?_, fun v hv => ?_, fun v hv w hw h => ?_,
      fun v hv a ha w hw b hb h1 h2 h3 hab => ?_⟩
    · obtain ⟨hv, hb, -⟩ := hB v hv
      have h4 : D < #(popularNbrs P.graph P.live θ v) := by
        by_contra h
        exact hb (mem_filter.2 ⟨hv, not_lt.1 h⟩)
      rw [popularNbrs_eq]
      exact (Nat.lt_of_floor_lt h4).le
    · obtain ⟨hv, -, hb, -⟩ := hB v hv
      rw [popularNbrs_eq]
      exact isClique_insert_popularNbrs hv hb
    · obtain ⟨hv, -, hb, hb'⟩ := hB v hv
      obtain ⟨hw, -, hc, -⟩ := hB w hw
      rw [popularNbrs_eq, popularNbrs_eq]
      exact isClique_popularNbrs_union hv hw hb hc hb' h
    · obtain ⟨hv, -, -, hc⟩ := hB v hv
      by_contra hn
      exact hc (mem_filter.2 ⟨hv, a, mem_filter.2 ⟨ha, h1⟩, w, mem_filter.2 ⟨hw, h2⟩, b,
        mem_filter.2 ⟨hb, h3⟩, hab, hn⟩)

/-- **Only leaves closed along paths of three popular edges matter.** As
`limsup_le_of_deletion_band_host`, but the deletion hypothesis is asked only of leaves with a subgraph
`H` as in `PathClosed`, with at most `δ √K m` exceptional sites and `D = δ² K / 200`. The hypothesis
for these leaves is open. -/
theorem limsup_le_of_deletion_paths
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ H, ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          PathClosed P.graph H P.live B (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (exists_pathClosed (by norm_num : (0 : ℝ) < 10) hδ)).mono fun K hK => ?_
  filter_upwards [hK.1, hK.2] with M h1 h2 C hC hcard P hP hs
  exact h1 C hC hcard P hP hs (h2 C hC hcard P hP)

end ErdosSwarm.Erdos530Marginal
