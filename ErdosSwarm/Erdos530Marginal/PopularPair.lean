import ErdosSwarm.Erdos530Marginal.PopularJoin
import ErdosSwarm.Erdos530Marginal.PopularPower

/-!
# Erdős #530 P9gs: two edges out of a clique component, with a condition on the product of their loads

See question (P2) in §7 of
`experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`.
Write `m = √M`. A label is a signed difference or a sum. Its load counts ordered pairs of adjacent
live sites with that label. In a final leaf of bounded average degree, P9gm gives an exceptional set
outside which each site lies in a popular component that is a clique of `G`. P9go shows that one
edge of load at least `C' m^(1/4)` joins two such components completely.

**Lean-checked here.** Suppose two edges lead from one such component to two others.
If their labels have loads `s₁, s₂` with `s₁ s₂ ≥ C' m^(5/4)`, then the two target components
form a clique together. One load can be below `m^(5/8)` when the other is large enough.

* `card_heavyPairs_mul_le` bounds ordered pairs of labels whose loads have product at least `T`.
  Each of the `e` ordered pairs of adjacent live sites contributes to two labels. Summing the products
  over all label pairs gives the bound `#heavyPairs * T ≤ (2 e)²`.
* `card_pairBad_mul_le` counts sites that reach distinct nonadjacent targets by two short walks.
  Each walk uses popular edges except for one designated edge, and the designated labels must
  meet the product threshold. For each pair of composite labels, `card_openPair_le` bounds the
  number of starting sites by `140 L²`. For fixed walk lengths and boundedly many popular labels,
  this gives `O(m² L² / T)` exceptional sites for `T > 0` and `e = O(m)`.
* `isClique_union_of_pair` turns the absence of such a pair of walks into the clique conclusion.
* `exists_pairJoinedCliques` combines this with P9go. Fix positive `A, D, c, ε` with
  `128 A D c ≤ 1`. For all large `M`, hosts of size at most `A m` and leaves of average degree at
  most `D`, both conclusions hold outside at most `(√(48 d + 24) + ε) m` live sites for each `d`.
  The choice `T = ⌈C' m^(5/4)⌉` works because `L = ⌈m^(1/8)⌉`.
* `limsup_le_of_deletion_pairJoined` allows this extra assumption in the deletion hypothesis for
  leaves with average degree at most `D K`, for any function `D`.

Pairs below the threshold remain uncontrolled by the pair estimate. (P1) for growing average
degree, (P2) and the deletion hypothesis stay open. The unconditional bound remains `√(2/3)`.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- The number of ordered pairs of adjacent sites of `U` that share the difference (`b = true`) or the sum
(`b = false`) of `(x, y)`. -/
noncomputable def labelLoad (G : SimpleGraph ℕ) (U : Finset ℕ) (b : Bool) (x y : ℕ) : ℕ :=
  #(labelEdges G U (b, pairLabel b (x, y)))

/-- The ordered pairs of labels of adjacent sites of `U` whose loads have product at least `T`. -/
noncomputable def heavyPairs (G : SimpleGraph ℕ) (U : Finset ℕ) (T : ℕ) :
    Finset ((Bool × ℤ) × Bool × ℤ) :=
  (popularLabels G U 1 ×ˢ popularLabels G U 1).filter fun q =>
    T ≤ #(labelEdges G U q.1) * #(labelEdges G U q.2)

/-- The loads add up to at most twice the number of ordered pairs of adjacent sites. -/
theorem sum_card_labelEdges_le (G : SimpleGraph ℕ) (U : Finset ℕ) (S : Finset (Bool × ℤ)) :
    ∑ l ∈ S, #(labelEdges G U l) ≤ 2 * #(adjPairs G U) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := adjPairs G U)
    fun (l : Bool × ℤ) (p : ℕ × ℕ) => pairLabel l.1 p = l.2
  refine h.le.trans ((sum_le_card_nsmul _ _ 2 fun p _ => ?_).trans (by simp [mul_comm]))
  refine (card_le_card (t := univ.image fun b => (b, pairLabel b p)) fun l hl => ?_).trans
    (card_image_le.trans (by simp))
  exact mem_image.2 ⟨l.1, mem_univ _, Prod.ext rfl (mem_filter.1 hl).2⟩

/-- **Few pairs of labels have loads with a large product.** -/
theorem card_heavyPairs_mul_le (G : SimpleGraph ℕ) (U : Finset ℕ) (T : ℕ) :
    #(heavyPairs G U T) * T ≤ (2 * #(adjPairs G U)) ^ 2 := by
  calc #(heavyPairs G U T) * T
      ≤ ∑ q ∈ heavyPairs G U T, #(labelEdges G U q.1) * #(labelEdges G U q.2) := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun q hq => (mem_filter.1 hq).2
    _ ≤ ∑ q ∈ popularLabels G U 1 ×ˢ popularLabels G U 1,
          #(labelEdges G U q.1) * #(labelEdges G U q.2) := sum_le_sum_of_subset (filter_subset _ _)
    _ = (∑ l ∈ popularLabels G U 1, #(labelEdges G U l)) ^ 2 := by
        rw [sum_product, sq, sum_mul_sum]
    _ ≤ _ := Nat.pow_le_pow_left (sum_card_labelEdges_le G U _) 2

/-- The labels of adjacent sites are counted in `heavyPairs`. -/
theorem mem_heavyPairs {G : SimpleGraph ℕ} {U : Finset ℕ} {T x₁ y₁ x₂ y₂ : ℕ} {b₁ b₂ : Bool}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ U) (h₁ : G.Adj x₁ y₁) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ U) (h₂ : G.Adj x₂ y₂)
    (hT : T ≤ labelLoad G U b₁ x₁ y₁ * labelLoad G U b₂ x₂ y₂) :
    ((b₁, pairLabel b₁ (x₁, y₁)), b₂, pairLabel b₂ (x₂, y₂)) ∈ heavyPairs G U T := by
  have key : ∀ (b : Bool) (x y : ℕ), x ∈ U → y ∈ U → G.Adj x y →
      (b, pairLabel b (x, y)) ∈ popularLabels G U 1 := fun b x y hx hy h =>
    mem_filter.2 ⟨mem_image.2 ⟨(b, x, y), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hx, hy⟩⟩, rfl⟩,
      card_pos.2 ⟨(x, y), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, h⟩, rfl⟩⟩⟩
  exact mem_filter.2 ⟨mem_product.2 ⟨key _ _ _ hx₁ hy₁ h₁, key _ _ _ hx₂ hy₂ h₂⟩, hT⟩

/-- One gets from `v` to `a` by a popular walk of at most `R` steps, the edge `x y` and a popular walk of at
most `2 R` steps. -/
def Via (G : SimpleGraph ℕ) (U : Finset ℕ) (θ R v x y a : ℕ) : Prop :=
  (∃ p : (popularOn G U θ).Walk v x, p.length ≤ R) ∧ y ∈ U ∧ G.Adj x y ∧
    ∃ p : (popularOn G U θ).Walk y a, p.length ≤ 2 * R

/-- The sites `v` with two distinct sites `a₁`, `a₂` that are not adjacent and are reached from `v` as in
`Via`, by edges with labels whose loads have product at least `T`. -/
noncomputable def pairBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ R T : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a₁ a₂ x₁ y₁ x₂ y₂ b₁ b₂, a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧ Via G U θ R v x₁ y₁ a₁ ∧
    Via G U θ R v x₂ y₂ a₂ ∧ T ≤ labelLoad G U b₁ x₁ y₁ * labelLoad G U b₂ x₂ y₂

/-- The composite label of a walk as in `Via`. -/
theorem Via.exists_label {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R v x y a : ℕ}
    (h : Via G U θ R v x y a) (b : Bool) :
    ∃ q ∈ walkLabels (popularLabels G U θ) R ×ˢ walkLabels (popularLabels G U θ) (2 * R),
      pairLabel (composeLabel q.1 (composeLabel (b, pairLabel b (x, y)) q.2)).1 (v, a) =
        (composeLabel q.1 (composeLabel (b, pairLabel b (x, y)) q.2)).2 := by
  obtain ⟨⟨p, hp⟩, -, -, q, hq⟩ := h
  obtain ⟨l₁, hl₁, h₁⟩ := exists_mem_walkLabels R p hp
  obtain ⟨l₃, hl₃, h₃⟩ := exists_mem_walkLabels (2 * R) q hq
  exact ⟨(l₁, l₃), mem_product.2 ⟨hl₁, hl₃⟩,
    pairLabel_composeLabel h₁ (pairLabel_composeLabel (p := (b, pairLabel b (x, y))) rfl h₃)⟩

/-- The number of exceptional starting sites, weighted by the product threshold. -/
theorem card_pairBad_mul_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ R T : ℕ) :
    #(pairBad P.graph P.live θ R T) * T ≤ (1 + #(popularLabels P.graph P.live θ)) ^ (6 * R) *
      (2 * #(adjPairs P.graph P.live)) ^ 2 * (140 * L ^ 2) := by
  set Λ := popularLabels P.graph P.live θ
  set W := walkLabels Λ R ×ˢ walkLabels Λ (2 * R) with hW
  -- Each walk contributes a pair of composite labels (before and after its designated edge).
  -- The last pair in the index records the labels of the two designated edges.
  let Labels := (Bool × ℤ) × (Bool × ℤ)
  let F (q : Labels) (l : Bool × ℤ) := composeLabel q.1 (composeLabel l q.2)
  let E (q : (Labels × Labels) × Labels) :=
    P.live.filter fun v => ∃ a ∈ P.live, ∃ b ∈ P.live, a ≠ b ∧ ¬ P.graph.Adj a b ∧
      (∃ l ∈ ({F q.1.1 q.2.1} : Finset (Bool × ℤ)), pairLabel l.1 (v, a) = l.2) ∧
        ∃ l ∈ ({F q.1.2 q.2.2} : Finset (Bool × ℤ)), pairLabel l.1 (v, b) = l.2
  have hE : ∀ q ∈ (W ×ˢ W) ×ˢ heavyPairs P.graph P.live T, #(E q) ≤ 140 * L ^ 2 := fun q _ =>
    (card_openPair_le hL hP {F q.1.1 q.2.1} {F q.1.2 q.2.2}).trans_eq
      (by rw [card_singleton, card_singleton, one_mul, one_mul])
  have h1 : #(pairBad P.graph P.live θ R T) ≤
      #((W ×ˢ W) ×ˢ heavyPairs P.graph P.live T) * (140 * L ^ 2) := by
    refine (card_le_card fun v hv => ?_).trans (card_biUnion_le_card_mul _ _ _ hE)
    obtain ⟨hv, a₁, a₂, x₁, y₁, x₂, y₂, b₁, b₂, hne, hn, hv₁, hv₂, hT⟩ := mem_filter.1 hv
    obtain ⟨q₁, hq₁, h₁⟩ := hv₁.exists_label b₁
    obtain ⟨q₂, hq₂, h₂⟩ := hv₂.exists_label b₂
    obtain ⟨⟨p₁, -⟩, hy₁, hxy₁, r₁, -⟩ := hv₁
    obtain ⟨⟨p₂, -⟩, hy₂, hxy₂, r₂, -⟩ := hv₂
    exact mem_biUnion.2 ⟨((q₁, q₂), (b₁, pairLabel b₁ (x₁, y₁)), b₂, pairLabel b₂ (x₂, y₂)),
      mem_product.2 ⟨mem_product.2 ⟨hq₁, hq₂⟩, mem_heavyPairs (mem_of_walk hv p₁) hy₁ hxy₁
        (mem_of_walk hv p₂) hy₂ hxy₂ hT⟩,
      mem_filter.2 ⟨hv, a₁, mem_of_walk hy₁ r₁, a₂, mem_of_walk hy₂ r₂, hne, hn,
        ⟨_, mem_singleton_self _, h₁⟩, _, mem_singleton_self _, h₂⟩⟩
  have h2 : #W ≤ (1 + #Λ) ^ (3 * R) := by
    rw [hW, card_product]
    calc _ ≤ _ := Nat.mul_le_mul (card_walkLabels_le Λ R) (card_walkLabels_le Λ (2 * R))
      _ = _ := by ring
  calc _ ≤ #((W ×ˢ W) ×ˢ heavyPairs P.graph P.live T) * (140 * L ^ 2) * T := Nat.mul_le_mul_right _ h1
    _ = #W * #W * (#(heavyPairs P.graph P.live T) * T) * (140 * L ^ 2) := by
      rw [card_product, card_product]; ring
    _ ≤ (1 + #Λ) ^ (3 * R) * (1 + #Λ) ^ (3 * R) * (2 * #(adjPairs P.graph P.live)) ^ 2 *
        (140 * L ^ 2) := by
      gcongr
      exact card_heavyPairs_mul_le _ _ _
    _ = _ := by ring

/-- In addition to `JoinedCliques`, consider three sites `v`, `w₁`, `w₂` outside `B`. If two edges
lead from the popular component of `v` to those of `w₁`, `w₂` with a product of label loads at least
`T`, the components of `w₁` and `w₂` are completely joined. -/
structure PairJoinedCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ θ' T : ℕ) (D : ℝ) : Prop
    extends JoinedCliques G U B θ θ' D where
  pair : ∀ v ∈ U \ B, ∀ w₁ ∈ U \ B, ∀ w₂ ∈ U \ B, ∀ x₁ y₁ x₂ y₂ b₁ b₂,
    (popularOn G U θ).Reachable v x₁ → G.Adj x₁ y₁ → (popularOn G U θ).Reachable w₁ y₁ →
    (popularOn G U θ).Reachable v x₂ → G.Adj x₂ y₂ → (popularOn G U θ).Reachable w₂ y₂ →
    T ≤ labelLoad G U b₁ x₁ y₁ * labelLoad G U b₂ x₂ y₂ →
      G.IsClique {z | (popularOn G U θ).Reachable w₁ z ∨ (popularOn G U θ).Reachable w₂ z}

/-- **Two components are completely joined** if edges with a large product of loads lead to them from the
component of a site `v` outside `pairBad`, all three components are cliques, and their representatives have degree below `R`. -/
theorem isClique_union_of_pair {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R T : ℕ}
    {v w₁ w₂ x₁ y₁ x₂ y₂ : ℕ} {b₁ b₂ : Bool} (hbad : v ∉ pairBad G U θ R T)
    (hgood : ∀ u ∈ ({v, w₁, w₂} : Set ℕ), u ∈ U ∧ #(U.filter (G.Adj u)) < R ∧
      G.IsClique {z | (popularOn G U θ).Reachable u z})
    (hx₁ : (popularOn G U θ).Reachable v x₁) (h₁ : G.Adj x₁ y₁)
    (hy₁ : (popularOn G U θ).Reachable w₁ y₁)
    (hx₂ : (popularOn G U θ).Reachable v x₂) (h₂ : G.Adj x₂ y₂)
    (hy₂ : (popularOn G U θ).Reachable w₂ y₂)
    (hT : T ≤ labelLoad G U b₁ x₁ y₁ * labelLoad G U b₂ x₂ y₂) :
    G.IsClique {z | (popularOn G U θ).Reachable w₁ z ∨ (popularOn G U θ).Reachable w₂ z} := by
  have hshort : ∀ u ∈ ({v, w₁, w₂} : Set ℕ), ∀ z, (popularOn G U θ).Reachable u z →
      ∃ p : (popularOn G U θ).Walk u z, p.length ≤ R := by
    intro u hu z hz
    obtain ⟨huU, hdeg, hcl⟩ := hgood u hu
    refine exists_short_walk huU (fun hb => ?_) hdeg hz
    obtain ⟨-, a, b, hab, hn, ⟨p, -⟩, q, -⟩ := mem_filter.1 hb
    exact hn (hcl p.reachable q.reachable hab)
  have hvia : ∀ w ∈ ({v, w₁, w₂} : Set ℕ), ∀ x y a, (popularOn G U θ).Reachable v x → G.Adj x y →
      (popularOn G U θ).Reachable w y → (popularOn G U θ).Reachable w a → Via G U θ R v x y a := by
    intro w hw x y a hx hxy hy ha
    obtain ⟨p, hp⟩ := hshort w hw y hy
    obtain ⟨q, hq⟩ := hshort w hw a ha
    refine ⟨hshort v (by simp) x hx, mem_of_walk (hgood w hw).1 p, hxy, p.reverse.append q, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  have key : ∀ a b, (popularOn G U θ).Reachable w₁ a → (popularOn G U θ).Reachable w₂ b → a ≠ b →
      G.Adj a b := by
    intro a b ha hb hab
    by_contra hn
    exact hbad (mem_filter.2 ⟨(hgood v (by simp)).1, a, b, x₁, y₁, x₂, y₂, b₁, b₂, hab, hn,
      hvia w₁ (by simp) x₁ y₁ a hx₁ h₁ hy₁ ha, hvia w₂ (by simp) x₂ y₂ b hx₂ h₂ hy₂ hb, hT⟩)
  rintro a (ha | ha) b (hb | hb) hab
  · exact (hgood w₁ (by simp)).2.2 ha hb hab
  · exact key a b ha hb hab
  · exact (key b a hb ha hab.symm).symm
  · exact (hgood w₂ (by simp)).2.2 ha hb hab

/-- **Two edges out of a clique component join their targets if the product of their loads is large.** Let
`128 A D c ≤ 1` and `ε > 0`. There is a constant `C'` such that, eventually in `M`, in every final leaf of
average degree at most `D` of a host of at most `A m` sites, for every `d`, outside at most
`(√(48 d + 24) + ε) m` live sites `PairJoinedCliques` holds with `θ = ⌈c m⌉`, `θ' = ⌈C' m^(1/4)⌉`,
`T = ⌈C' m^(5/4)⌉` and components of at least `d + 2` sites. -/
theorem exists_pairJoinedCliques {A D c ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            PairJoinedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊
              ⌈C' * m M ^ (5 / 4 : ℝ)⌉₊ (d + 2) := by
  obtain ⟨C₁, hC₁, h0⟩ := exists_joinedCliques hA hD hc hc1 (by positivity : 0 < ε / 3)
  -- the number of steps, and a bound on the number of popular labels
  set R := ⌈3 * (D * A) / ε⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * (D * A) / c⌉₊ with hN
  set Q : ℝ := (1 + N) ^ (6 * R) * (2 * (D * A)) ^ 2 * 560 with hQ
  have hQ0 : 0 < Q := by positivity
  have hC0 : 0 < C₁ + 3 * Q / ε := by positivity
  refine ⟨C₁ + 3 * Q / ε, hC0, ?_⟩
  set C' : ℝ := C₁ + 3 * Q / ε with hC'
  have hCQ : Q ≤ ε / 3 * C' := by
    have h1 : ε / 3 * C' = ε / 3 * C₁ + Q := by rw [hC']; field_simp
    have h2 : 0 < ε / 3 * C₁ := by positivity
    linarith
  filter_upwards [h0, TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ)]
    with M h1 hx1 C hC hcard P hP hdeg d
  obtain ⟨B₁, hB₁, hB₁c, hcl⟩ := h1 C hC hcard P hP hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0' : 0 ≤ m M := Real.sqrt_nonneg _
  have hθ' : ⌈C₁ * m M ^ (1 / 4 : ℝ)⌉₊ ≤ ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊ := by
    refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0' _))
    have : 0 < 3 * Q / ε := by positivity
    linarith
  have hpow : m M ^ (5 / 4 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0']
    norm_num
  set θ' := ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊
  rw [hpow]
  set x := m M ^ (1 / 8 : ℝ) with hx
  set θ := ⌈c * m M⌉₊ with hθ
  set T := ⌈C' * x ^ 10⌉₊ with hT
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
  have h3 : #(adjPairs P.graph P.live) = degreeSum P.graph P.live := by
    simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
  have hΛ : #(popularLabels P.graph P.live θ) ≤ N := by
    have h2 := mul_card_popularLabels_le P.graph P.live θ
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
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  set B₃ := pairBad P.graph P.live θ R T with hB₃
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
    have h2 := card_pairBad_mul_le (Nat.ceil_pos.2 hx0) hP θ R T
    rw [h3] at h2
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < C' * x ^ 10)
    calc (#B₃ : ℝ) * (C' * x ^ 10) ≤ #B₃ * T := by gcongr; exact Nat.le_ceil _
      _ ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (6 * R) *
          (2 * (degreeSum P.graph P.live : ℝ)) ^ 2 * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
      _ ≤ (1 + N) ^ (6 * R) * (2 * (D * A * m M)) ^ 2 * (140 * (2 * x) ^ 2) := by gcongr
      _ = Q * (m M ^ 2 * x ^ 2) := by rw [hQ]; ring
      _ ≤ ε / 3 * C' * (m M ^ 2 * x ^ 2) := by gcongr
      _ = ε / 3 * m M * (C' * x ^ 10) := by rw [← hμ8]; ring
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
    refine ⟨⟨⟨fun v hv => hcl.clique v (hB v hv).1, fun v hv => hcl.card v (hB v hv).1⟩,
      fun v hv w hw a b ha hb hab => hcl.join v (hB v hv).1 w (hB w hw).1 a b ha hb
        (popularOn_anti _ _ hθ' hab)⟩, ?_⟩
    intro v hv w₁ hw₁ w₂ hw₂ x₁ y₁ x₂ y₂ b₁ b₂ hx₁ h₁ hy₁ hx₂ h₂ hy₂ hT
    refine isClique_union_of_pair (hB v hv).2.2.2 ?_ hx₁ h₁ hy₁ hx₂ h₂ hy₂ hT
    rintro u (rfl | rfl | rfl)
    · exact ⟨(hB _ hv).2.1, (hB _ hv).2.2.1, hcl.clique _ (hB _ hv).1⟩
    · exact ⟨(hB _ hw₁).2.1, (hB _ hw₁).2.2.1, hcl.clique _ (hB _ hw₁).1⟩
    · exact ⟨(hB _ hw₂).2.1, (hB _ hw₂).2.2.1, hcl.clique _ (hB _ hw₂).1⟩

/-- **In leaves of bounded average degree, `PairJoinedCliques` may be assumed.** As in
`limsup_le_of_deletion_joined`, the deletion hypothesis has to hold for some `c > 0` and every
`C' > 0`. The hypothesis is open for these leaves and for leaves of larger average degree. -/
theorem limsup_le_of_deletion_pairJoined (D : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ 1280 * Real.sqrt K * D K * c ≤ 1 ∧
      ∀ C' : ℝ, 0 < C' → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            PairJoinedCliques P.graph P.live B ⌈c * m M⌉₊ ⌈C' * m M ^ (1 / 4 : ℝ)⌉₊
              ⌈C' * m M ^ (5 / 4 : ℝ)⌉₊ (δ ^ 2 * K / 200)) →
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
  obtain ⟨C', hC', h2⟩ := exists_pairJoinedCliques (by positivity : 0 < 10 * s) hE0 hc hE1
    (by positivity : 0 < δ * s / 3)
  filter_upwards [hK C' hC', h2] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP (hdeg.trans (by gcongr; exact le_max_left _ _)) d
  refine ⟨B, hB, hBc.trans ?_, ⟨⟨h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩, h3.join⟩, h3.pair⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
