import ErdosSwarm.Erdos530Marginal.PopularPair

/-!
# Erdős #530 P9gt: chains of edges through clique components, with a condition on the product of their loads

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, question (P2) of §7. The load
of a label is the number of ordered pairs of adjacent live sites that have it. In leaves of bounded average
degree the components of the graph of popular edges are cliques of `G` outside a harmless set
(`PopularComponent.lean`, P9gm), and two edges out of one component join their targets if the product of their
loads is at least `C' m^(5/4)` (`PopularPair.lean`, P9gs), `m = √M`. Here the two targets are reached by
chains of any bounded number of edges.

**Lean-checked here.**
* `sum_chainWeight_le`: give each composite label of chains with `i` edges the sum of the products of loads
  over all ways to compose it. These weights add up to at most a constant times the `i`-th power of the sum
  of the loads.
* `card_chainBad_mul_le`: explicit bound for the sites that reach two distinct non-adjacent sites by short
  chains with `i` and `j` edges, where the product of all `i + j` loads is at least `T`.
* `exists_chainCliques`: fix `J`, `A`, `D`, `c`, `ε` with `128 A D c ≤ 1`. There is a constant `C'` such that
  in every final leaf of average degree at most `D` of a host of at most `A m` sites, for every `d`, outside
  at most `(√(48 d + 24) + ε) m` live sites the popular components are cliques of at least `d + 2` sites, and
  moreover: two distinct sites reached from such a site by chains with `i` and `j` edges, `1 ≤ i + j ≤ J`,
  are adjacent if the product of the loads is at least `C' m^(i + j - 3/4)`. Every component that a chain
  enters must have a site outside the exceptional set.
* `ChainCliques.pairJoined`: for `J ≥ 2` this contains the conclusion of P9gs, and with it that of P9go.
* `limsup_le_of_deletion_chain`: for leaves of average degree at most `D K`, for any functions `D` and `J` of
  `K`, one may assume this in the deletion hypothesis of `limsup_le_of_deletion_band_host`.

**Proof.** The loads add up to at most `2 e = O(m)`, where `e` is the number of ordered pairs of adjacent live
sites. So the weights for `i` edges add up to `O(m^i)`, and at most `O(m^(i + j) / T)` pairs of composite
labels have weights with product at least `T`. A chain has a composite label of weight at least the product
of its loads. At most `140 L²` ordered pairs of non-adjacent live sites have a given label. So
`O(m^(i + j) L² / T)` sites are exceptional, which is at most `ε m` in total for `T = C' m^(i + j - 3/4)`, as
`L ~ m^(1/8)`.

The condition says that the geometric mean of the loads is at least a constant times `m^(1 - 3/(4 (i + j)))`,
so longer chains need larger loads. Chains with a smaller product are not controlled here. (P2), (P1) for growing average
degree, and the deletion hypothesis stay open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- `Chain G U B θ i s v b`: one gets from `v` to `b` through popular components by `i` arbitrary edges of
`G`, where every component entered has a site outside `B`, and `s` is a product of loads of labels of these
edges (one label for each edge). -/
def Chain (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, s, v, b => s = 1 ∧ (popularOn G U θ).Reachable v b
  | i + 1, s, v, b => ∃ s' x y c, ∃ w ∈ U \ B, Chain G U B θ i s' v x ∧ G.Adj x y ∧
      (popularOn G U θ).Reachable w y ∧ (popularOn G U θ).Reachable w b ∧ s = s' * labelLoad G U c x y

/-- As `Chain`, with at most `R` popular steps before the first edge and at most `2 R` after each edge. -/
def ShortChain (G : SimpleGraph ℕ) (U : Finset ℕ) (θ R : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, s, v, b => s = 1 ∧ ∃ p : (popularOn G U θ).Walk v b, p.length ≤ R
  | i + 1, s, v, b => ∃ s' x y c, ShortChain G U θ R i s' v x ∧ y ∈ U ∧ G.Adj x y ∧
      (∃ p : (popularOn G U θ).Walk y b, p.length ≤ 2 * R) ∧ s = s' * labelLoad G U c x y

/-- The composite label of a chain, an edge and a popular walk. -/
def stepLabel (q : (Bool × ℤ) × (Bool × ℤ) × Bool × ℤ) : Bool × ℤ :=
  composeLabel q.1 (composeLabel q.2.1 q.2.2)

/-- The composite labels of short chains with `i` edges, for the label sets `Λ` of popular edges and `Λ'` of
all edges. -/
noncomputable def chainLabels (Λ Λ' : Finset (Bool × ℤ)) (R : ℕ) : ℕ → Finset (Bool × ℤ)
  | 0 => walkLabels Λ R
  | i + 1 => (chainLabels Λ Λ' R i ×ˢ Λ' ×ˢ walkLabels Λ (2 * R)).image stepLabel

/-- The weight of a composite label: the sum of the products of the loads `f` over all ways to compose it. -/
noncomputable def chainWeight (f : Bool × ℤ → ℕ) (Λ Λ' : Finset (Bool × ℤ)) (R : ℕ) :
    ℕ → Bool × ℤ → ℕ
  | 0, _ => 1
  | i + 1, l => ∑ q ∈ chainLabels Λ Λ' R i ×ˢ Λ' ×ˢ walkLabels Λ (2 * R) with stepLabel q = l,
      chainWeight f Λ Λ' R i q.1 * f q.2.1

/-- **The weights add up to at most a constant times a power of the sum of the loads.** -/
theorem sum_chainWeight_le (f : Bool × ℤ → ℕ) (Λ Λ' : Finset (Bool × ℤ)) (R i : ℕ) :
    ∑ l ∈ chainLabels Λ Λ' R i, chainWeight f Λ Λ' R i l ≤
      (1 + #Λ) ^ (R + 2 * R * i) * (∑ l ∈ Λ', f l) ^ i := by
  induction i with
  | zero => simpa [chainLabels, chainWeight] using card_walkLabels_le Λ R
  | succ i ih =>
    have h := sum_fiberwise_of_maps_to (s := chainLabels Λ Λ' R i ×ˢ Λ' ×ˢ walkLabels Λ (2 * R))
      (t := chainLabels Λ Λ' R (i + 1)) (g := stepLabel) (fun q hq => mem_image_of_mem _ hq)
      fun q => chainWeight f Λ Λ' R i q.1 * f q.2.1
    calc _ = ∑ q ∈ chainLabels Λ Λ' R i ×ˢ Λ' ×ˢ walkLabels Λ (2 * R),
          chainWeight f Λ Λ' R i q.1 * f q.2.1 := h
      _ = (∑ l ∈ chainLabels Λ Λ' R i, chainWeight f Λ Λ' R i l) *
          ((∑ l ∈ Λ', f l) * #(walkLabels Λ (2 * R))) := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_product, sum_mul, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        change ∑ _y ∈ walkLabels Λ (2 * R), chainWeight f Λ Λ' R i a * f b = _
        rw [sum_const, smul_eq_mul]
        ring
      _ ≤ (1 + #Λ) ^ (R + 2 * R * i) * (∑ l ∈ Λ', f l) ^ i *
          ((∑ l ∈ Λ', f l) * (1 + #Λ) ^ (2 * R)) := by
        gcongr
        exact card_walkLabels_le _ _
      _ = _ := by ring

theorem ShortChain.mem {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R i s v b : ℕ} (hv : v ∈ U)
    (h : ShortChain G U θ R i s v b) : b ∈ U := by
  cases i with
  | zero => exact mem_of_walk hv h.2.choose
  | succ i =>
    obtain ⟨-, -, y, -, -, hy, -, ⟨p, -⟩, -⟩ := h
    exact mem_of_walk hy p

/-- The load of a label. -/
noncomputable def loadOf (G : SimpleGraph ℕ) (U : Finset ℕ) (l : Bool × ℤ) : ℕ := #(labelEdges G U l)

/-- The product of the loads along a short chain is at most the weight of its composite label. -/
theorem ShortChain.exists_label {G : SimpleGraph ℕ} {U : Finset ℕ} {θ R i s v b : ℕ} (hv : v ∈ U)
    (h : ShortChain G U θ R i s v b) :
    ∃ l ∈ chainLabels (popularLabels G U θ) (popularLabels G U 1) R i, pairLabel l.1 (v, b) = l.2 ∧
      s ≤ chainWeight (loadOf G U) (popularLabels G U θ) (popularLabels G U 1) R i l := by
  induction i generalizing s b with
  | zero =>
    obtain ⟨rfl, p, hp⟩ := h
    obtain ⟨l, hl, h1⟩ := exists_mem_walkLabels R p hp
    exact ⟨l, hl, h1, le_rfl⟩
  | succ i ih =>
    obtain ⟨s', x, y, c, h, hy, hxy, ⟨p, hp⟩, rfl⟩ := h
    have hx := h.mem hv
    obtain ⟨l₁, hl₁, h₁, hs⟩ := ih h
    obtain ⟨l₃, hl₃, h₃⟩ := exists_mem_walkLabels (2 * R) p hp
    have hl₂ : (c, pairLabel c (x, y)) ∈ popularLabels G U 1 :=
      mem_filter.2 ⟨mem_image.2 ⟨(c, x, y), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hx, hy⟩⟩, rfl⟩,
        card_pos.2 ⟨(x, y), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩⟩⟩
    have hq : (l₁, (c, pairLabel c (x, y)), l₃) ∈
        chainLabels (popularLabels G U θ) (popularLabels G U 1) R i ×ˢ popularLabels G U 1 ×ˢ
          walkLabels (popularLabels G U θ) (2 * R) :=
      mem_product.2 ⟨hl₁, mem_product.2 ⟨hl₂, hl₃⟩⟩
    refine ⟨stepLabel (l₁, (c, pairLabel c (x, y)), l₃), mem_image_of_mem _ hq,
      pairLabel_composeLabel h₁ (pairLabel_composeLabel (p := (c, pairLabel c (x, y))) rfl h₃), ?_⟩
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    exact single_le_sum (f := fun q : (Bool × ℤ) × (Bool × ℤ) × Bool × ℤ =>
      chainWeight (loadOf G U) (popularLabels G U θ) (popularLabels G U 1) R i q.1 * loadOf G U q.2.1)
      (fun _ _ => Nat.zero_le _) (mem_filter (p := fun q => stepLabel q =
        stepLabel (l₁, (c, pairLabel c (x, y)), l₃)).2 ⟨hq, rfl⟩)

/-- The sites `v` with two distinct sites that are not adjacent and are reached from `v` by short chains with
`i` and `j` edges, where the product of all loads is at least `T`. -/
noncomputable def chainBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ R i j T : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ a b s t, a ≠ b ∧ ¬ G.Adj a b ∧ ShortChain G U θ R i s v a ∧
    ShortChain G U θ R j t v b ∧ T ≤ s * t

/-- **Few sites see an open pair through chains with a large product of loads, explicit form.** -/
theorem card_chainBad_mul_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ R i j T : ℕ) :
    #(chainBad P.graph P.live θ R i j T) * T ≤
      (1 + #(popularLabels P.graph P.live θ)) ^ (2 * R + 2 * R * (i + j)) *
        (2 * #(adjPairs P.graph P.live)) ^ (i + j) * (140 * L ^ 2) := by
  set Λ := popularLabels P.graph P.live θ
  set Λ' := popularLabels P.graph P.live 1
  set f := loadOf P.graph P.live
  let S := chainLabels Λ Λ' R
  let W := chainWeight f Λ Λ' R
  let H := (S i ×ˢ S j).filter fun q => T ≤ W i q.1 * W j q.2
  let E (q : (Bool × ℤ) × Bool × ℤ) := P.live.filter fun v => ∃ a ∈ P.live, ∃ b ∈ P.live, a ≠ b ∧
    ¬ P.graph.Adj a b ∧ (∃ l ∈ ({q.1} : Finset (Bool × ℤ)), pairLabel l.1 (v, a) = l.2) ∧
      ∃ l ∈ ({q.2} : Finset (Bool × ℤ)), pairLabel l.1 (v, b) = l.2
  have hE : ∀ q ∈ H, #(E q) ≤ 140 * L ^ 2 := fun q _ =>
    (card_openPair_le hL hP {q.1} {q.2}).trans_eq
      (by rw [card_singleton, card_singleton, one_mul, one_mul])
  have h1 : #(chainBad P.graph P.live θ R i j T) ≤ #H * (140 * L ^ 2) := by
    refine (card_le_card fun v hv => ?_).trans (card_biUnion_le_card_mul _ _ _ hE)
    obtain ⟨hv, a, b, s, t, hne, hn, ha, hb, hT⟩ := mem_filter.1 hv
    obtain ⟨l₁, hl₁, h₁, hs⟩ := ha.exists_label hv
    obtain ⟨l₂, hl₂, h₂, ht⟩ := hb.exists_label hv
    exact mem_biUnion.2 ⟨(l₁, l₂), mem_filter.2 ⟨mem_product.2 ⟨hl₁, hl₂⟩,
      hT.trans (Nat.mul_le_mul hs ht)⟩, mem_filter.2 ⟨hv, a, ha.mem hv, b, hb.mem hv, hne, hn,
        ⟨_, mem_singleton_self _, h₁⟩, _, mem_singleton_self _, h₂⟩⟩
  have hsum : ∀ n, ∑ l ∈ S n, W n l ≤
      (1 + #Λ) ^ (R + 2 * R * n) * (2 * #(adjPairs P.graph P.live)) ^ n := fun n =>
    (sum_chainWeight_le f Λ Λ' R n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sum_card_labelEdges_le _ _ Λ') n))
  have h2 : #H * T ≤ (∑ l ∈ S i, W i l) * ∑ l ∈ S j, W j l := by
    calc #H * T ≤ ∑ q ∈ H, W i q.1 * W j q.2 := by
          rw [← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun q hq => (mem_filter.1 hq).2
      _ ≤ ∑ q ∈ S i ×ˢ S j, W i q.1 * W j q.2 := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [sum_product, sum_mul_sum]
  calc _ ≤ #H * (140 * L ^ 2) * T := Nat.mul_le_mul_right _ h1
    _ = #H * T * (140 * L ^ 2) := by ring
    _ ≤ (1 + #Λ) ^ (R + 2 * R * i) * (2 * #(adjPairs P.graph P.live)) ^ i *
        ((1 + #Λ) ^ (R + 2 * R * j) * (2 * #(adjPairs P.graph P.live)) ^ j) * (140 * L ^ 2) :=
      Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul (hsum i) (hsum j)))
    _ = _ := by ring

/-- If popular components of sites outside `B` have short walks, chains are short. -/
theorem Chain.short {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ R i s v b : ℕ} (hv : v ∈ U \ B)
    (hR : ∀ u ∈ U \ B, ∀ z, (popularOn G U θ).Reachable u z →
      ∃ p : (popularOn G U θ).Walk u z, p.length ≤ R)
    (h : Chain G U B θ i s v b) : ShortChain G U θ R i s v b := by
  induction i generalizing s b with
  | zero => exact ⟨h.1, hR v hv b h.2⟩
  | succ i ih =>
    obtain ⟨s', x, y, c, w, hw, h, hxy, hy, hb, rfl⟩ := h
    obtain ⟨p, hp⟩ := hR w hw y hy
    obtain ⟨q, hq⟩ := hR w hw b hb
    refine ⟨s', x, y, c, ih h, mem_of_walk (mem_sdiff.1 hw).1 p, hxy, ⟨p.reverse.append q, ?_⟩, rfl⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega

/-- The popular components outside `B` are cliques of at least `D` sites, and for `v` outside `B` any two
distinct sites reached from `v` by chains with `i` and `j` edges, `1 ≤ i + j ≤ J`, are adjacent if the product
of all `i + j` loads is at least `T (i + j)`. -/
structure ChainCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ J : ℕ) (T : ℕ → ℕ) (D : ℝ) : Prop
    extends ComponentCliques G U B θ D where
  chain : ∀ v ∈ U \ B, ∀ i j s t a b, 1 ≤ i + j → i + j ≤ J → Chain G U B θ i s v a →
    Chain G U B θ j t v b → T (i + j) ≤ s * t → a ≠ b → G.Adj a b

/-- **The case of one and two edges is P9gs.** -/
theorem ChainCliques.pairJoined {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ J : ℕ} {T : ℕ → ℕ} {D : ℝ}
    (h : ChainCliques G U B θ J T D) (hJ : 2 ≤ J) : PairJoinedCliques G U B θ (T 1) (T 2) D := by
  have one : ∀ v x y c, ∀ w ∈ U \ B, ∀ z, (popularOn G U θ).Reachable v x → G.Adj x y →
      (popularOn G U θ).Reachable w y → (popularOn G U θ).Reachable w z →
        Chain G U B θ 1 (labelLoad G U c x y) v z := fun v x y c w hw z hx hxy hy hz =>
    ⟨1, x, y, c, w, hw, ⟨rfl, hx⟩, hxy, hy, hz, (one_mul _).symm⟩
  refine ⟨⟨h.toComponentCliques, fun v hv w hw a b ha hb hab => ?_⟩, ?_⟩
  · obtain ⟨-, -, hG, c, hc⟩ := hab
    have key : ∀ y z, (popularOn G U θ).Reachable v y → (popularOn G U θ).Reachable w z → y ≠ z →
        G.Adj y z := fun y z hy hz =>
      h.chain v hv 0 1 1 _ y z (by norm_num) (by omega) ⟨rfl, hy⟩ (one v a b c w hw z ha hG hb hz)
        (by rw [one_mul]; exact hc)
    rintro y (hy | hy) z (hz | hz) hyz
    · exact h.clique v hv hy hz hyz
    · exact key y z hy hz hyz
    · exact (key z y hz hy hyz.symm).symm
    · exact h.clique w hw hy hz hyz
  · intro v hv w₁ hw₁ w₂ hw₂ x₁ y₁ x₂ y₂ b₁ b₂ hx₁ h₁ hy₁ hx₂ h₂ hy₂ hT
    have key : ∀ a b, (popularOn G U θ).Reachable w₁ a → (popularOn G U θ).Reachable w₂ b → a ≠ b →
        G.Adj a b := fun a b ha hb =>
      h.chain v hv 1 1 _ _ a b (by norm_num) hJ (one v x₁ y₁ b₁ w₁ hw₁ a hx₁ h₁ hy₁ ha)
        (one v x₂ y₂ b₂ w₂ hw₂ b hx₂ h₂ hy₂ hb) hT
    rintro a (ha | ha) b (hb | hb) hab
    · exact h.clique w₁ hw₁ ha hb hab
    · exact key a b ha hb hab
    · exact (key b a hb ha hab.symm).symm
    · exact h.clique w₂ hw₂ ha hb hab

/-- **Chains of edges with a large product of loads end in one clique.** Let `128 A D c ≤ 1` and `ε > 0`, and
fix `J`. There is a constant `C'` such that, eventually in `M`, in every final leaf of average degree at most
`D` of a host of at most `A m` sites, for every `d`, outside at most `(√(48 d + 24) + ε) m` live sites
`ChainCliques` holds with `θ = ⌈c m⌉`, `T n = ⌈C' m^(n - 3/4)⌉` and components of at least `d + 2` sites. -/
theorem exists_chainCliques {A D c ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hc1 : 128 * A * D * c ≤ 1) (hε : 0 < ε) (J : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            ChainCliques P.graph P.live B ⌈c * m M⌉₊ J (fun n => ⌈C' * m M ^ (n - 3 / 4 : ℝ)⌉₊)
              (d + 2) := by
  -- the number of steps, and a bound on the number of popular labels
  set R := ⌈3 * (D * A) / ε⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * (D * A) / c⌉₊ with hN
  set Q : ℝ := (1 + N) ^ (2 * R + 2 * R * J) * (1 + 2 * (D * A)) ^ J * 560 with hQ
  have hQ0 : 0 < Q := by positivity
  have hC0 : 0 < 3 * (J + 1) ^ 2 * Q / ε := by positivity
  refine ⟨3 * (J + 1) ^ 2 * Q / ε, hC0, ?_⟩
  set C' : ℝ := 3 * (J + 1) ^ 2 * Q / ε with hC'
  have hCQ : Q = ε / (3 * (J + 1) ^ 2) * C' := by rw [hC']; field_simp
  filter_upwards [exists_componentCliques hA hD hc hc1 (by positivity : 0 < ε / 3),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ)] with M h1 hx1 C hC hcard P hP hdeg d
  obtain ⟨B₁, hB₁, hB₁c, hcl⟩ := h1 C hC hcard P hP hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0' : 0 ≤ m M := Real.sqrt_nonneg _
  have hpow : ∀ n : ℕ, 1 ≤ n → m M ^ (n - 3 / 4 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ (8 * n - 6) := by
    intro n hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0', Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  set T : ℕ → ℕ := fun n => ⌈C' * m M ^ (n - 3 / 4 : ℝ)⌉₊ with hT
  set x := m M ^ (1 / 8 : ℝ) with hx
  set θ := ⌈c * m M⌉₊ with hθ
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
      calc _ ≤ (#(popularLabels P.graph P.live θ) : ℝ) * θ :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
        _ ≤ degreeSum P.graph P.live * 2 := by exact_mod_cast h2
        _ ≤ _ := by linarith
    have h5 : (#(popularLabels P.graph P.live θ) : ℝ) ≤ 2 * (D * A) / c := by
      rw [le_div_iff₀ hc]
      refine le_of_mul_le_mul_right ?_ hm0
      linarith
    exact_mod_cast h5.trans (Nat.le_ceil _)
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  set I := (range (J + 1) ×ˢ range (J + 1)).filter fun q => 1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ J with hI
  set B₃ := I.biUnion fun q => chainBad P.graph P.live θ R q.1 q.2 (T (q.1 + q.2)) with hB₃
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
  have hmono : ∀ p e l e' l' : ℝ, 0 ≤ p → p ≤ N → 0 ≤ e → e ≤ e' → 0 ≤ l → l ≤ l' → ∀ r n : ℕ,
      (1 + p) ^ r * (2 * e) ^ n * (140 * l ^ 2) ≤ (1 + N) ^ r * (2 * e') ^ n * (140 * l' ^ 2) := by
    intro p e l e' l' h1 h2 h3 h4 h5 h6 r n
    have : 0 ≤ e' := h3.trans h4
    gcongr
  have hbad : ∀ q ∈ I, (#(chainBad P.graph P.live θ R q.1 q.2 (T (q.1 + q.2))) : ℝ) ≤
      ε / (3 * (J + 1) ^ 2) * m M := by
    rintro ⟨i, j⟩ hq
    obtain ⟨-, hn1, hnJ⟩ := mem_filter.1 hq
    dsimp only at hn1 hnJ ⊢
    have h2 := card_chainBad_mul_le (Nat.ceil_pos.2 hx0) hP θ R i j (T (i + j))
    rw [h3] at h2
    have hTn : C' * x ^ (8 * (i + j) - 6) ≤ T (i + j) := by
      rw [← hpow _ hn1]
      exact Nat.le_ceil _
    set n := i + j
    have hxn : m M ^ n * x ^ 2 = m M * x ^ (8 * n - 6) := by
      rw [← hμ8, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < C' * x ^ (8 * n - 6))
    calc _ ≤ (#(chainBad P.graph P.live θ R i j (T n)) : ℝ) * T n :=
          mul_le_mul_of_nonneg_left hTn (Nat.cast_nonneg _)
      _ ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (2 * R + 2 * R * n) *
          (2 * (degreeSum P.graph P.live : ℝ)) ^ n * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
      _ ≤ (1 + N) ^ (2 * R + 2 * R * n) * (2 * (D * A * m M)) ^ n * (140 * (2 * x) ^ 2) :=
        hmono _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hΛ) (Nat.cast_nonneg _) hS
          (Nat.cast_nonneg _) hL2 _ _
      _ = (1 + N) ^ (2 * R + 2 * R * n) * (2 * (D * A)) ^ n * 560 * (m M ^ n * x ^ 2) := by
        rw [show 2 * (D * A * m M) = 2 * (D * A) * m M by ring, mul_pow]; ring
      _ ≤ Q * (m M ^ n * x ^ 2) := by
        have h5 : (1 + N : ℝ) ^ (2 * R + 2 * R * n) ≤ (1 + N) ^ (2 * R + 2 * R * J) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by gcongr)
        have h6 : (2 * (D * A)) ^ n ≤ (1 + 2 * (D * A)) ^ J :=
          (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
            (pow_le_pow_right₀ (by linarith [mul_pos hD hA]) hnJ)
        rw [hQ]
        gcongr
      _ = _ := by rw [hxn, hCQ]; ring
  have hc3 : (#B₃ : ℝ) ≤ ε / 3 * m M := by
    have h2 : (#I : ℝ) ≤ (J + 1) ^ 2 := by
      have h := card_filter_le (range (J + 1) ×ˢ range (J + 1)) fun q => 1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ J
      rw [card_product, card_range, ← sq] at h
      exact_mod_cast h
    calc (#B₃ : ℝ) ≤ ∑ q ∈ I, (#(chainBad P.graph P.live θ R q.1 q.2 (T (q.1 + q.2))) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ #I * (ε / (3 * (J + 1) ^ 2) * m M) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ hbad
      _ ≤ (J + 1) ^ 2 * (ε / (3 * (J + 1) ^ 2) * m M) := by gcongr
      _ = _ := by field_simp
  refine ⟨B₁ ∪ (B₂ ∪ B₃), union_subset hB₁ (union_subset (filter_subset _ _)
    (biUnion_subset.2 fun _ _ => filter_subset _ _)), ?_, ?_⟩
  · have h3 : (#(B₁ ∪ (B₂ ∪ B₃)) : ℝ) ≤ #B₁ + (#B₂ + #B₃) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    linarith
  · have hB : ∀ v ∈ P.live \ (B₁ ∪ (B₂ ∪ B₃)), v ∈ P.live \ B₁ ∧ v ∈ P.live ∧
        #(P.live.filter (P.graph.Adj v)) < R ∧ v ∉ B₃ := by
      intro v hv
      obtain ⟨hv, h2⟩ := mem_sdiff.1 hv
      rw [mem_union, mem_union, not_or, not_or] at h2
      exact ⟨mem_sdiff.2 ⟨hv, h2.1⟩, hv, not_le.1 fun h => h2.2.1 (mem_filter.2 ⟨hv, h⟩), h2.2.2⟩
    have hshort : ∀ u ∈ P.live \ (B₁ ∪ (B₂ ∪ B₃)), ∀ z, (popularOn P.graph P.live θ).Reachable u z →
        ∃ p : (popularOn P.graph P.live θ).Walk u z, p.length ≤ R := by
      intro u hu z hz
      obtain ⟨hu₁, huU, hdu, -⟩ := hB u hu
      refine exists_short_walk huU (fun hb => ?_) hdu hz
      obtain ⟨-, a, b, hab, hn, ⟨p, -⟩, q, -⟩ := mem_filter.1 hb
      exact hn (hcl.clique u hu₁ p.reachable q.reachable hab)
    refine ⟨⟨fun v hv => hcl.clique v (hB v hv).1, fun v hv => hcl.card v (hB v hv).1⟩, ?_⟩
    intro v hv i j s t a b hn1 hnJ ha hb hst hab
    by_contra hn
    refine (hB v hv).2.2.2 (mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, hn1, hnJ⟩, mem_filter.2 ⟨(hB v hv).2.1, a, b, s, t,
        hab, hn, ha.short hv hshort, hb.short hv hshort, hst⟩⟩)

/-- **In leaves of bounded average degree, `ChainCliques` may be assumed.** As
`limsup_le_of_deletion_pairJoined`, with `ChainCliques` in place of `PairJoinedCliques`: the deletion
hypothesis has to hold for some `c > 0` and every `C' > 0`. Here `D` and `J` are any functions of `K`. The
hypothesis is open for these leaves and for leaves of larger average degree. -/
theorem limsup_le_of_deletion_chain (D : ℕ → ℝ) (J : ℕ → ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ 1280 * Real.sqrt K * D K * c ≤ 1 ∧
      ∀ C' : ℝ, 0 < C' → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            ChainCliques P.graph P.live B ⌈c * m M⌉₊ (J K)
              (fun n => ⌈C' * m M ^ (n - 3 / 4 : ℝ)⌉₊) (δ ^ 2 * K / 200)) →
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
  obtain ⟨C', hC', h2⟩ := exists_chainCliques (by positivity : 0 < 10 * s) hE0 hc hE1
    (by positivity : 0 < δ * s / 3) (J K)
  filter_upwards [hK C' hC', h2] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP (hdeg.trans (by gcongr; exact le_max_left _ _)) d
  refine ⟨B, hB, hBc.trans ?_, ⟨h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩, h3.chain⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
