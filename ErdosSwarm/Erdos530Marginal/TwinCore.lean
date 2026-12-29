import ErdosSwarm.Erdos530Replication
import ErdosSwarm.Erdos530Marginal.MinimalCore

/-!
# Erdős #530 P9fi: only disjoint twin-free, clique-dense pieces matter

`MinimalCore.lean` asks for deletions only where disjoint minimal obstructions cover many vertices.
Here minimal obstructions are replaced by sets described by adjacency alone.

* `ApproxCliqueTight.comap`: replacing each vertex of a `(δ, a)`-clique-tight graph by an
  independent set (possibly empty) keeps it `(δ, a)`-clique-tight, with the same `δ` and `a`.
* `ApproxCliqueTight.of_erase_of_twin`: so a vertex `w` can be restored if some other vertex has the
  same neighbours, whatever the degree of `w` is.
* `MinObstruction.not_twins`: distinct vertices of a minimal obstruction `M` have different
  neighbourhoods in `M`.
* `IrreducibleCore`: clique-dense, without a separating clique, and without such twins. Every
  minimal obstruction is one (`MinObstruction.irreducibleCore`).
* `limsup_le_of_deletion_irreducibleCore`: the conditional `1/√2` bound needs deletions only in
  final leaves where disjoint irreducible cores have more than `ε_K m` vertices in total.

The deletion hypothesis for the remaining leaves is open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V W : Type*}

/-- Pulling a point of the stable-set polytope back along `f` gives a point of the stable-set
polytope of the blow-up `H.comap f`. -/
lemma comp_mem_stab_comap {H : SimpleGraph W} (f : V → W) {y : W → ℚ} (hy : y ∈ stab H) :
    y ∘ f ∈ stab (H.comap f) := by
  have key : stab H ⊆ LinearMap.funLeft ℚ ℚ f ⁻¹' stab (H.comap f) := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    exact subset_convexHull ℚ _ ⟨f ⁻¹' S, fun a ha b hb _ hadj =>
      hS ha hb (H.ne_of_adj hadj) hadj, rfl⟩
  exact key hy

/-- **Blow-ups by independent sets.** `H.comap f` replaces each vertex of `H` by an independent set,
the fibre of `f`, and joins `u` to `v` exactly when `H` joins `f u` to `f v`. If `H` is
`(δ, a)`-clique-tight, then so is `H.comap f`. -/
theorem ApproxCliqueTight.comap [Finite V] {H : SimpleGraph W} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (hH : ApproxCliqueTight δ a H) (f : V → W) : ApproxCliqueTight δ a (H.comap f) := by
  cases nonempty_fintype V
  intro x h0 h1 h2
  -- a heaviest vertex in each nonempty part
  have pick : ∀ w : Set.range f, ∃ u, f u = w ∧ ∀ v, f v = w → x v ≤ x u := by
    rintro ⟨_, v₀, rfl⟩
    obtain ⟨u, hu, hmax⟩ := (univ.filter fun v => f v = f v₀).exists_max_image x ⟨v₀, by simp⟩
    exact ⟨u, by simpa using hu, fun v hv => hmax v (by simpa using hv)⟩
  choose u hu hmax using pick
  have uinj : Function.Injective u := fun p q h => Subtype.ext (by rw [← hu p, ← hu q, h])
  have hy := hH.of_embedding (Embedding.induce (Set.range f)) hδ (x ∘ u) (fun w => h0 _)
    (fun w => h1 _) fun K hK => by
      have := h2 (K.map ⟨u, uinj⟩) (by
        intro p hp q hq hpq
        obtain ⟨p, hp', rfl⟩ := mem_map.1 (mem_coe.1 hp)
        obtain ⟨q, hq', rfl⟩ := mem_map.1 (mem_coe.1 hq)
        change H.Adj (f (u p)) (f (u q))
        rw [hu, hu]
        exact hK hp' hq' fun e => hpq (by rw [e]))
      rwa [sum_map] at this
  exact mem_stab_of_le (comp_mem_stab_comap (Set.rangeFactorization f) hy)
    (fun v => div_nonneg (h0 v) ha.le)
    fun v => div_le_div_of_nonneg_right (hmax ⟨f v, v, rfl⟩ v rfl) ha.le

variable [DecidableEq V]

/-- **A twin costs nothing.** Let `u ≠ w` have the same neighbours in `Y`, so that they are not
adjacent. If `G[Y]` without `w` is `(δ, a)`-clique-tight, then so is `G[Y]`. -/
theorem ApproxCliqueTight.of_erase_of_twin {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {Y : Finset V} {u w : V} (hu : u ∈ Y) (huw : u ≠ w)
    (hN : ∀ z ∈ Y, G.Adj u z ↔ G.Adj w z)
    (h : ApproxCliqueTight δ a (G.induce ((Y.erase w : Finset V) : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  -- `G[Y]` is the blow-up of `G[Y \ w]` in which `u` is replaced by `{u, w}`
  let g : ↥(Y : Set V) → ↥((Y.erase w : Finset V) : Set V) := fun z =>
    if hz : z.1 = w then ⟨u, mem_coe.2 (mem_erase.2 ⟨huw, hu⟩)⟩
    else ⟨z.1, mem_coe.2 (mem_erase.2 ⟨hz, z.2⟩)⟩
  have hg : ∀ z : (Y : Set V), (g z : V) = if z.1 = w then u else z.1 := fun z => by
    by_cases hz : z.1 = w <;> simp [g, hz]
  have e : G.induce (Y : Set V) = (G.induce ((Y.erase w : Finset V) : Set V)).comap g := by
    ext p q
    change G.Adj p.1 q.1 ↔ G.Adj (g p) (g q)
    rw [hg, hg]
    by_cases hp : p.1 = w <;> by_cases hq : q.1 = w
    · simp [hp, hq]
    · rw [if_pos hp, if_neg hq, hp, hN _ q.2]
    · rw [if_neg hp, if_pos hq, hq, G.adj_comm, G.adj_comm p.1 u, hN _ p.2]
    · rw [if_neg hp, if_neg hq]
  rw [e]
  exact h.comap hδ ha g

/-- **No twins.** Distinct vertices of a minimal obstruction `M` have different neighbourhoods in
`M`. -/
theorem MinObstruction.not_twins {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {M : Finset V} (h : MinObstruction δ a G M) {u w : V} (hu : u ∈ M) (hw : w ∈ M) (huw : u ≠ w) :
    ∃ z ∈ M, ¬ (G.Adj u z ↔ G.Adj w z) := by
  by_contra hc
  push Not at hc
  exact h.1 (.of_erase_of_twin hδ ha hu huw (fun z hz => by simpa using hc z hz)
    (h.2 _ (erase_ssubset hw)))

/-- The conditions on `M` that are known for a minimal obstruction and only speak of adjacency in
`G[M]`: no vertex can be restored by the clique rule, no clique separates `M`, and distinct
vertices have different neighbourhoods in `M`. -/
structure IrreducibleCore (δ a : ℚ) (G : SimpleGraph V) (M : Finset V) : Prop where
  cliqueDense : CliqueDense δ a G M
  no_separating_clique : ∀ A B : Finset V, A ∪ B = M → G.IsClique ((A ∩ B : Finset V) : Set V) →
    (∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w) → A = M ∨ B = M
  no_twins : ∀ u ∈ M, ∀ w ∈ M, u ≠ w → ∃ z ∈ M, ¬ (G.Adj u z ↔ G.Adj w z)

/-- Every minimal obstruction is an irreducible core. -/
theorem MinObstruction.irreducibleCore {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {M : Finset V} (h : MinObstruction δ a G M) : IrreducibleCore δ a G M where
  cliqueDense := h.cliqueDense ha
  no_separating_clique := fun _ _ hAB hK hsep => h.eq_or_eq_of_clique_cover hδ hAB hK hsep
  no_twins := fun _ hu _ hw huw => h.not_twins hδ ha hu hw huw

/-- If `Y` contains no nonempty irreducible core, then `G[Y]` is `(δ, a)`-clique-tight. -/
theorem approxCliqueTight_of_no_irreducibleCore {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) (Y : Finset V) (h : ∀ M ⊆ Y, M.Nonempty → ¬ IrreducibleCore δ a G M) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  by_contra hn
  obtain ⟨M, hMY, hM⟩ := exists_minObstruction Y hn
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact hM.1 .induce_empty
  · exact h M hMY hne (hM.irreducibleCore hδ ha)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only leaves with many disjoint irreducible cores matter.** Let `ε_K / √K → 0` and `a_K → 1`.
Suppose that, for infinitely many `K`, every final leaf containing pairwise disjoint irreducible
cores for `(b (2 - b), a_K)`, `b = 1/K`, with more than `ε_K m` live sites in total becomes
`(b (2 - b), a_K)`-clique-tight after deleting at most `ε_K m` live sites. Then
`limsup ℓ(N)/√N ≤ 1/√2`. Which leaves the hypothesis speaks of depends only on their graphs, not on
the stable-set polytope. The hypothesis is open. -/
theorem limsup_le_of_deletion_irreducibleCore {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ F : Finset (Finset ℕ), (∀ Z ∈ F, Z ⊆ P.live ∧
          IrreducibleCore ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph Z) →
        (F : Set (Finset ℕ)).PairwiseDisjoint id → ε K * m M < ∑ Z ∈ F, (Z.card : ℝ) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_minObstruction hε ha hlim halim
    ((h.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP F hF hFd hB
  exact hM C hC hcard P hP F (fun Z hZ => ⟨(hF Z hZ).1, (hF Z hZ).2.irreducibleCore hb (ha K)⟩)
    hFd hB

end ErdosSwarm.Erdos530Marginal
