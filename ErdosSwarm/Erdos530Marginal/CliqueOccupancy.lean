import ErdosSwarm.Erdos530Marginal.OccupancyCore

/-!
# Erdős #530 P9fv: neighbourhoods with bounded clique number

`OccupancyCore.lean` gives an occupancy condition for a site whose neighbours have independent sets
of linear size in every part. Here linear size is replaced by the size that Ramsey's theorem gives:
a set of vertices without a clique of more than `r` elements always has it.

* `card_le_of_clique_le`: if the cliques in `F` have at most `r` elements and the independent sets
  at most `a`, then `#F ≤ (2 a) ^ r`.
* `exists_localOccupancy_of_clique_le`: for all `r` and `t ≥ 1` there is one `α` such that
  `LocalOccupancy G T α (2 / t)` holds whenever the cliques in `T` have at most `r` elements. This
  is Shearer's argument: the independent subsets with fewer than `t` elements are few, since `#F` is
  polynomial in the size of the largest independent set.
* `cliqueSites`: the sites with more than `C K` neighbours, or with a clique of more than `r`
  neighbours.
* `eventually_occupancyExcess_subset_cliqueSites`: for fixed `r` and `C`, and every large `K`, the
  sites failing the occupancy condition are among these.
* `limsup_le_of_deletion_clique`: for any fixed `r` and `C`, the weighted deletion hypothesis is
  needed only for weightings with more than an `η_K`-fraction on `cliqueSites`, and also more than
  an `η_K`-fraction on the sites failing the local Reed condition.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- **A Ramsey bound.** If every clique in `F` has at most `r` elements and every independent set in
`F` at most `a`, then `#F ≤ (2 a) ^ r`. -/
theorem card_le_of_clique_le {G : SimpleGraph V} {a : ℕ} (r : ℕ) : ∀ F : Finset V,
    (∀ Q ⊆ F, G.IsClique (Q : Set V) → Q.card ≤ r) → (∀ I ∈ indepSets G F, I.card ≤ a) →
    F.card ≤ (2 * a) ^ r := by
  induction r with
  | zero =>
    intro F hF _
    have : F = ∅ := eq_empty_of_forall_notMem fun v hv => by
      have := hF {v} (singleton_subset_iff.2 hv) (by simp)
      simp at this
    simp [this]
  | succ r ih =>
    intro F hF ha
    obtain ⟨I, hI, hmax⟩ := exists_max_image (indepSets G F) card
      ⟨∅, mem_indepSets.2 ⟨empty_subset _, by simp⟩⟩
    obtain ⟨hIF, hIi⟩ := mem_indepSets.1 hI
    have hcov : F ⊆ I.biUnion fun v => insert v (F.filter (G.Adj v)) := by
      intro u hu
      by_contra hcon
      simp only [mem_biUnion, mem_insert, mem_filter, not_exists, not_and, not_or] at hcon
      have huI : u ∉ I := fun h => (hcon u h).1 rfl
      have h1 : insert u I ∈ indepSets G F := by
        refine mem_indepSets.2 ⟨insert_subset hu hIF, fun x hx y hy => ?_⟩
        rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact G.irrefl
        · exact fun h => (hcon y hy').2 hu h.symm
        · exact (hcon x hx').2 hu
        · exact hIi x hx' y hy'
      have := hmax _ h1
      rw [card_insert_of_notMem huI] at this
      omega
    have hN : ∀ v ∈ I, (insert v (F.filter (G.Adj v))).card ≤ (2 * a) ^ r + 1 := by
      intro v hv
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (ih _ (fun Q hQ hQc => ?_)
        fun J hJ => ?_) 1)
      · have hvQ : v ∉ Q := fun h => G.irrefl (mem_filter.1 (hQ h)).2
        have h1 := hF (insert v Q) (insert_subset (hIF hv) (hQ.trans (filter_subset _ _))) (by
          rw [coe_insert]
          exact hQc.insert fun u hu _ => (mem_filter.1 (hQ hu)).2)
        rw [card_insert_of_notMem hvQ] at h1
        omega
      · obtain ⟨h1, h2⟩ := mem_indepSets.1 hJ
        exact ha J (mem_indepSets.2 ⟨h1.trans (filter_subset _ _), h2⟩)
    have h1 := (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ hN)
    have h2 := ha I hI
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have : I.card = 0 := by omega
      rw [this, Nat.zero_mul] at h1
      exact h1.trans (Nat.zero_le _)
    · have h3 : 1 ≤ (2 * a) ^ r := Nat.one_le_pow _ _ (by omega)
      calc F.card ≤ I.card * ((2 * a) ^ r + 1) := h1
        _ ≤ a * ((2 * a) ^ r + (2 * a) ^ r) := Nat.mul_le_mul h2 (by omega)
        _ = (2 * a) ^ (r + 1) := by ring

/-- A set with `n` elements has at most `t (n + 1) ^ t` subsets with fewer than `t` elements. -/
lemma card_filter_card_lt_le_pow (F : Finset V) (t : ℕ) :
    (F.powerset.filter fun U => U.card < t).card ≤ t * (F.card + 1) ^ t := by
  have h1 : (F.powerset.filter fun U => U.card < t) ⊆
      (range t).biUnion fun j => F.powersetCard j := fun U hU => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hU
    exact mem_biUnion.2 ⟨_, mem_range.2 h2, mem_powersetCard.2 ⟨mem_powerset.1 h1, rfl⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ ((F.card + 1) ^ t)
    fun j hj => ?_).trans_eq (by rw [card_range]))
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (mem_range.1 hj).le))

/-- The exponential `2 ^ a` beats every power of `a`. -/
lemma exists_forall_mul_pow_le_two_pow (r t : ℕ) :
    ∃ A : ℕ, ∀ a ≥ A, 2 * (t * ((2 * a) ^ r + 1) ^ t) ≤ 2 ^ a := by
  let k := (r + 1) * t
  let c : ℝ := 2 * t * 4 ^ k + 1
  have hc : 0 < c := by positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two (α := ℝ))).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / c))
  obtain ⟨A, hA⟩ := eventually_atTop.1 h
  refine ⟨max A 1, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (le_max_right _ _).trans ha
  have h1 := hA a ((le_max_left _ _).trans ha)
  rw [div_lt_div_iff₀ (by positivity) hc, one_mul] at h1
  have h2 : (2 * a) ^ r + 1 ≤ (4 * a) ^ (r + 1) := by
    have h3 : (2 * a) ^ r ≤ (4 * a) ^ r := Nat.pow_le_pow_left (by omega) r
    have h4 : 1 ≤ (4 * a) ^ r := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : ((2 * a) ^ r + 1) ^ t ≤ 4 ^ k * a ^ k := by
    refine (Nat.pow_le_pow_left h2 t).trans_eq ?_
    rw [← pow_mul, mul_pow]
  have h4 : (2 * (t * ((2 * a) ^ r + 1) ^ t) : ℝ) ≤ 2 * (t * (4 ^ k * a ^ k)) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t h3)
  have h5 : (0 : ℝ) ≤ (a : ℝ) ^ k := by positivity
  have h6 : (2 * (t * ((2 * a) ^ r + 1) ^ t) : ℝ) ≤ 2 ^ a := by
    refine h4.trans (le_trans ?_ h1.le)
    simp only [c]
    nlinarith
  exact_mod_cast h6

/-- **Bounded clique number.** For all `r` and `t ≥ 1` there is an `α` that works for every graph:
if every clique in `T` has at most `r` elements, then `LocalOccupancy G T α (2 / t)`. -/
theorem exists_localOccupancy_of_clique_le (r : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ α : ℚ, ∀ {V : Type*} (G : SimpleGraph V) (T : Finset V),
      (∀ Q ⊆ T, G.IsClique (Q : Set V) → Q.card ≤ r) → LocalOccupancy G T α (2 / t) := by
  obtain ⟨A, hA⟩ := exists_forall_mul_pow_le_two_pow r t
  refine ⟨2 ^ (2 * A) ^ r + 1, fun {V} G T hT F hF => ?_⟩
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hS0 : 0 ≤ ∑ U ∈ indepSets G F, (U.card : ℚ) := sum_nonneg fun U _ => by positivity
  have hsub : indepSets G F ⊆ F.powerset := fun U hU => mem_powerset.2 (mem_indepSets.1 hU).1
  obtain ⟨I, hI, hmax⟩ := exists_max_image (indepSets G F) card
    ⟨∅, mem_indepSets.2 ⟨empty_subset _, by simp⟩⟩
  obtain ⟨hIF, hIi⟩ := mem_indepSets.1 hI
  have hn := card_le_of_clique_le r F (fun Q hQ => hT Q (hQ.trans hF)) hmax
  rcases le_total I.card A with hle | hle
  · -- few vertices, hence few independent sets
    have h1 : (indepSets G F).card ≤ 2 ^ (2 * A) ^ r := by
      refine (card_le_card hsub).trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right two_pos (hn.trans (Nat.pow_le_pow_left (by omega) r))
    have h2 : ((indepSets G F).card : ℚ) ≤ 2 ^ (2 * A) ^ r := by exact_mod_cast h1
    have := mul_nonneg (by positivity : (0 : ℚ) ≤ 2 / t) hS0
    linarith
  -- at most half of the independent sets have fewer than `t` elements
  have h1 : 2 ^ I.card ≤ (indepSets G F).card := by
    rw [← card_powerset]
    refine card_le_card fun U hU => mem_indepSets.2 ?_
    have hU := mem_powerset.1 hU
    exact ⟨hU.trans hIF, fun u hu w hw => hIi u (hU hu) w (hU hw)⟩
  have h2 : 2 * ((indepSets G F).filter fun U => U.card < t).card ≤ (indepSets G F).card := by
    refine le_trans (Nat.mul_le_mul_left 2 ?_) ((hA _ hle).trans h1)
    refine (card_le_card (filter_subset_filter _ hsub)).trans
      ((card_filter_card_lt_le_pow F t).trans ?_)
    exact Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) t)
  have h3 := card_filter_add_card_filter_not (s := indepSets G F) fun U => U.card < t
  have h4 : (indepSets G F).card ≤ 2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by
    omega
  have h4' : ((indepSets G F).card : ℚ) ≤
      2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by exact_mod_cast h4
  have hbig : (t : ℚ) * ((indepSets G F).filter fun U => ¬ U.card < t).card ≤
      ∑ U ∈ indepSets G F, (U.card : ℚ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun U => ¬ U.card < t) _) fun U _ _ => by positivity)
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun U hU => by exact_mod_cast not_lt.1 (mem_filter.1 hU).2
  have h5 := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℚ) ≤ 2 / t)
  have h6 : (2 : ℚ) / t * (t * ((indepSets G F).filter fun U => ¬ U.card < t).card) =
      2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by field_simp
  have h7 : (0 : ℚ) ≤ 2 ^ (2 * A) ^ r := by positivity
  linarith

/-- `v` has more than `d` neighbours in `Z`, or a clique of more than `r` neighbours there. -/
def ManyOrClique (r d : ℕ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  d < (Z.filter (G.Adj v)).card ∨ ∃ Q ⊆ Z.filter (G.Adj v), G.IsClique (Q : Set V) ∧ r < Q.card

/-- The vertices of `G[Z]` with more than `C K` neighbours there, or with a clique of more than `r`
neighbours. -/
noncomputable def cliqueSites (r C K : ℕ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ManyOrClique r (C * K) G Z v

lemma occupancy_row_le {α K d : ℚ} {C : ℕ} (hK : 0 < K) (hα : 0 ≤ α) (hαK : 8 * α ≤ K)
    (hd0 : 0 ≤ d) (hd : d ≤ C * K) :
    (α + 2 / ((16 * C + 1 : ℕ) : ℚ) * d) * ((1 / K) * (2 - 1 / K)) ≤ 1 / 2 := by
  have hC : (0 : ℚ) < ((16 * C + 1 : ℕ) : ℚ) := by positivity
  have h1 : 2 / ((16 * C + 1 : ℕ) : ℚ) * d ≤ K / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    push_cast
    nlinarith
  have h2 : (0 : ℚ) < 1 / K := by positivity
  have h3 : 1 / K * (2 - 1 / K) ≤ 1 / K * 2 := mul_le_mul_of_nonneg_left (by linarith) h2.le
  calc _ ≤ (α + 2 / ((16 * C + 1 : ℕ) : ℚ) * d) * (1 / K * 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ K / 4 * (1 / K * 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := by field_simp; norm_num

/-- The case of one graph: `α` is the constant of `exists_localOccupancy_of_clique_le` for `r` and
`t = 16 C + 1`. -/
lemma occupancyExcess_subset_cliqueSites [DecidableEq V] {G : SimpleGraph V} {Z : Finset V}
    {r C K : ℕ} {α δ a : ℚ} (hK : 0 < K) (hδ : δ = 1 / (K : ℚ) * (2 - 1 / (K : ℚ)))
    (hαK : 8 * α ≤ K) (ha : 1 / 2 ≤ a)
    (hα : ∀ T : Finset V, (∀ Q ⊆ T, G.IsClique (Q : Set V) → Q.card ≤ r) →
      LocalOccupancy G T α (2 / ((16 * C + 1 : ℕ) : ℚ))) :
    occupancyExcess δ a G Z ⊆ cliqueSites r C K G Z := by
  intro v hv
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvZ, ?_⟩
  by_contra hcon
  obtain ⟨hdeg, hQ⟩ := not_or.1 hcon
  have hocc := hα (Z.filter (G.Adj v)) fun Q hQZ hQc => not_lt.1 fun h => hQ ⟨Q, hQZ, hQc, h⟩
  have hd : ((Z.filter (G.Adj v)).card : ℚ) ≤ C * K := by exact_mod_cast not_lt.1 hdeg
  refine hv ⟨α, _, by positivity, _, subset_rfl, hocc, ?_⟩
  rw [Finset.sdiff_self, card_empty, Nat.cast_zero, add_zero, hδ]
  exact (occupancy_row_le (by exact_mod_cast hK) hocc.nonneg hαK (Nat.cast_nonneg _) hd).trans ha

/-- **Failing sites have many neighbours or a large clique.** Let `a_K → 1`, `b = 1/K`, and fix `r`
and `C`. For every large `K`, in every graph, each vertex that fails the occupancy condition for
`(b (2 - b), a_K)` has more than `C K` neighbours or a clique of more than `r` neighbours. -/
theorem eventually_occupancyExcess_subset_cliqueSites {a : ℕ → ℚ}
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1)) (r C : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Z : Finset V),
      occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) G Z ⊆ cliqueSites r C K G Z := by
  obtain ⟨α, hα⟩ := exists_localOccupancy_of_clique_le r (Nat.succ_pos (16 * C))
  filter_upwards [halim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop (⌈8 * α⌉₊ + 1)] with K haK hK V _ G Z
  have haK' : (1 / 2 : ℚ) < a K := by
    have : (((1 / 2 : ℚ)) : ℝ) < a K := by push_cast; exact haK
    exact_mod_cast this
  exact occupancyExcess_subset_cliqueSites (by omega) rfl
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 * α⌉₊ ≤ K))) haK'.le (hα G)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only weightings on sites with many neighbours or large cliques matter.** Fix `r` and `C`. Let
`ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely
many `K`, every final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live
sites of total at least `ε_K m` that puts more than an `η_K`-fraction of it on the sites failing the
local Reed condition, and more than an `η_K`-fraction on the sites with more than `C K` neighbours
or a clique of more than `r` neighbours. Then some set `X` of live sites carries at most `η_K` of
the weight, and the graph without `X` is `(b (2 - b), a_K)`-tight, `b = 1/K`. Under these
assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_clique (r C₀ : ℕ) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K * ∑ v ∈ P.live, w v < ∑ v ∈ cliqueSites r C₀ K P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_occupancy hε ha hη hlim halim hηlim
    ((h.and_eventually (eventually_occupancyExcess_subset_cliqueSites halim r C₀)).mono
      fun K hK A hA => ?_)
  filter_upwards [hK.1 A hA] with M hM C hC hcard P hP w hw0 hw1 hwB h1 h2
  exact hM C hC hcard P hP w hw0 hw1 hwB h1
    (h2.trans_le (sum_le_sum_of_subset_of_nonneg (hK.2 P.graph P.live) fun v _ _ => hw0 v))

end ErdosSwarm.Erdos530Marginal
