import ErdosSwarm.Erdos530Marginal.MixedCore
import ErdosSwarm.Erdos530Marginal.OccupancyCore

/-!
# Erdős #530 P9ft: mixing the local Reed condition and the occupancy condition

`MixedCore.lean` lets each site use the local Reed condition or the sparse condition.
`OccupancyCore.lean` weakens the sparse condition: the set `T` of neighbours need not be
independent, it only has to satisfy `LocalOccupancy G T α β`. Here each site may use the local Reed
condition or the occupancy condition, with `T` outside the set `R` of Reed sites.

The random independent set is that of `MixedCore.lean`. Given its part in `R`, the rest is a
uniformly random independent set, so `card_indep_le_of_occupancy` applies to it.

* `sum_le_occupancy`: the local inequality at a site outside `R`.
* `div_mem_stab_of_occMixed_sum_le`: the criterion for weights.
* `ApproxCliqueTight.of_occMixedRestorable`: the criterion for `(δ, a)`-clique-tightness.
* `limsup_le_of_deletion_occMixed`: the weighted deletion hypothesis is needed only for weightings
  that put more than an `η_K`-fraction on `occMixedExcess R` for every set `R` of sites that satisfy
  the local Reed condition. By `occMixedExcess_subset` this covers `limsup_le_of_deletion_mixed`; by
  `occMixedExcess_empty` and `occMixedExcess_sdiff_subset` it covers
  `limsup_le_of_deletion_occupancy`.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- **The local inequality at an occupancy site.** Let `v ∉ R`, and let `T` be a set of neighbours
of `v` outside `R` with `LocalOccupancy G T α β` and `β ≥ 0`. The count of
`card_indep_le_of_occupancy` holds for the independent sets with `k` vertices in `R`, weighted by
any function `ω ≥ 0` of their part in `R`. -/
theorem sum_le_occupancy {G : SimpleGraph V} {A R T : Finset V} {v : V} {α β : ℚ} {k : ℕ}
    {ω : Finset V → ℚ} (hω : ∀ C ⊆ A, 0 ≤ ω C) (hβ : 0 ≤ β) (hv : v ∈ A) (hvR : v ∉ R)
    (hT : T ⊆ A.filter (G.Adj v)) (hTR : ∀ u ∈ T, u ∉ R) (hocc : LocalOccupancy G T α β) :
    ∑ S ∈ indepSetsOn G A R k, ω (S ∩ R) ≤ ∑ S ∈ indepSetsOn G A R k, ω (S ∩ R) *
      (α * (if v ∈ S then 1 else 0) + β * (S ∩ T).card +
        (S ∩ (A.filter (G.Adj v) \ T)).card) := by
  have hα := hocc.nonneg
  set E := A.filter (G.Adj v) \ T with hE
  have hmaps : ∀ S ∈ indepSetsOn G A R k, S ∩ R ∈ (indepSetsOn G A R k).image (· ∩ R) :=
    fun S hS => mem_image_of_mem _ hS
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun C hC => ?_
  obtain ⟨S₀, hS₀, rfl⟩ := mem_image.1 hC
  obtain ⟨⟨hSA, hSi⟩, hSk⟩ := mem_indepSetsOn.1 hS₀
  set C := S₀ ∩ R
  have hCS : C ⊆ S₀ := inter_subset_left
  have hCR : C ⊆ R := inter_subset_right
  have hCA : C ⊆ A := hCS.trans hSA
  have e1 : ∀ g : Finset V → ℚ, ∑ S ∈ (indepSetsOn G A R k).filter (fun S => S ∩ R = C),
      ω (S ∩ R) * g S = ω C * ∑ S ∈ (indepSetsOn G A R k).filter (fun S => S ∩ R = C), g S := by
    intro g
    rw [mul_sum]
    exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]
  have e2 := e1 fun _ => 1
  simp only [mul_one] at e2
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (hω C hCA)
  set B := (A \ R).filter fun u => ∀ w ∈ C, ¬ G.Adj u w with hB
  have hBA : ∀ u ∈ B, u ∈ A ∧ u ∉ R := fun u hu => mem_sdiff.1 (mem_filter.1 hu).1
  have hinj : Set.InjOn (C ∪ ·) (indepSets G B : Set (Finset V)) := by
    intro U hU U' hU' h
    have hd : ∀ W ∈ indepSets G B, (C ∪ W) \ R = W := fun W hW => by
      ext u
      rw [mem_sdiff, mem_union]
      have h1 := @hCR u
      have h2 := fun h => (hBA u ((mem_indepSets.1 hW).1 h)).2
      tauto
    rw [← hd U hU, ← hd U' hU']
    exact congrArg (· \ R) h
  rw [filter_inter_eq hCA hCR (fun u hu w hw => hSi u (hCS hu) w (hCS hw)) hSk,
    sum_image hinj, sum_image hinj, sum_const, nsmul_eq_mul, mul_one]
  by_cases hvB : v ∈ B
  · -- no neighbour of `v` lies in `C`: use the unweighted count in `B`
    refine (card_indep_le_of_occupancy (T := T ∩ B) hβ hvB (fun u hu => ?_)
      (hocc.mono inter_subset_left)).trans (sum_le_sum fun U hU => ?_)
    · obtain ⟨huT, huB⟩ := mem_inter.1 hu
      exact mem_filter.2 ⟨huB, (mem_filter.1 (hT huT)).2⟩
    · have hvC : v ∉ C := fun h => hvR (hCR h)
      have h1 : ((U ∩ (T ∩ B)).card : ℚ) ≤ ((C ∪ U) ∩ T).card := by
        refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
        simp only [mem_inter, mem_union] at hu ⊢
        exact ⟨.inr hu.1, hu.2.1⟩
      have h2 : ((U ∩ (B.filter (G.Adj v) \ (T ∩ B))).card : ℚ) ≤ ((C ∪ U) ∩ E).card := by
        refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
        simp only [hE, mem_inter, mem_union, mem_sdiff, mem_filter] at hu ⊢
        exact ⟨.inr hu.1, ⟨(hBA u hu.2.1.1).1, hu.2.1.2⟩, fun h => hu.2.2 ⟨h, hu.2.1.1⟩⟩
      have h3 : (if v ∈ C ∪ U then (1 : ℚ) else 0) = if v ∈ U then 1 else 0 := by
        simp only [mem_union, hvC, false_or]
      have h4 := mul_le_mul_of_nonneg_left h1 hβ
      rw [h3]
      linarith
  · -- a neighbour of `v` in `C` pays for every set
    obtain ⟨z, hzC, hvz⟩ : ∃ z ∈ C, G.Adj v z := by
      by_contra hn
      exact hvB (mem_filter.2 ⟨mem_sdiff.2 ⟨hv, hvR⟩, fun w hw h => hn ⟨w, hw, h⟩⟩)
    have hzE : z ∈ E := mem_sdiff.2 ⟨mem_filter.2 ⟨hCA hzC, hvz⟩, fun h => hTR z h (hCR hzC)⟩
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun U _ => ?_
    have h1 : 1 ≤ ((C ∪ U) ∩ E).card :=
      card_pos.2 ⟨z, mem_inter.2 ⟨mem_union_left _ hzC, hzE⟩⟩
    have h2 : (1 : ℚ) ≤ ((C ∪ U) ∩ E).card := by exact_mod_cast h1
    have h3 : (0 : ℚ) ≤ α * (if v ∈ C ∪ U then 1 else 0) + β * ((C ∪ U) ∩ T).card := by
      split_ifs <;> positivity
    rw [Nat.cast_one]
    linarith

/-- **One random independent set for both kinds of sites.** Let `x` be positive on `A`, and for `v ∈
A ∩ R` let `b v` bound the weight of every clique in `A ∩ R` that contains `v`. Some point `p` of
the stable-set polytope, zero outside `A`, satisfies the inequality of `exists_stab_point` at every
`v ∈ A ∩ R`, and that of `exists_stab_point_occupancy` at every `v ∈ A \ R`, for `T` outside `R`. -/
theorem exists_stab_point_occMixed {G : SimpleGraph V} {A : Finset V} (R : Finset V) {x b : V → ℚ}
    (hx : ∀ u ∈ A, 0 < x u) (hK : ∀ v ∈ A, v ∈ R → ∀ K ⊆ A ∩ R, v ∈ K →
      G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v) :
    ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      (∀ v ∈ A, v ∈ R → 2 ≤ ∑ u ∈ closedNbhd G A v, p u + b v / x v * p v) ∧
      ∀ v ∈ A, v ∉ R → ∀ α β : ℚ, 0 ≤ β → ∀ T ⊆ A.filter (G.Adj v), (∀ u ∈ T, u ∉ R) →
        LocalOccupancy G T α β →
        1 ≤ α * p v + β * ∑ u ∈ T, p u + ∑ u ∈ A.filter (G.Adj v) \ T, p u := by
  obtain ⟨S₀, hS₀, hmax⟩ := (indepSets G A).exists_max_image (fun S => (S ∩ R).card)
    ⟨∅, mem_indepSets.2 ⟨empty_subset _, by simp⟩⟩
  set k := (S₀ ∩ R).card
  let M := indepSetsOn G A R k
  let w : Finset V → ℚ := fun S => ∏ u ∈ S ∩ R, x u
  have hw : ∀ S ∈ M, 0 < w S := fun S hS =>
    prod_pos fun u hu => hx u ((mem_indepSetsOn.1 hS).1.1 (mem_inter.1 hu).1)
  let Z : ℚ := ∑ S ∈ M, w S
  have hZ : 0 < Z := sum_pos hw ⟨S₀, mem_filter.2 ⟨hS₀, rfl⟩⟩
  let q : V → ℚ := fun u => ∑ S ∈ M, if u ∈ S then w S else 0
  have hq0 : ∀ u, 0 ≤ q u := fun u => sum_nonneg fun S hS => by
    split_ifs
    exacts [(hw S hS).le, le_rfl]
  have hsum : ∀ B : Finset V, ∑ u ∈ B, q u = ∑ S ∈ M, ((S ∩ B).card : ℚ) * w S := fun B => by
    simp only [q]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]
  refine ⟨fun u => q u / Z, ?_, fun u => div_nonneg (hq0 u) hZ.le, fun u hu => ?_,
    fun v hv hvR => ?_, fun v hv hvR α β hβ T hT hTR hocc => ?_⟩
  · have := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
      (t := M) (w := fun S => w S / Z) (z := fun S => (S : Set V).indicator (1 : V → ℚ))
      (fun S hS => div_nonneg (hw S hS).le hZ.le) (by rw [← sum_div]; exact div_self hZ.ne')
      fun S hS => subset_convexHull ℚ _ ⟨_, (mem_filter.1 (mem_filter.1 hS).1).2, rfl⟩
    refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr this
    simp only [q, sum_div, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      mem_coe, Pi.one_apply]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  · have : q u = 0 := sum_eq_zero fun S hS => if_neg fun h => hu ((mem_indepSetsOn.1 hS).1.1 h)
    simp only [this, zero_div]
  · have h := two_mul_sum_le_reed hx hv hvR hmax (hK v hv hvR)
    have h' : 2 * Z ≤ ∑ u ∈ closedNbhd G A v, q u + b v / x v * q v := by
      rw [hsum]
      exact h
    have e : ∑ u ∈ closedNbhd G A v, q u / Z + b v / x v * (q v / Z) =
        (∑ u ∈ closedNbhd G A v, q u + b v / x v * q v) / Z := by
      rw [← sum_div]
      ring
    change 2 ≤ ∑ u ∈ closedNbhd G A v, q u / Z + b v / x v * (q v / Z)
    rw [e, le_div_iff₀ hZ]
    exact h'
  · have h := sum_le_occupancy (k := k) (ω := fun C => ∏ u ∈ C, x u)
      (fun C hC => prod_nonneg fun u hu => (hx u (hC hu)).le) hβ hv hvR hT hTR hocc
    have h' : Z ≤ α * q v + β * ∑ u ∈ T, q u + ∑ u ∈ A.filter (G.Adj v) \ T, q u := by
      refine h.trans (le_of_eq ?_)
      rw [hsum, hsum]
      simp only [q]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      simp only [w]
      split_ifs <;> ring
    have e : α * (q v / Z) + β * ∑ u ∈ T, q u / Z +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / Z = (α * q v + β * ∑ u ∈ T, q u +
          ∑ u ∈ A.filter (G.Adj v) \ T, q u) / Z := by
      rw [← sum_div, ← sum_div]
      ring
    change 1 ≤ α * (q v / Z) + β * ∑ u ∈ T, q u / Z +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / Z
    rw [e, one_le_div hZ]
    exact h'

/-- **Mixed local conditions.** Let `x ≥ 0`, and let `R` be any set of vertices. Suppose that

* for `v ∈ R`, every clique in `R` that contains `v` has weight at most `b v`, and
  `x(N[v]) ≤ 2 a - b v`;
* for `v ∉ R`, `T v` is a set of neighbours of `v` outside `R` with
  `LocalOccupancy G (T v) (α v) (β v)`, `β v ≥ 0`, and `α x(v) + β x(T v) + x(N(v) \ T v) ≤ a`.

Then `x / a` lies in the stable-set polytope. -/
theorem div_mem_stab_of_occMixed_sum_le [Fintype V] {G : SimpleGraph V} {x b : V → ℚ} {a : ℚ}
    (ha : 0 < a) (h0 : ∀ u, 0 ≤ x u) (R : Finset V)
    (hK : ∀ v ∈ R, ∀ K ⊆ R, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v)
    (hR : ∀ v ∈ R, x v + ∑ u ∈ G.neighborFinset v, x u ≤ 2 * a - b v)
    (T : V → Finset V) (α β : V → ℚ) (hβ : ∀ v ∉ R, 0 ≤ β v)
    (hT : ∀ v ∉ R, ∀ u ∈ T v, G.Adj v u ∧ u ∉ R)
    (hocc : ∀ v ∉ R, LocalOccupancy G (T v) (α v) (β v))
    (hN : ∀ v ∉ R, α v * x v + β v * ∑ u ∈ T v, x u +
      ∑ u ∈ univ.filter (G.Adj v) \ T v, x u ≤ a) :
    (fun u => x u / a) ∈ stab G := by
  let c : V → V → ℚ := fun v u => if v ∈ R then
      ((if u = v ∨ G.Adj v u then 1 else 0) + if u = v then b v / x v else 0) / 2
    else (if u = v then α v else 0) + (if u ∈ T v then β v else 0) +
      if G.Adj v u ∧ u ∉ T v then 1 else 0
  have hb : ∀ v ∈ R, 0 ≤ b v := fun v hv => by
    have := hK v hv {v} (singleton_subset_iff.2 hv) (mem_singleton_self v) (by simp)
    rw [sum_singleton] at this
    exact (h0 v).trans this
  have hc : ∀ v u, 0 ≤ c v u := fun v u => by
    simp only [c]
    by_cases hv : v ∈ R
    · have := div_nonneg (hb v hv) (h0 v)
      rw [if_pos hv]
      split_ifs <;> linarith
    · have h1 := (hocc v hv).nonneg
      have h2 := hβ v hv
      rw [if_neg hv]
      split_ifs <;> linarith
  have hrowR : ∀ (A : Finset V) (v : V), v ∈ A → v ∈ R → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      (∑ u ∈ closedNbhd G A v, r u + b v / x v * r v) / 2 := by
    intro A v hv hvR r
    simp only [c, if_pos hvR, div_mul_eq_mul_div, add_mul, ite_mul, zero_mul, one_mul]
    rw [← sum_div, sum_add_distrib, sum_ite_eq' A v, if_pos hv, ← sum_filter]
    rfl
  have hrow : ∀ (A : Finset V) (v : V), v ∈ A → v ∉ R → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      α v * r v + β v * ∑ u ∈ A.filter (· ∈ T v), r u +
        ∑ u ∈ A.filter (G.Adj v) \ A.filter (· ∈ T v), r u := by
    intro A v hv hvR r
    have e : A.filter (G.Adj v) \ A.filter (· ∈ T v) = A.filter fun u => G.Adj v u ∧ u ∉ T v := by
      ext u
      simp only [mem_sdiff, mem_filter]
      tauto
    simp only [c, if_neg hvR, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
    rw [sum_ite_eq' A v, if_pos hv, ← sum_filter, ← sum_filter, ← mul_sum, e]
  let A₀ := univ.filter fun u => 0 < x u
  have hpos : ∀ u ∈ A₀, 0 < x u := fun u hu => (mem_filter.1 hu).2
  obtain ⟨y, hy, hxy⟩ := exists_smul_stab_of_cover (G := G) hc (U := A₀) (fun A hA => by
    obtain ⟨p, hp, hp0, hpA, hp1, hp2⟩ := exists_stab_point_occMixed (G := G) (A := A) R (b := b)
      (fun u hu => hpos u (hA hu)) fun v _ hvR K hKA => hK v hvR K (hKA.trans inter_subset_right)
    refine ⟨p, hp, hp0, hpA, fun v hv => ?_⟩
    by_cases hvR : v ∈ R
    · rw [hrowR A v hv hvR]
      linarith [hp1 v hv hvR]
    rw [hrow A v hv hvR]
    refine hp2 v hv hvR (α v) (β v) (hβ v hvR) _ (fun u hu => ?_) (fun u hu => ?_)
      ((hocc v hvR).mono fun u hu => (mem_filter.1 hu).2)
    · obtain ⟨huA, hu⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨huA, (hT v hvR u hu).1⟩
    · exact (hT v hvR u (mem_filter.1 hu).2).2) A₀ subset_rfl x a ha.le hpos
    (fun u hu => le_antisymm (not_lt.1 fun h => hu (mem_filter.2 ⟨mem_univ u, h⟩)) (h0 u))
    fun v hv => by
      by_cases hvR : v ∈ R
      · rw [hrowR A₀ v hv hvR, div_mul_cancel₀ _ (hpos v hv).ne']
        have h1 : ∑ u ∈ closedNbhd G A₀ v, x u ≤ ∑ u ∈ insert v (G.neighborFinset v), x u := by
          refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => h0 u
          simpa using (mem_filter.1 hu).2
        rw [sum_insert (by simp)] at h1
        linarith [hR v hvR]
      rw [hrow A₀ v hv hvR]
      refine le_trans ?_ (hN v hvR)
      have h1 : ∑ u ∈ A₀.filter (· ∈ T v), x u ≤ ∑ u ∈ T v, x u :=
        sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.1 hu).2) fun u _ _ => h0 u
      have h2 : ∑ u ∈ A₀.filter (G.Adj v) \ A₀.filter (· ∈ T v), x u ≤
          ∑ u ∈ univ.filter (G.Adj v) \ T v, x u := by
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => h0 u
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
        tauto
      have h3 := mul_le_mul_of_nonneg_left h1 (hβ v hvR)
      linarith
  refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr hy
  rw [hxy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

variable [DecidableEq V]

/-- The occupancy condition for `v` in `G[Z]` with the set `T` of neighbours outside `R`:
`LocalOccupancy G T α β` and `(α + β #T + #(N(v) \ T)) δ ≤ a` for some such `T`, some `α` and some
`β ≥ 0`. -/
def OccMixedRestorable (δ a : ℚ) (G : SimpleGraph V) (R Z : Finset V) (v : V) : Prop :=
  ∃ α β : ℚ, 0 ≤ β ∧ ∃ T ⊆ Z.filter (G.Adj v), (∀ u ∈ T, u ∉ R) ∧ LocalOccupancy G T α β ∧
    (α + β * T.card + (Z.filter (G.Adj v) \ T).card) * δ ≤ a

lemma MixedRestorable.occMixedRestorable {δ a : ℚ} {G : SimpleGraph V} {R Z : Finset V} {v : V}
    (h : MixedRestorable δ a G R Z v) : OccMixedRestorable δ a G R Z v := by
  obtain ⟨s, hs, T, hT, hTR, hTi, hd⟩ := h
  exact ⟨_, _, by positivity, T, hT, hTR, localOccupancy_of_indep hs hTi, hd⟩

lemma OccMixedRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {R Z W : Finset V} {v : V}
    (hδ : 0 ≤ δ) (hZW : Z ⊆ W) (h : OccMixedRestorable δ a G R W v) :
    OccMixedRestorable δ a G R Z v := by
  obtain ⟨α, β, hβ, T, hT, hTR, hocc, hd⟩ := h
  refine ⟨α, β, hβ, T ∩ Z, fun u hu => ?_, fun u hu => hTR u (mem_inter.1 hu).1,
    hocc.mono inter_subset_left, le_trans ?_ hd⟩
  · obtain ⟨huT, huZ⟩ := mem_inter.1 hu
    exact mem_filter.2 ⟨huZ, (mem_filter.1 (hT huT)).2⟩
  · have h1 : ((T ∩ Z).card : ℚ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_left
    have h2 : ((Z.filter (G.Adj v) \ (T ∩ Z)).card : ℚ) ≤ (W.filter (G.Adj v) \ T).card := by
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_sdiff, mem_filter, mem_inter] at hu ⊢
      exact ⟨⟨hZW hu.1.1, hu.1.2⟩, fun h => hu.2 ⟨h, hu.1.1⟩⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hβ
    exact mul_le_mul_of_nonneg_right (by linarith) hδ

/-- **Every vertex satisfies its own condition.** If the vertices of `Y` in `R` satisfy the local
Reed condition and the others satisfy the occupancy condition with `T` outside `R`, then `G[Y]` is
`(δ, a)`-clique-tight. -/
theorem ApproxCliqueTight.of_occMixedRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {R Y : Finset V} (hR : ∀ v ∈ Y, v ∈ R → ReedRestorable δ a G Y v)
    (h : ∀ v ∈ Y, v ∉ R → OccMixedRestorable δ a G R Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 h2
  have hY : ∀ v : ↥(Y : Set V), v.1 ∈ Y := fun v => mem_coe.1 v.2
  have hcard : 0 ≤ δ → ∀ (B : Finset ↥(Y : Set V)) (C : Finset V), (∀ u ∈ B, u.1 ∈ C) →
      ∑ u ∈ B, x u ≤ C.card * δ := by
    intro hδ B C hBC
    have h2 : B.card ≤ C.card := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
      exact hBC u hu
    have h3 : ∑ u ∈ B, x u ≤ B.card * δ := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun u _ => h1 u
    exact h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hδ)
  choose! t ht hQ using hR
  choose! α β hβ T hT hTR hocc hd using h
  have hm : ∀ v : ↥(Y : Set V), v ∈ (univ.filter fun u : ↥(Y : Set V) => u.1 ∈ R) ↔ v.1 ∈ R :=
    fun v => by simp
  have hm' : ∀ v : ↥(Y : Set V), v ∉ (univ.filter fun u : ↥(Y : Set V) => u.1 ∈ R) → v.1 ∉ R :=
    fun v hv h => hv ((hm v).2 h)
  refine div_mem_stab_of_occMixed_sum_le (b := fun v => t v.1) ha h0 (univ.filter fun u => u.1 ∈ R)
    (fun v hv K _ hvK hK => ?_) (fun v hv => ?_)
    (fun v => univ.filter fun u => u.1 ∈ T v.1) (fun v => α v.1) (fun v => β v.1)
    (fun v hv => hβ _ (hY v) (hm' v hv)) (fun v hv u hu => ?_)
    (fun v hv => (hocc _ (hY v) (hm' v hv)).induce fun u hu => (mem_filter.1 hu).2) fun v hv => ?_
  · refine le_trans (le_min (h2 K hK) ?_)
      (ht v.1 (hY v) ((hm v).1 hv) (K.map (Function.Embedding.subtype _)) ?_ ?_ ?_)
    · rw [card_map, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun u _ => h1 u
    · intro u hu
      obtain ⟨u, -, rfl⟩ := mem_map.1 hu
      exact hY u
    · intro p hp q hq hne
      obtain ⟨u, hu, rfl⟩ := mem_map.1 (mem_coe.1 hp)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 (mem_coe.1 hq)
      exact hK (mem_coe.2 hu) (mem_coe.2 hw) fun e => hne (e ▸ rfl)
    · exact mem_map.2 ⟨v, hvK, rfl⟩
  · obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := hQ v.1 (hY v) ((hm v).1 hv)
    exact (sum_neighbor_le_of_clique (hY v) hQY hQ hvQ h0 h1 h2).trans hd
  · have hu := (mem_filter.1 hu).2
    exact ⟨(mem_filter.1 (hT _ (hY v) (hm' v hv) hu)).2,
      fun h => hTR _ (hY v) (hm' v hv) _ hu ((hm u).1 h)⟩
  · have hδ : 0 ≤ δ := (h0 v).trans (h1 v)
    have e4 := mul_le_mul_of_nonneg_left (h1 v) (hocc _ (hY v) (hm' v hv)).nonneg
    refine le_trans ((add_le_add (add_le_add e4 (mul_le_mul_of_nonneg_left
      (hcard hδ _ (T v.1) fun u hu => (mem_filter.1 hu).2) (hβ _ (hY v) (hm' v hv))))
      (hcard hδ _ (Y.filter (G.Adj v.1) \ T v.1) fun u hu => ?_)).trans_eq ?_)
      (hd _ (hY v) (hm' v hv))
    · simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨⟨hY u, hu.1⟩, hu.2⟩
    · ring

/-- The vertices of `G[Z]` outside `R` that fail the occupancy condition with `T` outside `R`. -/
noncomputable def occMixedExcess (δ a : ℚ) (G : SimpleGraph V) (R Z : Finset V) : Finset V :=
  (Z \ R).filter fun v => ¬ OccMixedRestorable δ a G R Z v

lemma occMixedExcess_empty {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    occMixedExcess δ a G ∅ Z = occupancyExcess δ a G Z := by
  simp [occMixedExcess, occupancyExcess, OccMixedRestorable, OccupancyRestorable]

lemma occMixedExcess_subset {δ a : ℚ} {G : SimpleGraph V} {R Z : Finset V} :
    occMixedExcess δ a G R Z ⊆ mixedExcess δ a G R Z := fun v hv => by
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨hvZ, fun h => hv h.occMixedRestorable⟩

lemma occMixedExcess_sdiff_subset {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    occMixedExcess δ a G (Z \ localExcess δ a G Z) Z ⊆ localExcess δ a G Z := fun v hv => by
  obtain ⟨hvZ, hv⟩ := mem_sdiff.1 (mem_filter.1 hv).1
  exact by_contra fun h => hv (mem_sdiff.2 ⟨hvZ, h⟩)

/-- If all vertices of `R` satisfy the local Reed condition in `G[Z]`, then deleting
`occMixedExcess R` makes `G[Z]` clique-tight up to the factor `a`. -/
theorem approxCliqueTight_sdiff_occMixedExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) {R Z : Finset V} (hR : R ⊆ Z \ localExcess δ a G Z) :
    ApproxCliqueTight δ a (G.induce ((Z \ occMixedExcess δ a G R Z : Finset V) : Set V)) :=
  .of_occMixedRestorable (R := R) ha
    (fun v hv hvR => by
      obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 (hR hvR)
      exact ReedRestorable.mono hδ sdiff_subset hv
        (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩)))
    fun v hv hvR => by
      obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
      exact OccMixedRestorable.mono hδ sdiff_subset
        (not_not.1 fun hc => hv' (mem_filter.2 ⟨mem_sdiff.2 ⟨hvZ, hvR⟩, hc⟩))

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only weightings with much weight on the mixed failing sites matter.** Let `ε_K / √K → 0`, `a_K
→ 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every
final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites of total at
least `ε_K m` such that, for every set `R` of live sites satisfying the local Reed condition, more
than an `η_K`-fraction of the weight lies on the sites outside `R` that fail the occupancy condition
with `T` outside `R`. Then some set `X` of live sites carries at most `η_K` of the weight, and the
graph without `X` is `(b (2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤
1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_occMixed {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        (∀ R ⊆ P.live \ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live,
          η K * ∑ v ∈ P.live, w v <
            ∑ v ∈ occMixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R P.live, w v) →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_weighted hε ha hη hlim halim hηlim (h.mono fun K hK A hA => ?_)
  have hδ : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    · have h1 : (1 : ℚ) / K ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hK)]
        exact_mod_cast hK
      exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB
  by_cases hR : ∀ R ⊆ P.live \ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live,
      η K * ∑ v ∈ P.live, w v <
        ∑ v ∈ occMixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R P.live, w v
  · exact hM C hC hcard P hP w hw0 hw1 hwB hR
  · push Not at hR
    obtain ⟨R, hR, hle⟩ := hR
    exact ⟨_, (filter_subset _ _).trans sdiff_subset, hle,
      approxCliqueTight_sdiff_occMixedExcess hδ (ha K) hR⟩

end ErdosSwarm.Erdos530Marginal
