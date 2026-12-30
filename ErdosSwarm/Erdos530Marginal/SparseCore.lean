import ErdosSwarm.Erdos530Marginal.LocalReedCore
import ErdosSwarm.Erdos530Marginal.RandomDeletion

/-!
# Erdős #530 P9fq: sites with an almost independent neighbourhood

Reed's bound handles a site in small cliques when it has fewer than about `K` neighbours. If all but
a few neighbours form an independent set, a uniformly random independent set does better for large
`K`: `(1/4 - o(1)) K log₂ K` neighbours are allowed.

* `card_indep_le`: the local count. Let `T` be an independent set of neighbours of `v`, let `E` be
  the other neighbours, and let `s ≥ 1`. A uniformly random independent set `S` satisfies
  `(2 ^ s + 1) P(v ∈ S) + (2 / s) E|S ∩ T| + E|S ∩ E| ≥ 1`.
* `exists_smul_stab_of_cover`: a general greedy covering step. If in every subset some point of
  the stable-set polytope satisfies given local rows with value at least `1`, then every weight whose
  rows are at most `t` is `t` times a point of the polytope.
* `div_mem_stab_of_sparse_sum_le`: the two combined, with `T` and `s` depending on `v`.
* `ApproxCliqueTight.of_sparseRestorable`: if every vertex of `G[Y]` has such `T` and `s` with
  `(2 ^ s + 1 + 2 #T / s + #E) δ ≤ a`, then `G[Y]` is `(δ, a)`-clique-tight.
* `limsup_le_of_deletion_sparse`: the weighted deletion hypothesis is needed only for weightings
  that put more than an `η_K`-fraction on the sites failing this condition, and also more than an
  `η_K`-fraction on the sites failing the local Reed condition.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

lemma two_mul_sum_card_powerset (F : Finset V) :
    2 * ∑ U ∈ F.powerset, U.card = F.card * 2 ^ F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha]
    have h : ∑ U ∈ F.powerset, (insert a U).card = ∑ U ∈ F.powerset, U.card + 2 ^ F.card := by
      rw [← card_powerset, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun U hU =>
        card_insert_of_notMem fun h => ha (mem_powerset.1 hU h)
    rw [h, pow_succ]
    linarith

lemma two_pow_le_add (k : ℕ) {s : ℕ} (hs : 0 < s) :
    (2 : ℚ) ^ k ≤ 2 ^ s + 2 / s * (k * 2 ^ k / 2) := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have e : (2 : ℚ) / s * (k * 2 ^ k / 2) = k / s * 2 ^ k := by ring
  rw [e]
  rcases le_total k s with h | h
  · have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h
    have : (0 : ℚ) ≤ k / s * 2 ^ k := by positivity
    linarith
  · have h1 : (1 : ℚ) ≤ k / s := (one_le_div hs').2 (by exact_mod_cast h)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ 2 ^ k)
    have : (0 : ℚ) < 2 ^ s := by positivity
    linarith

/-- The independent subsets of `A`. -/
noncomputable def indepSets (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) :=
  A.powerset.filter fun S => G.IsIndepSet (S : Set V)

lemma mem_indepSets {G : SimpleGraph V} {A S : Finset V} :
    S ∈ indepSets G A ↔ S ⊆ A ∧ ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
  simp only [indepSets, mem_filter, mem_powerset]
  refine and_congr_right fun _ => ⟨fun h u hu w hw hadj => h hu hw hadj.ne hadj, ?_⟩
  exact fun h u hu w hw _ => h u hu w hw

/-- The independent `S ⊆ A` that avoid `E` and have the part `J` outside `T ∪ {v}`: either
`S = J ∪ {v}`, or `S = J ∪ U` for a set `U` of vertices of `T` without neighbours in `J`. -/
lemma filter_sdiff_eq {G : SimpleGraph V} {A T E J : Finset V} {v : V} (hv : v ∈ A) (hTA : T ⊆ A)
    (hTi : ∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) (hTv : ∀ u ∈ T, G.Adj v u)
    (hEv : ∀ u ∈ E, G.Adj v u ∧ u ∉ T) (hJA : J ⊆ A) (hJi : ∀ u ∈ J, ∀ w ∈ J, ¬ G.Adj u w)
    (hvJ : v ∉ J) (hJT : ∀ u ∈ J, u ∉ T) (hJv : ∀ u ∈ J, ¬ G.Adj v u) :
    ((indepSets G A).filter fun S => S ∩ E = ∅).filter (fun S => S \ insert v T = J) =
      insert (insert v J)
        ((T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w).powerset.image (J ∪ ·)) := by
  have hFT : (T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w) ⊆ T := filter_subset _ _
  ext S
  simp only [mem_filter, mem_insert, mem_image, mem_powerset, mem_indepSets]
  constructor
  · rintro ⟨⟨⟨hSA, hSi⟩, hSE⟩, hSJ⟩
    by_cases hvS : v ∈ S
    · left
      ext u
      have hu : u ∈ J ↔ u ∈ S ∧ u ∉ insert v T := by rw [← hSJ]; exact mem_sdiff
      rw [mem_insert, hu, mem_insert]
      constructor
      · intro h
        by_cases huv : u = v
        · exact .inl huv
        · exact .inr ⟨h, not_or.2 ⟨huv, fun hT => hSi v hvS u h (hTv u hT)⟩⟩
      · rintro (rfl | h)
        exacts [hvS, h.1]
    · right
      refine ⟨S ∩ T, fun u hu => ?_, ?_⟩
      · obtain ⟨huS, huT⟩ := mem_inter.1 hu
        refine mem_filter.2 ⟨huT, fun w hw => hSi u huS w ?_⟩
        rw [← hSJ] at hw
        exact (mem_sdiff.1 hw).1
      · ext u
        have hu : u ∈ J ↔ u ∈ S ∧ u ∉ insert v T := by rw [← hSJ]; exact mem_sdiff
        rw [mem_union, hu, mem_inter, mem_insert]
        have : u ∈ S → u ≠ v := fun h e => hvS (e ▸ h)
        tauto
  · rintro (rfl | ⟨U, hU, rfl⟩)
    · refine ⟨⟨⟨insert_subset hv hJA, ?_⟩, ?_⟩, ?_⟩
      · intro u hu w hw
        rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hw with rfl | hw'
        · exact G.irrefl
        · exact hJv w hw'
        · exact fun h => hJv u hu' h.symm
        · exact hJi u hu' w hw'
      · refine eq_empty_of_forall_notMem fun u hu => ?_
        obtain ⟨hu, huE⟩ := mem_inter.1 hu
        rcases mem_insert.1 hu with rfl | hu
        · exact G.irrefl (hEv _ huE).1
        · exact hJv u hu (hEv u huE).1
      · ext u
        simp only [mem_sdiff, mem_insert]
        have h1 : u ∈ J → u ≠ v := fun h e => hvJ (e ▸ h)
        have h2 := hJT u
        tauto
    · refine ⟨⟨⟨union_subset hJA fun u hu =>
        hTA (hFT (hU hu)), ?_⟩, ?_⟩, ?_⟩
      · intro u hu w hw
        rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hw with hw | hw
        · exact hJi u hu w hw
        · exact fun h => (mem_filter.1 (hU hw)).2 u hu h.symm
        · exact (mem_filter.1 (hU hu)).2 w hw
        · exact hTi u (hFT (hU hu)) w (hFT (hU hw))
      · refine eq_empty_of_forall_notMem fun u hu => ?_
        obtain ⟨hu, huE⟩ := mem_inter.1 hu
        rcases mem_union.1 hu with hu | hu
        · exact hJv u hu (hEv u huE).1
        · exact (hEv u huE).2 (hFT (hU hu))
      · ext u
        simp only [mem_sdiff, mem_insert, mem_union]
        have h1 : u ∈ J → u ≠ v := fun h e => hvJ (e ▸ h)
        have h2 := hJT u
        have h3 : u ∈ U → u ∈ T := fun h => hFT (hU h)
        tauto

/-- **The local count.** Let `T` be an independent set of neighbours of `v` in `A`, and `s ≥ 1`. Over
all independent `S ⊆ A`, the sum of `(2 ^ s + 1) [v ∈ S] + (2 / s) #(S ∩ T) + #(S ∩ (N(v) \ T))` is at
least the number of these sets. -/
theorem card_indep_le {G : SimpleGraph V} {A T : Finset V} {v : V} {s : ℕ} (hs : 0 < s)
    (hv : v ∈ A) (hT : T ⊆ A.filter (G.Adj v)) (hTi : ∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) :
    ((indepSets G A).card : ℚ) ≤ ∑ S ∈ indepSets G A, (((2 : ℚ) ^ s + 1) * (if v ∈ S then 1 else 0) +
      (2 : ℚ) / s * (S ∩ T).card + (S ∩ (A.filter (G.Adj v) \ T)).card) := by
  set E := A.filter (G.Adj v) \ T with hE
  let g : Finset V → ℚ := fun S => ((2 : ℚ) ^ s + 1) * (if v ∈ S then 1 else 0) +
      (2 : ℚ) / s * (S ∩ T).card + (S ∩ E).card
  have hg : ∀ S, 0 ≤ g S := fun S => by
    simp only [g]
    split_ifs <;> positivity
  change _ ≤ ∑ S ∈ indepSets G A, g S
  have hvT : v ∉ T := fun h => G.irrefl (mem_filter.1 (hT h)).2
  rw [← sum_filter_add_sum_filter_not _ (fun S => S ∩ E = ∅),
    ← card_filter_add_card_filter_not (fun S => S ∩ E = ∅), Nat.cast_add]
  refine add_le_add ?_ ?_
  swap
  · -- a set that meets `E` pays for itself
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun S hS => ?_
    have h1 : 1 ≤ (S ∩ E).card := card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 hS).2)
    have h2 : (1 : ℚ) ≤ (S ∩ E).card := by exact_mod_cast h1
    have h3 : (0 : ℚ) ≤ (2 ^ s + 1) * (if v ∈ S then 1 else 0) + 2 / s * (S ∩ T).card := by
      split_ifs <;> positivity
    simp only [g, Nat.cast_one]
    linarith
  -- the others are grouped by their part outside `T ∪ {v}`
  let I := (indepSets G A).filter fun S => S ∩ E = ∅
  let f : Finset V → Finset V := fun S => S \ insert v T
  change (I.card : ℚ) ≤ ∑ S ∈ I, g S
  have hmaps : ∀ S ∈ I, f S ∈ I.image f := fun S hS => mem_image_of_mem f hS
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun J hJ => ?_
  obtain ⟨S₀, hS₀, rfl⟩ := mem_image.1 hJ
  set J := f S₀ with hJdef
  obtain ⟨hS₀i, hS₀E⟩ := mem_filter.1 hS₀
  obtain ⟨hS₀A, hS₀i⟩ := mem_indepSets.1 hS₀i
  have hJS : J ⊆ S₀ := sdiff_subset
  have hvJ : v ∉ J := fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)
  have hJT : ∀ u ∈ J, u ∉ T := fun u h hu => (mem_sdiff.1 h).2 (mem_insert_of_mem hu)
  have hJv : ∀ u ∈ J, ¬ G.Adj v u := fun u h hadj => by
    have : u ∈ S₀ ∩ E := mem_inter.2 ⟨hJS h, mem_sdiff.2 ⟨mem_filter.2 ⟨hS₀A (hJS h), hadj⟩,
      hJT u h⟩⟩
    rw [hS₀E] at this
    exact notMem_empty u this
  have hTv : ∀ u ∈ T, G.Adj v u := fun u hu => (mem_filter.1 (hT hu)).2
  have hEv : ∀ u ∈ E, G.Adj v u ∧ u ∉ T := fun u hu =>
    ⟨(mem_filter.1 (mem_sdiff.1 hu).1).2, (mem_sdiff.1 hu).2⟩
  let F := T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w
  have hFT : F ⊆ T := filter_subset _ _
  have hfib : I.filter (fun S => f S = J) = insert (insert v J) (F.powerset.image (J ∪ ·)) :=
    filter_sdiff_eq hv (fun u hu => (mem_filter.1 (hT hu)).1) hTi hTv hEv (hJS.trans hS₀A)
      (fun u hu w hw => hS₀i u (hJS hu) w (hJS hw)) hvJ hJT hJv
  have hinj : Set.InjOn (J ∪ ·) (F.powerset : Set (Finset V)) := by
    intro U hU U' hU' h
    have hd : ∀ W ∈ F.powerset, (J ∪ W) ∩ T = W := fun W hW => by
      ext u
      rw [mem_inter, mem_union]
      have h2 := hJT u
      have h3 : u ∈ W → u ∈ T := fun h => hFT (mem_powerset.1 hW h)
      tauto
    rw [← hd U hU, ← hd U' hU']
    exact congrArg (· ∩ T) h
  have hnot : insert v J ∉ F.powerset.image (J ∪ ·) := by
    intro h
    obtain ⟨U, hU, h⟩ := mem_image.1 h
    have : v ∈ J ∪ U := h ▸ mem_insert_self v J
    rcases mem_union.1 this with h | h
    · exact hvJ h
    · exact hvT (hFT (mem_powerset.1 hU h))
  rw [hfib, card_insert_of_notMem hnot, card_image_of_injOn hinj, card_powerset,
    sum_insert hnot, sum_image hinj]
  have h1 : (2 : ℚ) ^ s + 1 ≤ g (insert v J) := by
    simp only [g, mem_insert_self, if_true, mul_one]
    have : (0 : ℚ) ≤ 2 / s * ((insert v J) ∩ T).card + ((insert v J) ∩ E).card := by positivity
    linarith
  have h2 : (2 : ℚ) / s * (F.card * 2 ^ F.card / 2) ≤ ∑ U ∈ F.powerset, g (J ∪ U) := by
    have e : (F.card * 2 ^ F.card / 2 : ℚ) = ∑ U ∈ F.powerset, (U.card : ℚ) := by
      have := two_mul_sum_card_powerset F
      have : (2 : ℚ) * ∑ U ∈ F.powerset, (U.card : ℚ) = F.card * 2 ^ F.card := by
        exact_mod_cast this
      linarith
    rw [e, mul_sum]
    refine sum_le_sum fun U hU => ?_
    have h3 : (U.card : ℚ) ≤ ((J ∪ U) ∩ T).card := by
      exact_mod_cast card_le_card (subset_inter subset_union_right
        ((mem_powerset.1 hU).trans hFT))
    have h4 : (2 : ℚ) / s * U.card ≤ 2 / s * ((J ∪ U) ∩ T).card :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (0 : ℚ) ≤ (2 ^ s + 1) * (if v ∈ J ∪ U then 1 else 0) + ((J ∪ U) ∩ E).card := by
      split_ifs <;> positivity
    simp only [g]
    linarith
  have h3 := two_pow_le_add F.card hs
  push_cast
  linarith

/-- **A uniformly random independent subset of `A`.** Its marginals `p` form a point of the
stable-set polytope that satisfies the averaged form of `card_indep_le` at every `v ∈ A`. -/
theorem exists_stab_point_sparse {G : SimpleGraph V} (A : Finset V) :
    ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      ∀ v ∈ A, ∀ s : ℕ, 0 < s → ∀ T ⊆ A.filter (G.Adj v), (∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) →
        1 ≤ (2 ^ s + 1) * p v + 2 / s * ∑ u ∈ T, p u + ∑ u ∈ A.filter (G.Adj v) \ T, p u := by
  let I := indepSets G A
  have hI : (0 : ℚ) < I.card := by
    exact_mod_cast card_pos.2 ⟨∅, mem_indepSets.2 ⟨empty_subset _, by simp⟩⟩
  let q : V → ℚ := fun u => ∑ S ∈ I, if u ∈ S then 1 else 0
  have hq0 : ∀ u, 0 ≤ q u := fun u => sum_nonneg fun S _ => by split_ifs <;> norm_num
  have hsum : ∀ B : Finset V, ∑ u ∈ B, q u = ∑ S ∈ I, ((S ∩ B).card : ℚ) := fun B => by
    simp only [q]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]
  refine ⟨fun u => q u / I.card, ?_, fun u => div_nonneg (hq0 u) hI.le, fun u hu => ?_, ?_⟩
  · have := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
      (t := I) (w := fun _ => 1 / (I.card : ℚ)) (z := fun S => (S : Set V).indicator (1 : V → ℚ))
      (fun S _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hI.ne')
      fun S hS => subset_convexHull ℚ _ ⟨_, (mem_filter.1 hS).2, rfl⟩
    refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr this
    simp only [q, sum_div, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      mem_coe, Pi.one_apply]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  · have : q u = 0 := sum_eq_zero fun S hS => if_neg fun h => hu ((mem_indepSets.1 hS).1 h)
    simp only [this, zero_div]
  · intro v hv s hs T hT hTi
    have h := card_indep_le hs hv hT hTi
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hsum, ← hsum] at h
    have e : (2 ^ s + 1) * (q v / I.card) + 2 / s * ∑ u ∈ T, q u / I.card +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / I.card = ((2 ^ s + 1) * q v + 2 / s * ∑ u ∈ T, q u +
          ∑ u ∈ A.filter (G.Adj v) \ T, q u) / I.card := by
      rw [← sum_div, ← sum_div]
      ring
    change 1 ≤ (2 ^ s + 1) * (q v / I.card) + 2 / s * ∑ u ∈ T, q u / I.card +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / I.card
    rw [e, one_le_div hI]
    exact h

/-- **Greedy covering.** Let `c ≥ 0`. Suppose that for every `A ⊆ U` some point `p ≥ 0` of the
stable-set polytope, zero outside `A`, satisfies `∑ u ∈ A, c v u * p u ≥ 1` for every `v ∈ A`. Then
every weight `r`, positive on `A ⊆ U` and zero elsewhere, with `∑ u ∈ A, c v u * r u ≤ t` for all
`v ∈ A`, is `t` times a point of the polytope. -/
theorem exists_smul_stab_of_cover {G : SimpleGraph V} {c : V → V → ℚ} (hc : ∀ v u, 0 ≤ c v u)
    {U : Finset V} (hcov : ∀ A ⊆ U, ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      ∀ v ∈ A, 1 ≤ ∑ u ∈ A, c v u * p u) (A : Finset V) :
    A ⊆ U → ∀ (r : V → ℚ) (t : ℚ), 0 ≤ t → (∀ u ∈ A, 0 < r u) → (∀ u ∉ A, r u = 0) →
      (∀ v ∈ A, ∑ u ∈ A, c v u * r u ≤ t) → ∃ y ∈ stab G, r = t • y := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hAU r t ht hr hr0 hs
    rcases A.eq_empty_or_nonempty with rfl | ⟨v₁, hv₁⟩
    · refine ⟨0, subset_convexHull ℚ _ ⟨∅, by simp [IsIndepSet], funext fun _ => by simp⟩,
        funext fun u => ?_⟩
      simp [hr0 u (notMem_empty u)]
    obtain ⟨p, hp, hp0, hpA, hp1⟩ := hcov A hAU
    have hne : (A.filter fun u => 0 < p u).Nonempty := by
      by_contra hn
      have h0 : ∀ u ∈ A, p u = 0 := fun u hu => le_antisymm
        (not_lt.1 fun h => hn ⟨u, mem_filter.2 ⟨hu, h⟩⟩) (hp0 u)
      have := hp1 v₁ hv₁
      rw [sum_eq_zero fun u hu => by rw [h0 u hu, mul_zero]] at this
      norm_num at this
    -- use `p` until the first vertex is covered
    obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image _ (fun u => r u / p u) hne
    obtain ⟨hv₀A, hpv₀⟩ := mem_filter.1 hv₀
    set τ := r v₀ / p v₀ with hτ
    have hτ0 : 0 < τ := div_pos (hr v₀ hv₀A) hpv₀
    let r' : V → ℚ := fun u => r u - τ * p u
    have hr'0 : ∀ u, 0 ≤ r' u := fun u => by
      by_cases hu : u ∈ A
      · rcases (hp0 u).eq_or_lt with h | h
        · simp only [r', ← h, mul_zero, sub_zero]
          exact (hr u hu).le
        · exact sub_nonneg.2 ((le_div_iff₀ h).1 (hmin u (mem_filter.2 ⟨hu, h⟩)))
      · simp [r', hr0 u hu, hpA u hu]
    have hr'v : r' v₀ = 0 := by simp only [r', hτ, div_mul_cancel₀ _ hpv₀.ne', sub_self]
    have hs' : ∀ v ∈ A, ∑ u ∈ A, c v u * r' u ≤ t - τ := by
      intro v hv
      have h1 := hs v hv
      have h2 := mul_le_mul_of_nonneg_left (hp1 v hv) hτ0.le
      have e : ∑ u ∈ A, c v u * r' u = ∑ u ∈ A, c v u * r u - τ * ∑ u ∈ A, c v u * p u := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by simp only [r']; ring
      rw [e]
      linarith
    have ht' : 0 ≤ t - τ :=
      (sum_nonneg fun u _ => mul_nonneg (hc v₀ u) (hr'0 u)).trans (hs' v₀ hv₀A)
    let A' := A.filter fun u => 0 < r' u
    have hA' : A' ⊆ A := filter_subset _ _
    have hr'A : ∀ u ∉ A', r' u = 0 := fun u hu => by
      by_cases huA : u ∈ A
      · exact le_antisymm (not_lt.1 fun h => hu (mem_filter.2 ⟨huA, h⟩)) (hr'0 u)
      · simp [r', hr0 u huA, hpA u huA]
    obtain ⟨y, hy, hry⟩ := ih A' (filter_ssubset.2 ⟨v₀, hv₀A, by simp [hr'v]⟩) (hA'.trans hAU)
      r' (t - τ) ht' (fun u hu => (mem_filter.1 hu).2) hr'A fun v hv =>
        (sum_le_sum_of_subset_of_nonneg hA' fun u _ _ => mul_nonneg (hc v u) (hr'0 u)).trans
          (hs' v (hA' hv))
    have ht0 : 0 < t := by linarith
    refine ⟨(τ / t) • p + ((t - τ) / t) • y, convex_convexHull ℚ _ hp hy (div_nonneg hτ0.le ht)
      (div_nonneg ht' ht) (by field_simp; ring), funext fun u => ?_⟩
    have := congrFun hry u
    simp only [r', Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    linarith

/-- **Almost independent neighbourhoods.** Let `x ≥ 0`. For every `v` let `T v` be an independent set
of neighbours of `v` and `s v ≥ 1`. If
`(2 ^ s + 1) x(v) + (2 / s) x(T v) + x(N(v) \ T v) ≤ a` for every `v`, then `x / a` lies in the
stable-set polytope. -/
theorem div_mem_stab_of_sparse_sum_le [Fintype V] {G : SimpleGraph V} {x : V → ℚ} {a : ℚ}
    (ha : 0 < a) (h0 : ∀ u, 0 ≤ x u) (T : V → Finset V) (s : V → ℕ) (hs : ∀ v, 0 < s v)
    (hT : ∀ v, ∀ u ∈ T v, G.Adj v u) (hTi : ∀ v, ∀ u ∈ T v, ∀ w ∈ T v, ¬ G.Adj u w)
    (hN : ∀ v, (2 ^ s v + 1) * x v + 2 / s v * ∑ u ∈ T v, x u +
      ∑ u ∈ univ.filter (G.Adj v) \ T v, x u ≤ a) :
    (fun u => x u / a) ∈ stab G := by
  let c : V → V → ℚ := fun v u => (if u = v then (2 : ℚ) ^ s v + 1 else 0) +
    (if u ∈ T v then (2 : ℚ) / s v else 0) + if G.Adj v u ∧ u ∉ T v then 1 else 0
  have hc : ∀ v u, 0 ≤ c v u := fun v u => by
    simp only [c]
    split_ifs <;> positivity
  have hrow : ∀ (A : Finset V) (v : V), v ∈ A → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      (2 ^ s v + 1) * r v + 2 / s v * ∑ u ∈ A.filter (· ∈ T v), r u +
        ∑ u ∈ A.filter (G.Adj v) \ A.filter (· ∈ T v), r u := by
    intro A v hv r
    have e : A.filter (G.Adj v) \ A.filter (· ∈ T v) = A.filter fun u => G.Adj v u ∧ u ∉ T v := by
      ext u
      simp only [mem_sdiff, mem_filter]
      tauto
    simp only [c, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
    rw [sum_ite_eq' A v, if_pos hv, ← sum_filter, ← sum_filter, ← mul_sum, e]
  let A := univ.filter fun u => 0 < x u
  obtain ⟨y, hy, hxy⟩ := exists_smul_stab_of_cover (G := G) hc (U := univ) (fun A _ => by
    obtain ⟨p, hp, hp0, hpA, hp1⟩ := exists_stab_point_sparse (G := G) A
    refine ⟨p, hp, hp0, hpA, fun v hv => ?_⟩
    rw [hrow A v hv]
    refine hp1 v hv (s v) (hs v) _ (fun u hu => ?_) fun u hu w hw => ?_
    · obtain ⟨huA, hu⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨huA, hT v u hu⟩
    · exact hTi v u (mem_filter.1 hu).2 w (mem_filter.1 hw).2) A (subset_univ _) x a ha.le
    (fun u hu => (mem_filter.1 hu).2)
    (fun u hu => le_antisymm (not_lt.1 fun h => hu (mem_filter.2 ⟨mem_univ u, h⟩)) (h0 u))
    fun v hv => by
      rw [hrow A v hv]
      refine le_trans ?_ (hN v)
      have h1 : ∑ u ∈ A.filter (· ∈ T v), x u ≤ ∑ u ∈ T v, x u :=
        sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.1 hu).2) fun u _ _ => h0 u
      have h2 : ∑ u ∈ A.filter (G.Adj v) \ A.filter (· ∈ T v), x u ≤
          ∑ u ∈ univ.filter (G.Adj v) \ T v, x u := by
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => h0 u
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
        tauto
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 / s v)
      linarith
  refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr hy
  rw [hxy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

variable [DecidableEq V]

/-- Some `s ≥ 1` and some independent set `T` of neighbours of `v` in `G[Z]` satisfy
`(2 ^ s + 1 + 2 #T / s + #(N(v) \ T)) δ ≤ a`. -/
def SparseRestorable (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ T ⊆ Z.filter (G.Adj v), (∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) ∧
    (2 ^ s + 1 + 2 / s * T.card + (Z.filter (G.Adj v) \ T).card) * δ ≤ a

lemma SparseRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {Z W : Finset V} {v : V} (hδ : 0 ≤ δ)
    (hZW : Z ⊆ W) (h : SparseRestorable δ a G W v) : SparseRestorable δ a G Z v := by
  obtain ⟨s, hs, T, hT, hTi, hd⟩ := h
  refine ⟨s, hs, T ∩ Z, fun u hu => ?_, fun u hu w hw =>
    hTi u (mem_inter.1 hu).1 w (mem_inter.1 hw).1, le_trans ?_ hd⟩
  · obtain ⟨huT, huZ⟩ := mem_inter.1 hu
    exact mem_filter.2 ⟨huZ, (mem_filter.1 (hT huT)).2⟩
  · have h1 : ((T ∩ Z).card : ℚ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_left
    have h2 : ((Z.filter (G.Adj v) \ (T ∩ Z)).card : ℚ) ≤ (W.filter (G.Adj v) \ T).card := by
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_sdiff, mem_filter, mem_inter] at hu ⊢
      exact ⟨⟨hZW hu.1.1, hu.1.2⟩, fun h => hu.2 ⟨h, hu.1.1⟩⟩
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 / s)
    exact mul_le_mul_of_nonneg_right (by linarith) hδ

/-- **All vertices have almost independent neighbourhoods of moderate size.** Then `G[Y]` is
`(δ, a)`-clique-tight. The clique rows are not used. -/
theorem ApproxCliqueTight.of_sparseRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} (h : ∀ v ∈ Y, SparseRestorable δ a G Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 _
  choose s hs T hT hTi hd using h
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
  refine div_mem_stab_of_sparse_sum_le ha h0
    (fun v => univ.filter fun u => u.1 ∈ T v.1 (hY v)) (fun v => s v.1 (hY v))
    (fun v => hs _ _) (fun v u hu => ?_) (fun v u hu w hw => ?_) fun v => ?_
  · exact (mem_filter.1 (hT _ _ (mem_filter.1 hu).2)).2
  · exact hTi _ _ _ (mem_filter.1 hu).2 _ (mem_filter.1 hw).2
  · have hδ : 0 ≤ δ := (h0 v).trans (h1 v)
    have e4 := mul_le_mul_of_nonneg_left (h1 v)
      (by positivity : (0 : ℚ) ≤ 2 ^ s v.1 (hY v) + 1)
    refine le_trans ((add_le_add (add_le_add e4 (mul_le_mul_of_nonneg_left
      (hcard hδ _ (T v.1 (hY v)) fun u hu => (mem_filter.1 hu).2) (by positivity)))
      (hcard hδ _ (Y.filter (G.Adj v.1) \ T v.1 (hY v)) fun u hu => ?_)).trans_eq ?_)
      (hd v.1 (hY v))
    · simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨⟨hY u, hu.1⟩, hu.2⟩
    · ring

/-- The vertices of `G[Z]` that fail the sparse condition. -/
noncomputable def sparseExcess (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ¬ SparseRestorable δ a G Z v

/-- **An independent neighbourhood must be large.** If `v` fails the sparse condition in `G[Z]` and its
neighbourhood there is independent, then `(2 ^ s + 1 + 2 #N(v) / s) δ > a` for every `s ≥ 1`. -/
lemma lt_of_mem_sparseExcess {G : SimpleGraph V} {δ a : ℚ} {Z : Finset V} {v : V}
    (h : v ∈ sparseExcess δ a G Z)
    (hi : ∀ u ∈ Z.filter (G.Adj v), ∀ w ∈ Z.filter (G.Adj v), ¬ G.Adj u w) {s : ℕ} (hs : 0 < s) :
    a < (2 ^ s + 1 + 2 / s * (Z.filter (G.Adj v)).card) * δ := by
  refine lt_of_not_ge fun hd => (mem_filter.1 h).2 ⟨s, hs, _, subset_rfl, hi, ?_⟩
  rwa [Finset.sdiff_self, card_empty, Nat.cast_zero, add_zero]

/-- Deleting the vertices that fail the sparse condition makes `G[Z]` clique-tight up to the
factor `a`. -/
theorem approxCliqueTight_sdiff_sparseExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) (Z : Finset V) :
    ApproxCliqueTight δ a (G.induce ((Z \ sparseExcess δ a G Z : Finset V) : Set V)) :=
  .of_sparseRestorable ha fun v hv => by
    obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
    exact SparseRestorable.mono hδ sdiff_subset (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩))

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only weightings with much weight on both kinds of failing sites matter.** Let `ε_K / √K → 0`,
`a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every
final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites of total at
least `ε_K m` that puts more than an `η_K`-fraction of it on the sites failing the local Reed
condition, and more than an `η_K`-fraction on the sites failing the sparse condition. Then some set
`X` of live sites carries at most `η_K` of the weight, and the graph without `X` is
`(b (2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The
hypothesis is open. -/
theorem limsup_le_of_deletion_sparse {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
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
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ sparseExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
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
  rcases lt_or_ge (η K * ∑ v ∈ P.live, w v) (∑ v ∈ localExcess
    ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v) with h1 | h1
  · rcases lt_or_ge (η K * ∑ v ∈ P.live, w v) (∑ v ∈ sparseExcess
      ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v) with h2 | h2
    · exact hM C hC hcard P hP w hw0 hw1 hwB h1 h2
    · exact ⟨_, filter_subset _ _, h2, approxCliqueTight_sdiff_sparseExcess hδ (ha K) _⟩
  · exact ⟨_, filter_subset _ _, h1, approxCliqueTight_sdiff_localExcess hδ (ha K) _⟩

end ErdosSwarm.Erdos530Marginal
