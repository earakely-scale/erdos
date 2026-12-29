import ErdosSwarm.Erdos530Marginal.HoleCore

/-!
# Erdős #530 P9fk: only leaves with many sites of large excess matter

We prove a weighted local form of the Molloy–Reed bound for the fractional chromatic number
and use it for the clique rows. In the unweighted inequality
`χ_f ≤ max_v (ω(v) + deg v + 1) / 2`, `ω(v)` is the largest size of a clique containing `v`.

* `exists_stab_point`: a random independent set of maximum size, chosen with probability
  proportional to the product of the weights of its vertices, meets each closed neighbourhood often.
* `div_mem_stab_of_local_sum_le`: let `x ≥ 0`, and let `b v` bound the weight of every clique
  containing `v`. If every `N[v]` has weight at most `2 a - b v`, then `x / a` lies in the
  stable-set polytope.
* `div_mem_stab_of_sum_le`, the case of constant `b`: let `x ≥ 0` have weight at most `b` on every
  clique and at most `2 a - b` on every closed neighbourhood. Then `x / a` lies in the stable-set
  polytope.
* `ApproxCliqueTight.of_cliqueRestorable`: if every vertex of `G[Y]` is restorable at level
  `2 a - 1`, then `G[Y]` is `(δ, a)`-clique-tight. `HoleCore.lean` restores one such vertex at a
  time and needs it to lie on no odd hole. Here all vertices are treated at once, holes or not.
* `exists_deletion_of_largeExcess` and `limsup_le_of_deletion_largeExcess`: deletions are needed
  only in sets with more than `B` vertices that are not restorable at level `2 a - 1`.

The deletion hypothesis for these sets is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- The closed neighbourhood of `v` in `G[A]`. -/
noncomputable def closedNbhd (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  A.filter fun u => u = v ∨ G.Adj v u

/-- **A random maximum independent set.** Let `x` be positive on `A` and have weight at most `b v` on
every clique in `A` that contains `v`. Some point `p` of the stable-set polytope, zero outside `A`,
satisfies `p(N[v]) + b(v) p(v) / x(v) ≥ 2` for every `v ∈ A`. -/
theorem exists_stab_point {G : SimpleGraph V} {A : Finset V} {x : V → ℚ} {b : V → ℚ}
    (hx : ∀ u ∈ A, 0 < x u)
    (hK : ∀ v ∈ A, ∀ K ⊆ A, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v) :
    ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      ∀ v ∈ A, 2 ≤ ∑ u ∈ closedNbhd G A v, p u + b v * (p v / x v) := by
  let F : Finset (Finset V) := A.powerset.filter fun S => G.IsIndepSet (S : Set V)
  obtain ⟨S₀, hS₀, hmax⟩ := F.exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsIndepSet]⟩⟩
  let M : Finset (Finset V) := F.filter fun S => S.card = S₀.card
  have hM : ∀ {S}, S ∈ M ↔ (S ⊆ A ∧ G.IsIndepSet (S : Set V)) ∧ S.card = S₀.card := by
    intro S
    simp only [M, F, mem_filter, mem_powerset]
  have hle : ∀ S ⊆ A, G.IsIndepSet (S : Set V) → S.card ≤ S₀.card := fun S h1 h2 =>
    hmax S (mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)
  have hins : ∀ {S : Finset V} {v : V}, G.IsIndepSet (S : Set V) → (∀ u ∈ S, ¬ G.Adj v u) →
      G.IsIndepSet ((insert v S : Finset V) : Set V) := by
    intro S v hS hv
    rw [coe_insert]
    rintro p (rfl | hp) q (rfl | hq) hpq hadj
    · exact hpq rfl
    · exact hv q hq hadj
    · exact hv p hp hadj.symm
    · exact hS hp hq hpq hadj
  let w : Finset V → ℚ := fun S => ∏ u ∈ S, x u
  have hw : ∀ S ∈ M, 0 < w S := fun S hS => prod_pos fun u hu => hx u ((hM.1 hS).1.1 hu)
  let Z : ℚ := ∑ S ∈ M, w S
  have hZ : 0 < Z := sum_pos hw ⟨S₀, mem_filter.2 ⟨hS₀, rfl⟩⟩
  let q : V → ℚ := fun u => ∑ S ∈ M, if u ∈ S then w S else 0
  have hq0 : ∀ u, 0 ≤ q u := fun u => sum_nonneg fun S hS => by
    split_ifs
    exacts [(hw S hS).le, le_rfl]
  refine ⟨fun u => q u / Z, ?_, fun u => div_nonneg (hq0 u) hZ.le, fun u hu => ?_, fun v hv => ?_⟩
  · have := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
      (t := M) (w := fun S => w S / Z) (z := fun S => (S : Set V).indicator (1 : V → ℚ))
      (fun S hS => div_nonneg (hw S hS).le hZ.le) (by rw [← sum_div]; exact div_self hZ.ne')
      fun S hS => subset_convexHull ℚ _ ⟨_, (hM.1 hS).1.2, rfl⟩
    refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr this
    simp only [q, sum_div, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      mem_coe, Pi.one_apply]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  · have : q u = 0 := sum_eq_zero fun S hS => if_neg fun h => hu ((hM.1 hS).1.1 h)
    simp only [this, zero_div]
  -- the sets that meet `N[v]` once, moved to sets containing `v`
  let N := closedNbhd G A v
  have hN : ∀ {u}, u ∈ N ↔ u ∈ A ∧ (u = v ∨ G.Adj v u) := mem_filter
  have hvN : v ∈ N := hN.2 ⟨hv, .inl rfl⟩
  have hxv := hx v hv
  let M₁ := M.filter fun S => (S ∩ N).card = 1
  have hmove : ∀ S ∈ M₁, insert v (S \ N) ∈ M.filter (v ∈ ·) := by
    intro S hS
    obtain ⟨hS, h1⟩ := mem_filter.1 hS
    obtain ⟨⟨hSA, hSi⟩, hSc⟩ := hM.1 hS
    refine mem_filter.2 ⟨hM.2 ⟨⟨insert_subset hv (sdiff_subset.trans hSA), hins
      (hSi.mono (coe_subset.2 sdiff_subset)) fun u hu hadj => ?_⟩, ?_⟩, mem_insert_self _ _⟩
    · obtain ⟨hu, huN⟩ := mem_sdiff.1 hu
      exact huN (hN.2 ⟨hSA hu, .inr hadj⟩)
    · rw [card_insert_of_notMem fun h => (mem_sdiff.1 h).2 hvN, ← hSc,
        ← card_sdiff_add_card_inter S N, h1]
  have hfib : ∀ T ∈ M.filter (v ∈ ·),
      ∑ S ∈ M₁ with insert v (S \ N) = T, w S ≤ b v / x v * w T := by
    intro T hT
    obtain ⟨hT, hvT⟩ := mem_filter.1 hT
    obtain ⟨⟨hTA, hTi⟩, hTc⟩ := hM.1 hT
    let R := T.erase v
    have hRA : R ⊆ A := (erase_subset _ _).trans hTA
    let U := N.filter fun u => u ∉ R ∧ G.IsIndepSet ((insert u R : Finset V) : Set V)
    have hU : G.IsClique (U : Set V) := by
      intro u hu u' hu' hne
      by_contra hadj
      obtain ⟨huN, huR, hui⟩ := mem_filter.1 (mem_coe.1 hu)
      obtain ⟨huN', huR', hui'⟩ := mem_filter.1 (mem_coe.1 hu')
      have h1 := hle (insert u (insert u' R)) (insert_subset (hN.1 huN).1
        (insert_subset (hN.1 huN').1 hRA)) (hins hui' fun z hz hz' => by
          rcases mem_insert.1 hz with rfl | hz
          · exact hadj hz'
          · exact hui (mem_coe.2 (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem hz))
              hz'.ne hz')
      rw [card_insert_of_notMem (by simp [hne, huR]), card_insert_of_notMem huR',
        card_erase_add_one hvT] at h1
      omega
    -- Reinserting v recovers T, so the clique of possible replacements contains v itself.
    have hvU : v ∈ U := mem_filter.2 ⟨hvN, notMem_erase v T, by rwa [insert_erase hvT]⟩
    have hUb := hK v hv U ((filter_subset _ _).trans (filter_subset _ _)) hvU hU
    have hwT : w T = x v * w R := (mul_prod_erase T x hvT).symm
    have hwR : 0 < w R := prod_pos fun u hu => hx u (hRA hu)
    calc ∑ S ∈ M₁ with insert v (S \ N) = T, w S
        ≤ ∑ S ∈ U.image (insert · R), w S := by
          refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S hS _ => ?_
          · obtain ⟨hS, hST⟩ := mem_filter.1 hS
            obtain ⟨hS, h1⟩ := mem_filter.1 hS
            obtain ⟨u, hu⟩ := card_eq_one.1 h1
            have hR : R = S \ N := by
              simp only [R, ← hST]
              exact erase_insert fun h => (mem_sdiff.1 h).2 hvN
            have huSN : u ∈ S ∩ N := hu ▸ mem_singleton_self u
            have hSu : insert u R = S := by
              rw [hR, insert_eq, ← hu, union_comm, sdiff_union_inter]
            refine mem_image.2 ⟨u, mem_filter.2 ⟨(mem_inter.1 huSN).2, fun h => ?_, ?_⟩, hSu⟩
            · rw [hR] at h
              exact (mem_sdiff.1 h).2 (mem_inter.1 huSN).2
            · rw [hSu]
              exact (hM.1 hS).1.2
          · obtain ⟨u, hu, rfl⟩ := mem_image.1 hS
            refine prod_nonneg fun z hz => (hx z ?_).le
            exact insert_subset (hN.1 (mem_filter.1 hu).1).1 hRA hz
      _ = ∑ u ∈ U, x u * w R := by
          rw [sum_image fun u hu u' hu' e => ?_]
          · exact sum_congr rfl fun u hu => prod_insert (mem_filter.1 hu).2.1
          · have := e ▸ mem_insert_self u R
            exact (mem_insert.1 this).resolve_right (mem_filter.1 (mem_coe.1 hu)).2.1
      _ ≤ b v * w R := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hUb hwR.le
      _ = b v / x v * w T := by
          rw [hwT]
          field_simp
  have hM₁ : ∑ S ∈ M₁, w S ≤ b v / x v * q v := by
    rw [← sum_fiberwise_of_maps_to hmove]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← mul_sum, sum_filter]
  have hNq : ∑ u ∈ N, q u = ∑ S ∈ M, (S ∩ N).card * w S := by
    simp only [q]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]
  have hpt : ∀ S ∈ M, 2 * w S ≤ (S ∩ N).card * w S + if (S ∩ N).card = 1 then w S else 0 := by
    intro S hS
    have hwS := hw S hS
    obtain ⟨⟨hSA, hSi⟩, hSc⟩ := hM.1 hS
    have h1 : (S ∩ N).card ≠ 0 := fun h0 => by
      have h0 := card_eq_zero.1 h0
      have hd : ∀ u ∈ S, u ∉ N := fun u hu huN => by
        have : u ∈ S ∩ N := mem_inter.2 ⟨hu, huN⟩
        simp [h0] at this
      have h2 := hle (insert v S) (insert_subset hv hSA) (hins hSi fun u hu hadj =>
        hd u hu (hN.2 ⟨hSA hu, .inr hadj⟩))
      rw [card_insert_of_notMem fun h => hd v h hvN] at h2
      omega
    split_ifs with h
    · rw [h]
      push_cast
      linarith
    · have : (2 : ℚ) ≤ (S ∩ N).card := by exact_mod_cast (by omega : 2 ≤ (S ∩ N).card)
      nlinarith
  have h2 : 2 * Z ≤ ∑ u ∈ N, q u + b v / x v * q v := by
    have := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, ← hNq, ← sum_filter] at this
    linarith
  change 2 ≤ ∑ u ∈ N, q u / Z + b v * (q v / Z / x v)
  have e : ∑ u ∈ N, q u / Z + b v * (q v / Z / x v) = (∑ u ∈ N, q u + b v / x v * q v) / Z := by
    rw [← sum_div]
    field_simp
  rw [e, le_div_iff₀ hZ]
  exact h2

/-- The induction behind `div_mem_stab_of_local_sum_le`. `r` is the weight still to be covered, on the
set `A` where it is positive, and `t` is the budget left. The weights `x` and bounds `b` stay fixed. -/
lemma exists_smul_stab {G : SimpleGraph V} {x : V → ℚ} {b : V → ℚ} (A : Finset V) :
    ∀ (r : V → ℚ) (t : ℚ), 0 ≤ t → (∀ u ∈ A, 0 < x u) →
      (∀ v ∈ A, ∀ K ⊆ A, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v) →
      (∀ u ∈ A, 0 < r u) → (∀ u ∉ A, r u = 0) →
      (∀ v ∈ A, ∑ u ∈ closedNbhd G A v, r u + b v * (r v / x v) ≤ 2 * t) →
      ∃ y ∈ stab G, r = t • y := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro r t ht hx hK hr hr0 hs
    rcases A.eq_empty_or_nonempty with rfl | ⟨v₁, hv₁⟩
    · refine ⟨0, subset_convexHull ℚ _ ⟨∅, by simp [IsIndepSet], funext fun _ => by simp⟩,
        funext fun u => ?_⟩
      simp [hr0 u (notMem_empty u)]
    obtain ⟨p, hp, hp0, hpA, hp2⟩ := exists_stab_point hx hK
    have hne : (A.filter fun u => 0 < p u).Nonempty := by
      by_contra hc
      have h0 : ∀ u ∈ A, p u = 0 := fun u hu => le_antisymm
        (not_lt.1 fun h => hc ⟨u, mem_filter.2 ⟨hu, h⟩⟩) (hp0 u)
      have := hp2 v₁ hv₁
      rw [sum_eq_zero (s := closedNbhd G A v₁) fun u hu => h0 u (mem_filter.1 hu).1,
        h0 v₁ hv₁] at this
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
    have hs' : ∀ v ∈ A, ∑ u ∈ closedNbhd G A v, r' u + b v * (r' v / x v) ≤ 2 * (t - τ) := by
      intro v hv
      have h1 := hs v hv
      have h2 := mul_le_mul_of_nonneg_left (hp2 v hv) hτ0.le
      have e : ∑ u ∈ closedNbhd G A v, r' u + b v * (r' v / x v) =
          (∑ u ∈ closedNbhd G A v, r u + b v * (r v / x v)) -
            τ * (∑ u ∈ closedNbhd G A v, p u + b v * (p v / x v)) := by
        simp only [r', sum_sub_distrib, ← mul_sum]
        ring
      rw [e]
      linarith
    have ht' : 0 ≤ t - τ := by
      have h1 := hs' v₀ hv₀A
      rw [hr'v] at h1
      have : 0 ≤ ∑ u ∈ closedNbhd G A v₀, r' u := sum_nonneg fun u _ => hr'0 u
      simp only [zero_div, mul_zero, add_zero] at h1
      linarith
    let A' := A.filter fun u => 0 < r' u
    have hA' : A' ⊆ A := filter_subset _ _
    have hr'A : ∀ u ∉ A', r' u = 0 := fun u hu => by
      by_cases huA : u ∈ A
      · exact le_antisymm (not_lt.1 fun h => hu (mem_filter.2 ⟨huA, h⟩)) (hr'0 u)
      · simp [r', hr0 u huA, hpA u huA]
    obtain ⟨y, hy, hry⟩ := ih A' (filter_ssubset.2 ⟨v₀, hv₀A, by simp [hr'v]⟩) r' (t - τ) ht'
      (fun u hu => hx u (hA' hu)) (fun v hv K hKA => hK v (hA' hv) K (hKA.trans hA'))
      (fun u hu => (mem_filter.1 hu).2) hr'A fun v hv =>
        (add_le_add_left (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA')
          fun u _ _ => hr'0 u) _).trans (hs' v (hA' hv))
    have ht0 : 0 < t := by linarith
    refine ⟨(τ / t) • p + ((t - τ) / t) • y, convex_convexHull ℚ _ hp hy (div_nonneg hτ0.le ht)
      (div_nonneg ht' ht) (by field_simp; ring), funext fun u => ?_⟩
    have := congrFun hry u
    simp only [r', Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    linarith

/-- **Reed's local bound for weights.** Let `x ≥ 0`, and for every vertex `v` let `b v` bound the
weight of every clique containing `v`. If the closed neighbourhood of every `v` has weight at most
`2 a - b v`, then `x / a` lies in the stable-set polytope. -/
theorem div_mem_stab_of_local_sum_le [Fintype V] {G : SimpleGraph V} {x b : V → ℚ} {a : ℚ}
    (ha : 0 < a) (h0 : ∀ u, 0 ≤ x u)
    (hK : ∀ v, ∀ K : Finset V, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v)
    (hN : ∀ v, x v + ∑ u ∈ G.neighborFinset v, x u ≤ 2 * a - b v) :
    (fun u => x u / a) ∈ stab G := by
  obtain ⟨y, hy, hxy⟩ := exists_smul_stab (G := G) (x := x) (b := b)
    (univ.filter fun u => 0 < x u) x a ha.le
    (fun u hu => (mem_filter.1 hu).2) (fun v _ K _ => hK v K) (fun u hu => (mem_filter.1 hu).2)
    (fun u hu => le_antisymm (not_lt.1 fun h => hu (mem_filter.2 ⟨mem_univ u, h⟩)) (h0 u))
    fun v hv => by
      have h1 : ∑ u ∈ closedNbhd G (univ.filter fun u => 0 < x u) v, x u ≤
          ∑ u ∈ insert v (G.neighborFinset v), x u := by
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => h0 u
        simpa using (mem_filter.1 hu).2
      rw [sum_insert (by simp)] at h1
      rw [div_self (mem_filter.1 hv).2.ne']
      linarith [hN v]
  refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr hy
  rw [hxy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

/-- **Reed's bound for weights.** Let `x ≥ 0` have weight at most `b` on every clique and at most
`2 a - b` on every closed neighbourhood. Then `x / a` lies in the stable-set polytope. The 5-cycle
with weights `1/2` shows that the factor is best possible (`b = 1`, `a = 5/4`). -/
theorem div_mem_stab_of_sum_le [Fintype V] {G : SimpleGraph V} {x : V → ℚ} {a b : ℚ} (ha : 0 < a)
    (h0 : ∀ u, 0 ≤ x u) (hK : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b)
    (hN : ∀ v, x v + ∑ u ∈ G.neighborFinset v, x u ≤ 2 * a - b) :
    (fun u => x u / a) ∈ stab G :=
  div_mem_stab_of_local_sum_le (b := fun _ => b) ha h0 (fun _ K _ => hK K) hN

variable [DecidableEq V]

/-- **All vertices restorable at level `2 a - 1`.** Let every vertex `v` of `G[Y]` lie in a clique
`Q` of `G[Y]` with `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ 2 a - 1`. Then `G[Y]` is
`(δ, a)`-clique-tight. -/
theorem ApproxCliqueTight.of_cliqueRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} (h : ∀ v ∈ Y, CliqueRestorable δ (2 * a - 1) G Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 h2
  refine div_mem_stab_of_sum_le ha h0 h2 fun ⟨v, hv⟩ => ?_
  obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := h v hv
  exact (sum_neighbor_le_of_clique hv hQY hQ hvQ h0 h1 h2).trans hd

/-- The vertices of `G[Z]` that are not restorable at level `2 a - 1`. If `δ > 0`, each of them has
more than `2 (a - 1) / δ` neighbours in `Z` outside every clique of `G[Z]` containing it. -/
noncomputable def largeExcess (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ¬ CliqueRestorable δ (2 * a - 1) G Z v

lemma lt_of_mem_largeExcess {G : SimpleGraph V} {δ a : ℚ} {Z Q : Finset V} {v : V}
    (h : v ∈ largeExcess δ a G Z) (hQZ : Q ⊆ Z) (hQ : G.IsClique (Q : Set V)) (hv : v ∈ Q) :
    2 * (a - 1) < ((Z.filter (G.Adj v)) \ Q).card * δ := by
  by_contra hc
  refine (mem_filter.1 h).2 ⟨Q, hQZ, hQ, hv, ?_⟩
  linarith [min_le_left (1 : ℚ) (Q.card * δ)]

/-- Deleting the vertices of large excess makes `G[Z]` clique-tight up to the factor `a`. -/
theorem approxCliqueTight_sdiff_largeExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (Z : Finset V) :
    ApproxCliqueTight δ a (G.induce ((Z \ largeExcess δ a G Z : Finset V) : Set V)) :=
  .of_cliqueRestorable ha fun v hv => by
    obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
    exact CliqueRestorable.mono hδ sdiff_subset hv
      (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩))

/-- **Deletions are needed only for many vertices of large excess.** Suppose every hole-dense
`W ⊆ U` with more than `B` vertices of large excess becomes `(δ, a)`-clique-tight after deleting at
most `B` vertices. Then so does `U`. -/
theorem exists_deletion_of_largeExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {B : ℝ} (U : Finset V)
    (h : ∀ W ⊆ U, B < (largeExcess δ a G W).card → HoleDense δ a G W →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  refine exists_deletion_of_holeDense hδ ha U fun W hW _ hD => ?_
  rcases lt_or_ge B ((largeExcess δ a G W).card : ℝ) with hB | hB
  · exact h W hW hB hD
  · exact ⟨_, filter_subset _ _, hB, approxCliqueTight_sdiff_largeExcess hδ ha W⟩

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only many live sites of large excess matter.** Let `ε_K / √K → 0` and `a_K → 1`. Suppose that,
for infinitely many `K`, every hole-dense set `W` of live sites of a final leaf becomes
`(b (2 - b), a_K)`-tight, `b = 1/K`, after deleting at most `ε_K m` vertices, provided that more
than `ε_K m` sites of `W` have large excess: more than `2 (a_K - 1) / (b (2 - b))` neighbours in `W`
outside every clique of `W` containing the site. Then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is
open. -/
theorem limsup_le_of_deletion_largeExcess {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live,
        ε K * m M < (largeExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W).card →
        HoleDense ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        ∃ X ⊆ W, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_holeDense hε ha hlim halim
    ((h.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP W hW _ hD
  rcases lt_or_ge (ε K * m M)
    ((largeExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W).card : ℝ) with hB | hB
  · exact hM C hC hcard P hP W hW hB hD
  · exact ⟨_, filter_subset _ _, hB, approxCliqueTight_sdiff_largeExcess hb (ha K) W⟩

end ErdosSwarm.Erdos530Marginal
