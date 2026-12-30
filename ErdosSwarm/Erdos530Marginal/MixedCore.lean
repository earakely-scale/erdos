import ErdosSwarm.Erdos530Marginal.SparseCore

/-!
# Erdős #530 P9fr: mixing the local Reed condition and the sparse condition

`LocalReedCore.lean` needs the local Reed condition at every site that is kept, and `SparseCore.lean`
needs the sparse condition at every such site. Here each site may use its own condition.

Let `R` be the set of sites that use Reed's condition. We take a random independent set `S` with
`#(S ∩ R)` as large as possible, chosen with probability proportional to `∏ u ∈ S ∩ R, x u`. Given
`S ∩ R`, the rest of `S` is a uniformly random independent set. Reed's exchange argument works at the
sites of `R`. The count of `card_indep_le` works at the other sites, if the independent set `T` of
neighbours avoids `R`.

* `sum_le_sparse` and `two_mul_sum_le_reed`: the two local inequalities.
* `div_mem_stab_of_mixed_sum_le`: the criterion for weights. Taking `R` to be everything or nothing
  gives `div_mem_stab_of_local_sum_le` and `div_mem_stab_of_sparse_sum_le`.
* `ApproxCliqueTight.of_mixedRestorable`: the criterion for `(δ, a)`-clique-tightness.
* `limsup_le_of_deletion_mixed`: the weighted deletion hypothesis is needed only for weightings
  that put more than an `η_K`-fraction on `mixedExcess R` for every set `R` of sites that satisfy the
  local Reed condition. By `mixedExcess_empty` and `mixedExcess_sdiff_subset` this covers both
  conditions of `limsup_le_of_deletion_sparse`.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- The independent subsets of `A` with exactly `k` vertices in `R`. -/
noncomputable def indepSetsOn (G : SimpleGraph V) (A R : Finset V) (k : ℕ) : Finset (Finset V) :=
  (indepSets G A).filter fun S => (S ∩ R).card = k

lemma mem_indepSetsOn {G : SimpleGraph V} {A R S : Finset V} {k : ℕ} :
    S ∈ indepSetsOn G A R k ↔ (S ⊆ A ∧ ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w) ∧ (S ∩ R).card = k := by
  rw [indepSetsOn, mem_filter, mem_indepSets]

/-- The sets with a given part `C` in `R` are the unions of `C` with the independent sets of
vertices outside `R` that have no neighbour in `C`. -/
lemma filter_inter_eq {G : SimpleGraph V} {A R C : Finset V} {k : ℕ} (hCA : C ⊆ A) (hCR : C ⊆ R)
    (hCi : ∀ u ∈ C, ∀ w ∈ C, ¬ G.Adj u w) (hCk : C.card = k) :
    (indepSetsOn G A R k).filter (fun S => S ∩ R = C) =
      (indepSets G ((A \ R).filter fun u => ∀ w ∈ C, ¬ G.Adj u w)).image (C ∪ ·) := by
  ext S
  simp only [mem_filter, mem_image, mem_indepSetsOn, mem_indepSets]
  constructor
  · rintro ⟨⟨⟨hSA, hSi⟩, -⟩, rfl⟩
    refine ⟨S \ R, ⟨fun u hu => ?_, fun u hu w hw => hSi u (mem_sdiff.1 hu).1 w (mem_sdiff.1 hw).1⟩,
      by rw [union_comm, sdiff_union_inter]⟩
    obtain ⟨hu, huR⟩ := mem_sdiff.1 hu
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hSA hu, huR⟩, fun w hw => hSi u hu w (mem_inter.1 hw).1⟩
  · rintro ⟨U, ⟨hUA, hUi⟩, rfl⟩
    have hU : ∀ u ∈ U, (u ∈ A ∧ u ∉ R) ∧ ∀ w ∈ C, ¬ G.Adj u w := fun u hu => by
      simpa only [mem_filter, mem_sdiff] using hUA hu
    have e : (C ∪ U) ∩ R = C := by
      ext u
      rw [mem_inter, mem_union]
      have h1 := fun h => (hU u h).1.2
      have h2 := @hCR u
      tauto
    refine ⟨⟨⟨union_subset hCA fun u hu => (hU u hu).1.1, fun u hu w hw => ?_⟩, by rw [e, hCk]⟩, e⟩
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hw with hw | hw
    · exact hCi u hu w hw
    · exact fun h => (hU w hw).2 u hu h.symm
    · exact (hU u hu).2 w hw
    · exact hUi u hu w hw

/-- **The local inequality at a sparse site.** Let `v ∉ R`, let `T` be an independent set of
neighbours of `v` outside `R`, and `s ≥ 1`. The count of `card_indep_le` holds for the independent
sets with `k` vertices in `R`, weighted by any function `ω ≥ 0` of their part in `R`. -/
theorem sum_le_sparse {G : SimpleGraph V} {A R T : Finset V} {v : V} {s k : ℕ} {ω : Finset V → ℚ}
    (hω : ∀ C ⊆ A, 0 ≤ ω C) (hs : 0 < s) (hv : v ∈ A) (hvR : v ∉ R) (hT : T ⊆ A.filter (G.Adj v))
    (hTR : ∀ u ∈ T, u ∉ R) (hTi : ∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) :
    ∑ S ∈ indepSetsOn G A R k, ω (S ∩ R) ≤ ∑ S ∈ indepSetsOn G A R k, ω (S ∩ R) *
      (((2 : ℚ) ^ s + 1) * (if v ∈ S then 1 else 0) + (2 : ℚ) / s * (S ∩ T).card +
        (S ∩ (A.filter (G.Adj v) \ T)).card) := by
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
    refine (card_indep_le (T := T ∩ B) hs hvB (fun u hu => ?_) fun u hu w hw =>
      hTi u (mem_inter.1 hu).1 w (mem_inter.1 hw).1).trans (sum_le_sum fun U hU => ?_)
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
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 / s)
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
    have h3 : (0 : ℚ) ≤ (2 ^ s + 1) * (if v ∈ C ∪ U then 1 else 0) + 2 / s * ((C ∪ U) ∩ T).card := by
      split_ifs <;> positivity
    rw [Nat.cast_one]
    linarith

/-- **The local inequality at a Reed site.** Let `k` be the largest number of vertices of `R` in an
independent subset of `A`. Let `v ∈ A ∩ R`, and let `x` be positive on `A` and have weight at most `b`
on every clique in `A ∩ R` that contains `v`. Then the exchange argument of `exists_stab_point` works
for the independent sets with `k` vertices in `R`, weighted by the product of `x` over these. -/
theorem two_mul_sum_le_reed {G : SimpleGraph V} {A R : Finset V} {x : V → ℚ} {b : ℚ} {v : V} {k : ℕ}
    (hx : ∀ u ∈ A, 0 < x u) (hv : v ∈ A) (hvR : v ∈ R)
    (hk : ∀ S ∈ indepSets G A, (S ∩ R).card ≤ k)
    (hK : ∀ K ⊆ A ∩ R, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b) :
    2 * ∑ S ∈ indepSetsOn G A R k, ∏ u ∈ S ∩ R, x u ≤
      ∑ S ∈ indepSetsOn G A R k, (S ∩ closedNbhd G A v).card * ∏ u ∈ S ∩ R, x u +
        b / x v * ∑ S ∈ indepSetsOn G A R k, if v ∈ S then ∏ u ∈ S ∩ R, x u else 0 := by
  set M := indepSetsOn G A R k
  let w : Finset V → ℚ := fun S => ∏ u ∈ S ∩ R, x u
  have hw : ∀ S ⊆ A, 0 < w S := fun S hS => prod_pos fun u hu => hx u (hS (mem_inter.1 hu).1)
  have hins : ∀ {S : Finset V} {z : V}, (∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w) → (∀ u ∈ S, ¬ G.Adj z u) →
      ∀ u ∈ insert z S, ∀ w ∈ insert z S, ¬ G.Adj u w := by
    intro S z hS hz p hp q hq hadj
    rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
    · exact G.irrefl hadj
    · exact hz q hq' hadj
    · exact hz p hp' hadj.symm
    · exact hS p hp' q hq' hadj
  have hcR : ∀ {S : Finset V} {z : V}, z ∉ S → z ∈ R →
      (insert z S ∩ R).card = (S ∩ R).card + 1 := fun hzS hzR => by
    rw [insert_inter_of_mem hzR, card_insert_of_notMem fun h => hzS (mem_inter.1 h).1]
  let N := closedNbhd G A v
  have hN : ∀ {u}, u ∈ N ↔ u ∈ A ∧ (u = v ∨ G.Adj v u) := mem_filter
  have hvN : v ∈ N := hN.2 ⟨hv, .inl rfl⟩
  have hxv := hx v hv
  have hrest : ∀ S ∈ M, ∀ u ∈ S \ N, ¬ G.Adj v u := fun S hS u hu hadj =>
    (mem_sdiff.1 hu).2 (hN.2 ⟨(mem_indepSetsOn.1 hS).1.1 (mem_sdiff.1 hu).1, .inr hadj⟩)
  have hrestI : ∀ S ∈ M, ∀ u ∈ S \ N, ∀ w ∈ S \ N, ¬ G.Adj u w := fun S hS u hu w hw =>
    (mem_indepSetsOn.1 hS).1.2 u (mem_sdiff.1 hu).1 w (mem_sdiff.1 hw).1
  let M₁ := M.filter fun S => (S ∩ N).card = 1
  -- a set that meets `N[v]` once meets it in `R`
  have hone : ∀ S ∈ M₁, ∃ u ∈ N, u ∈ R ∧ u ∉ S \ N ∧ insert u (S \ N) = S := by
    intro S hS
    obtain ⟨hS, h1⟩ := mem_filter.1 hS
    obtain ⟨u, hu⟩ := card_eq_one.1 h1
    have huSN : u ∈ S ∩ N := hu ▸ mem_singleton_self u
    have huN := (mem_inter.1 huSN).2
    have hSu : insert u (S \ N) = S := by
      rw [insert_eq, ← hu, union_comm, sdiff_union_inter]
    refine ⟨u, huN, ?_, fun h => (mem_sdiff.1 h).2 huN, hSu⟩
    by_contra huR
    have h2 := hk (insert v (S \ N)) (mem_indepSets.2 ⟨insert_subset hv
      (sdiff_subset.trans (mem_indepSetsOn.1 hS).1.1), hins (hrestI S hS) (hrest S hS)⟩)
    rw [hcR (fun h => (mem_sdiff.1 h).2 hvN) hvR] at h2
    have h3 := (mem_indepSetsOn.1 hS).2
    rw [← hSu, insert_inter_of_notMem huR] at h3
    omega
  have hmove : ∀ S ∈ M₁, insert v (S \ N) ∈ M.filter (v ∈ ·) := by
    intro S hS
    obtain ⟨u, huN, huR, huS, hSu⟩ := hone S hS
    obtain ⟨hS, h1⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨mem_indepSetsOn.2 ⟨⟨insert_subset hv
      (sdiff_subset.trans (mem_indepSetsOn.1 hS).1.1), hins (hrestI S hS) (hrest S hS)⟩, ?_⟩,
      mem_insert_self _ _⟩
    rw [hcR (fun h => (mem_sdiff.1 h).2 hvN) hvR, ← hcR huS huR, hSu]
    exact (mem_indepSetsOn.1 hS).2
  have hfib : ∀ T ∈ M.filter (v ∈ ·),
      ∑ S ∈ M₁ with insert v (S \ N) = T, w S ≤ b / x v * w T := by
    intro T hT
    obtain ⟨hT, hvT⟩ := mem_filter.1 hT
    obtain ⟨⟨hTA, hTi⟩, hTc⟩ := mem_indepSetsOn.1 hT
    let Q := T.erase v
    have hvQ : v ∉ Q := notMem_erase v T
    have hTQ : insert v Q = T := insert_erase hvT
    have hQA : Q ⊆ A := (erase_subset _ _).trans hTA
    let U := (N ∩ R).filter fun u => u ∉ Q ∧ ∀ p ∈ insert u Q, ∀ q ∈ insert u Q, ¬ G.Adj p q
    have hUm : ∀ {u}, u ∈ U → (u ∈ N ∧ u ∈ R) ∧ u ∉ Q ∧
        ∀ p ∈ insert u Q, ∀ q ∈ insert u Q, ¬ G.Adj p q := fun hu => by
      simpa only [U, mem_filter, mem_inter] using hu
    have hU : G.IsClique (U : Set V) := by
      intro u hu u' hu' hne
      by_contra hadj
      obtain ⟨⟨huN, huR⟩, huQ, hui⟩ := hUm (mem_coe.1 hu)
      obtain ⟨⟨huN', huR'⟩, huQ', hui'⟩ := hUm (mem_coe.1 hu')
      have h1 := hk (insert u (insert u' Q)) (mem_indepSets.2 ⟨insert_subset (hN.1 huN).1
        (insert_subset (hN.1 huN').1 hQA), hins hui' fun z hz hz' => by
          rcases mem_insert.1 hz with rfl | hz
          · exact hadj hz'
          · exact hui u (mem_insert_self _ _) z (mem_insert_of_mem hz) hz'⟩)
      have h2 := hTc
      rw [hcR (by simp [hne, huQ]) huR, hcR huQ' huR'] at h1
      rw [← hTQ, hcR hvQ hvR] at h2
      omega
    have hvU : v ∈ U := by
      refine mem_filter.2 ⟨mem_inter.2 ⟨hvN, hvR⟩, hvQ, ?_⟩
      rw [hTQ]
      exact hTi
    have hUb := hK U (fun u hu => mem_inter.2 ⟨(hN.1 (hUm hu).1.1).1, (hUm hu).1.2⟩) hvU hU
    have hwi : ∀ u ∈ R, u ∉ Q → w (insert u Q) = x u * w Q := fun u huR huQ => by
      simp only [w]
      rw [insert_inter_of_mem huR, prod_insert fun h => huQ (mem_inter.1 h).1]
    have hwQ : 0 < w Q := hw Q hQA
    calc ∑ S ∈ M₁ with insert v (S \ N) = T, w S
        ≤ ∑ S ∈ U.image (insert · Q), w S := by
          refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S hS _ => ?_
          · obtain ⟨hS, hST⟩ := mem_filter.1 hS
            obtain ⟨u, huN, huR, huS, hSu⟩ := hone S hS
            have hQ : Q = S \ N := by
              simp only [Q, ← hST]
              exact erase_insert fun h => (mem_sdiff.1 h).2 hvN
            refine mem_image.2 ⟨u, mem_filter.2 ⟨mem_inter.2 ⟨huN, huR⟩, hQ ▸ huS, ?_⟩, hQ ▸ hSu⟩
            rw [hQ, hSu]
            exact (mem_indepSetsOn.1 (mem_filter.1 hS).1).1.2
          · obtain ⟨u, hu, rfl⟩ := mem_image.1 hS
            exact (hw _ (insert_subset (hN.1 (hUm hu).1.1).1 hQA)).le
      _ = ∑ u ∈ U, x u * w Q := by
          rw [sum_image fun u hu u' hu' e => ?_]
          · exact sum_congr rfl fun u hu => hwi u (hUm hu).1.2 (hUm hu).2.1
          · have := e ▸ mem_insert_self u Q
            exact (mem_insert.1 this).resolve_right (hUm (mem_coe.1 hu)).2.1
      _ ≤ b * w Q := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hUb hwQ.le
      _ = b / x v * w T := by
          rw [← hTQ, hwi v hvR hvQ]
          field_simp
  have hM₁ : ∑ S ∈ M₁, w S ≤ b / x v * ∑ S ∈ M, if v ∈ S then w S else 0 := by
    rw [← sum_fiberwise_of_maps_to hmove]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← mul_sum, sum_filter]
  have hpt : ∀ S ∈ M, 2 * w S ≤ (S ∩ N).card * w S + if (S ∩ N).card = 1 then w S else 0 := by
    intro S hS
    obtain ⟨⟨hSA, hSi⟩, hSc⟩ := mem_indepSetsOn.1 hS
    have hwS := hw S hSA
    have h1 : (S ∩ N).card ≠ 0 := fun h0 => by
      have hd : ∀ u ∈ S, u ∉ N := fun u hu huN => by
        have : u ∈ S ∩ N := mem_inter.2 ⟨hu, huN⟩
        simp [card_eq_zero.1 h0] at this
      have h2 := hk (insert v S) (mem_indepSets.2 ⟨insert_subset hv hSA, hins hSi fun u hu hadj =>
        hd u hu (hN.2 ⟨hSA hu, .inr hadj⟩)⟩)
      rw [hcR (fun h => hd v h hvN) hvR] at h2
      omega
    split_ifs with h
    · rw [h]
      push_cast
      linarith
    · have : (2 : ℚ) ≤ (S ∩ N).card := by exact_mod_cast (by omega : 2 ≤ (S ∩ N).card)
      nlinarith
  have := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at this
  change 2 * ∑ S ∈ M, w S ≤ ∑ S ∈ M, (S ∩ N).card * w S + b / x v * ∑ S ∈ M, if v ∈ S then w S else 0
  linarith

/-- **One random independent set for both kinds of sites.** Let `x` be positive on `A`, and for
`v ∈ A ∩ R` let `b v` bound the weight of every clique in `A ∩ R` that contains `v`. Some point `p` of
the stable-set polytope, zero outside `A`, satisfies the inequality of `exists_stab_point` at every
`v ∈ A ∩ R`, and that of `exists_stab_point_sparse` at every `v ∈ A \ R`, for `T` outside `R`. -/
theorem exists_stab_point_mixed {G : SimpleGraph V} {A : Finset V} (R : Finset V) {x b : V → ℚ}
    (hx : ∀ u ∈ A, 0 < x u) (hK : ∀ v ∈ A, v ∈ R → ∀ K ⊆ A ∩ R, v ∈ K →
      G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v) :
    ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      (∀ v ∈ A, v ∈ R → 2 ≤ ∑ u ∈ closedNbhd G A v, p u + b v / x v * p v) ∧
      ∀ v ∈ A, v ∉ R → ∀ s : ℕ, 0 < s → ∀ T ⊆ A.filter (G.Adj v), (∀ u ∈ T, u ∉ R) →
        (∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) →
        1 ≤ (2 ^ s + 1) * p v + 2 / s * ∑ u ∈ T, p u + ∑ u ∈ A.filter (G.Adj v) \ T, p u := by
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
    fun v hv hvR => ?_, fun v hv hvR s hs T hT hTR hTi => ?_⟩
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
  · have h := sum_le_sparse (k := k) (ω := fun C => ∏ u ∈ C, x u)
      (fun C hC => prod_nonneg fun u hu => (hx u (hC hu)).le) hs hv hvR hT hTR hTi
    have h' : Z ≤ (2 ^ s + 1) * q v + 2 / s * ∑ u ∈ T, q u + ∑ u ∈ A.filter (G.Adj v) \ T, q u := by
      refine h.trans (le_of_eq ?_)
      rw [hsum, hsum]
      simp only [q]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      simp only [w]
      split_ifs <;> ring
    have e : (2 ^ s + 1) * (q v / Z) + 2 / s * ∑ u ∈ T, q u / Z +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / Z = ((2 ^ s + 1) * q v + 2 / s * ∑ u ∈ T, q u +
          ∑ u ∈ A.filter (G.Adj v) \ T, q u) / Z := by
      rw [← sum_div, ← sum_div]
      ring
    change 1 ≤ (2 ^ s + 1) * (q v / Z) + 2 / s * ∑ u ∈ T, q u / Z +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / Z
    rw [e, one_le_div hZ]
    exact h'

/-- **Mixed local conditions.** Let `x ≥ 0`, and let `R` be any set of vertices. Suppose that

* for `v ∈ R`, every clique in `R` that contains `v` has weight at most `b v`, and
  `x(N[v]) ≤ 2 a - b v`;
* for `v ∉ R`, `T v` is an independent set of neighbours of `v` outside `R`, `s v ≥ 1`, and
  `(2 ^ s + 1) x(v) + (2 / s) x(T v) + x(N(v) \ T v) ≤ a`.

Then `x / a` lies in the stable-set polytope. -/
theorem div_mem_stab_of_mixed_sum_le [Fintype V] {G : SimpleGraph V} {x b : V → ℚ} {a : ℚ}
    (ha : 0 < a) (h0 : ∀ u, 0 ≤ x u) (R : Finset V)
    (hK : ∀ v ∈ R, ∀ K ⊆ R, v ∈ K → G.IsClique (K : Set V) → ∑ u ∈ K, x u ≤ b v)
    (hR : ∀ v ∈ R, x v + ∑ u ∈ G.neighborFinset v, x u ≤ 2 * a - b v)
    (T : V → Finset V) (s : V → ℕ) (hs : ∀ v ∉ R, 0 < s v)
    (hT : ∀ v ∉ R, ∀ u ∈ T v, G.Adj v u ∧ u ∉ R)
    (hTi : ∀ v ∉ R, ∀ u ∈ T v, ∀ w ∈ T v, ¬ G.Adj u w)
    (hN : ∀ v ∉ R, (2 ^ s v + 1) * x v + 2 / s v * ∑ u ∈ T v, x u +
      ∑ u ∈ univ.filter (G.Adj v) \ T v, x u ≤ a) :
    (fun u => x u / a) ∈ stab G := by
  let c : V → V → ℚ := fun v u => if v ∈ R then
      ((if u = v ∨ G.Adj v u then 1 else 0) + if u = v then b v / x v else 0) / 2
    else (if u = v then (2 : ℚ) ^ s v + 1 else 0) + (if u ∈ T v then (2 : ℚ) / s v else 0) +
      if G.Adj v u ∧ u ∉ T v then 1 else 0
  have hb : ∀ v ∈ R, 0 ≤ b v := fun v hv => by
    have := hK v hv {v} (singleton_subset_iff.2 hv) (mem_singleton_self v) (by simp)
    rw [sum_singleton] at this
    exact (h0 v).trans this
  have hc : ∀ v u, 0 ≤ c v u := fun v u => by
    simp only [c]
    split_ifs with hv <;> first | positivity | skip
    all_goals
      have := div_nonneg (hb v hv) (h0 v)
      linarith
  have hrowR : ∀ (A : Finset V) (v : V), v ∈ A → v ∈ R → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      (∑ u ∈ closedNbhd G A v, r u + b v / x v * r v) / 2 := by
    intro A v hv hvR r
    simp only [c, if_pos hvR, div_mul_eq_mul_div, add_mul, ite_mul, zero_mul, one_mul]
    rw [← sum_div, sum_add_distrib, sum_ite_eq' A v, if_pos hv, ← sum_filter]
    rfl
  have hrow : ∀ (A : Finset V) (v : V), v ∈ A → v ∉ R → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      (2 ^ s v + 1) * r v + 2 / s v * ∑ u ∈ A.filter (· ∈ T v), r u +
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
    obtain ⟨p, hp, hp0, hpA, hp1, hp2⟩ := exists_stab_point_mixed (G := G) (A := A) R (b := b)
      (fun u hu => hpos u (hA hu)) fun v _ hvR K hKA => hK v hvR K (hKA.trans inter_subset_right)
    refine ⟨p, hp, hp0, hpA, fun v hv => ?_⟩
    by_cases hvR : v ∈ R
    · rw [hrowR A v hv hvR]
      linarith [hp1 v hv hvR]
    rw [hrow A v hv hvR]
    refine hp2 v hv hvR (s v) (hs v hvR) _ (fun u hu => ?_) (fun u hu => ?_) fun u hu w hw => ?_
    · obtain ⟨huA, hu⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨huA, (hT v hvR u hu).1⟩
    · exact (hT v hvR u (mem_filter.1 hu).2).2
    · exact hTi v hvR u (mem_filter.1 hu).2 w (mem_filter.1 hw).2) A₀ subset_rfl x a ha.le hpos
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
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 / s v)
      linarith
  refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr hy
  rw [hxy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

variable [DecidableEq V]

/-- The sparse condition for `v` in `G[Z]` with the independent set `T` of neighbours outside `R`:
`(2 ^ s + 1 + 2 #T / s + #(N(v) \ T)) δ ≤ a` for some such `T` and some `s ≥ 1`. -/
def MixedRestorable (δ a : ℚ) (G : SimpleGraph V) (R Z : Finset V) (v : V) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ T ⊆ Z.filter (G.Adj v), (∀ u ∈ T, u ∉ R) ∧
    (∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) ∧
    (2 ^ s + 1 + 2 / s * T.card + (Z.filter (G.Adj v) \ T).card) * δ ≤ a

lemma MixedRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {R Z W : Finset V} {v : V} (hδ : 0 ≤ δ)
    (hZW : Z ⊆ W) (h : MixedRestorable δ a G R W v) : MixedRestorable δ a G R Z v := by
  obtain ⟨s, hs, T, hT, hTR, hTi, hd⟩ := h
  refine ⟨s, hs, T ∩ Z, fun u hu => ?_, fun u hu => hTR u (mem_inter.1 hu).1, fun u hu w hw =>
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

/-- **Every vertex satisfies its own condition.** If the vertices of `Y` in `R` satisfy the local Reed
condition and the others satisfy the sparse condition with `T` outside `R`, then `G[Y]` is
`(δ, a)`-clique-tight. -/
theorem ApproxCliqueTight.of_mixedRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {R Y : Finset V} (hR : ∀ v ∈ Y, v ∈ R → ReedRestorable δ a G Y v)
    (h : ∀ v ∈ Y, v ∉ R → MixedRestorable δ a G R Y v) :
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
  choose! s hs T hT hTR hTi hd using h
  have hm : ∀ v : ↥(Y : Set V), v ∈ (univ.filter fun u : ↥(Y : Set V) => u.1 ∈ R) ↔ v.1 ∈ R :=
    fun v => by simp
  have hm' : ∀ v : ↥(Y : Set V), v ∉ (univ.filter fun u : ↥(Y : Set V) => u.1 ∈ R) → v.1 ∉ R :=
    fun v hv h => hv ((hm v).2 h)
  refine div_mem_stab_of_mixed_sum_le (b := fun v => t v.1) ha h0 (univ.filter fun u => u.1 ∈ R)
    (fun v hv K _ hvK hK => ?_) (fun v hv => ?_)
    (fun v => univ.filter fun u => u.1 ∈ T v.1) (fun v => s v.1) (fun v hv => hs _ (hY v) (hm' v hv))
    (fun v hv u hu => ?_) (fun v hv u hu w hw => ?_) fun v hv => ?_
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
  · exact hTi _ (hY v) (hm' v hv) _ (mem_filter.1 hu).2 _ (mem_filter.1 hw).2
  · have hδ : 0 ≤ δ := (h0 v).trans (h1 v)
    have e4 := mul_le_mul_of_nonneg_left (h1 v) (by positivity : (0 : ℚ) ≤ 2 ^ s v.1 + 1)
    refine le_trans ((add_le_add (add_le_add e4 (mul_le_mul_of_nonneg_left
      (hcard hδ _ (T v.1) fun u hu => (mem_filter.1 hu).2) (by positivity)))
      (hcard hδ _ (Y.filter (G.Adj v.1) \ T v.1) fun u hu => ?_)).trans_eq ?_)
      (hd _ (hY v) (hm' v hv))
    · simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨⟨hY u, hu.1⟩, hu.2⟩
    · ring

/-- The vertices of `G[Z]` outside `R` that fail the sparse condition with `T` outside `R`. -/
noncomputable def mixedExcess (δ a : ℚ) (G : SimpleGraph V) (R Z : Finset V) : Finset V :=
  (Z \ R).filter fun v => ¬ MixedRestorable δ a G R Z v

lemma mixedExcess_empty {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    mixedExcess δ a G ∅ Z = sparseExcess δ a G Z := by
  simp [mixedExcess, sparseExcess, MixedRestorable, SparseRestorable]

lemma mixedExcess_sdiff_subset {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    mixedExcess δ a G (Z \ localExcess δ a G Z) Z ⊆ localExcess δ a G Z := fun v hv => by
  obtain ⟨hvZ, hv⟩ := mem_sdiff.1 (mem_filter.1 hv).1
  exact by_contra fun h => hv (mem_sdiff.2 ⟨hvZ, h⟩)

/-- If all vertices of `R` satisfy the local Reed condition in `G[Z]`, then deleting `mixedExcess R`
makes `G[Z]` clique-tight up to the factor `a`. -/
theorem approxCliqueTight_sdiff_mixedExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) {R Z : Finset V} (hR : R ⊆ Z \ localExcess δ a G Z) :
    ApproxCliqueTight δ a (G.induce ((Z \ mixedExcess δ a G R Z : Finset V) : Set V)) :=
  .of_mixedRestorable (R := R) ha
    (fun v hv hvR => by
      obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 (hR hvR)
      exact ReedRestorable.mono hδ sdiff_subset hv
        (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩)))
    fun v hv hvR => by
      obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
      exact MixedRestorable.mono hδ sdiff_subset
        (not_not.1 fun hc => hv' (mem_filter.2 ⟨mem_sdiff.2 ⟨hvZ, hvR⟩, hc⟩))

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only weightings with much weight on the mixed failing sites matter.** Let `ε_K / √K → 0`,
`a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every
final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites of total at
least `ε_K m` such that, for every set `R` of live sites satisfying the local Reed condition, more
than an `η_K`-fraction of the weight lies on the sites outside `R` that fail the sparse condition with
`T` outside `R`. Then some set `X` of live sites carries at most `η_K` of the weight, and the graph
without `X` is `(b (2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`.
The hypothesis is open. -/
theorem limsup_le_of_deletion_mixed {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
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
            ∑ v ∈ mixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R P.live, w v) →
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
        ∑ v ∈ mixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R P.live, w v
  · exact hM C hC hcard P hP w hw0 hw1 hwB hR
  · push Not at hR
    obtain ⟨R, hR, hle⟩ := hR
    exact ⟨_, (filter_subset _ _).trans sdiff_subset, hle,
      approxCliqueTight_sdiff_mixedExcess hδ (ha K) hR⟩

end ErdosSwarm.Erdos530Marginal
