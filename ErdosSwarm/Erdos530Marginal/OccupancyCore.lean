import ErdosSwarm.Erdos530Marginal.SparseCore

/-!
# Erdős #530 P9fs: neighbourhoods with large independent sets in every part

`SparseCore.lean` asks for all but a few neighbours of a site to form an independent set. Here the
same uniformly random independent set is used, with a weaker condition on the neighbours: every set
`F` of them contains an independent set of size at least `#F / q`. For example, the neighbourhood
may have a proper colouring with `q` colours.

* `LocalOccupancy G T α β`: every `F ⊆ T` satisfies `i(F) + 1 ≤ α + β ∑ #U`, where `U` runs over the
  `i(F)` independent subsets of `F`. This is what the count at a site needs
  (`card_indep_le_of_occupancy`).
* `localOccupancy_of_indep`: an independent `T` has `α = 2 ^ s + 1` and `β = 2 / s`, as in
  `card_indep_le`.
* `localOccupancy_of_hall`: if every `F ⊆ T` contains an independent set of size at least `#F / q`,
  and `8 q ≤ 2 ^ r`, then `α = 2 ^ (4 r t) + 1` and `β = 2 / t` work for every `t ≥ 1`.
* `div_mem_stab_of_occupancy_sum_le`, `ApproxCliqueTight.of_occupancyRestorable`: the criteria for
  weights and for `(δ, a)`-clique-tightness.
* `limsup_le_of_deletion_occupancy`: the weighted deletion hypothesis is needed only for weightings
  that put more than an `η_K`-fraction on the sites failing the new condition, and also more than an
  `η_K`-fraction on the sites failing the local Reed condition. By `occupancyExcess_subset` this
  covers `limsup_le_of_deletion_sparse`.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- Every `F ⊆ T` satisfies `i(F) + 1 ≤ α + β ∑ #U`, where `U` runs over the `i(F)` independent
subsets of `F`. -/
def LocalOccupancy (G : SimpleGraph V) (T : Finset V) (α β : ℚ) : Prop :=
  ∀ F ⊆ T, ((indepSets G F).card : ℚ) + 1 ≤ α + β * ∑ U ∈ indepSets G F, (U.card : ℚ)

lemma LocalOccupancy.mono {G : SimpleGraph V} {S T : Finset V} {α β : ℚ}
    (h : LocalOccupancy G T α β) (hST : S ⊆ T) : LocalOccupancy G S α β :=
  fun F hF => h F (hF.trans hST)

lemma LocalOccupancy.nonneg {G : SimpleGraph V} {T : Finset V} {α β : ℚ}
    (h : LocalOccupancy G T α β) : 0 ≤ α := by
  have h1 := h ∅ (empty_subset _)
  have h2 : ∑ U ∈ indepSets G ∅, (U.card : ℚ) = 0 := sum_eq_zero fun U hU => by
    rw [subset_empty.1 (mem_indepSets.1 hU).1, card_empty, Nat.cast_zero]
  rw [h2, mul_zero, add_zero] at h1
  have : (0 : ℚ) ≤ (indepSets G ∅).card := by positivity
  linarith

/-- The condition passes to induced subgraphs. -/
lemma LocalOccupancy.induce {G : SimpleGraph V} {Y : Set V} {T : Finset V} {S : Finset Y} {α β : ℚ}
    (h : LocalOccupancy G T α β) (hS : ∀ u ∈ S, u.1 ∈ T) :
    LocalOccupancy (G.induce Y) S α β := by
  intro F hF
  let e := Function.Embedding.subtype (· ∈ Y)
  have hF' : F.map e ⊆ T := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hu
    exact hS z (hF hz)
  have hE : indepSets G (F.map e) =
      (indepSets (G.induce Y) F).map (mapEmbedding e).toEmbedding := by
    ext U
    simp only [mem_indepSets, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨hU, hUi⟩
      obtain ⟨W, hW, rfl⟩ := subset_map_iff.1 hU
      exact ⟨W, ⟨hW, fun u hu w hw => hUi u.1 (mem_map_of_mem e hu) w.1 (mem_map_of_mem e hw)⟩, rfl⟩
    · rintro ⟨W, ⟨hW, hWi⟩, rfl⟩
      refine ⟨map_subset_map.2 hW, fun u hu w hw => ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hu
      obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
      exact hWi y hy z hz
  have := h _ hF'
  rw [hE, card_map, sum_map] at this
  simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using this

/-- An independent set has the constants of `card_indep_le`. -/
theorem localOccupancy_of_indep {G : SimpleGraph V} {T : Finset V} {s : ℕ} (hs : 0 < s)
    (hT : ∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w) : LocalOccupancy G T (2 ^ s + 1) (2 / s) := by
  intro F hF
  have e : indepSets G F = F.powerset := by
    ext U
    rw [mem_indepSets, mem_powerset]
    exact ⟨fun h => h.1, fun h => ⟨h, fun u hu w hw => hT u (hF (h hu)) w (hF (h hw))⟩⟩
  have h1 : (2 : ℚ) * ∑ U ∈ F.powerset, (U.card : ℚ) = F.card * 2 ^ F.card := by
    exact_mod_cast two_mul_sum_card_powerset F
  have h2 : ∑ U ∈ F.powerset, (U.card : ℚ) = F.card * 2 ^ F.card / 2 := by linarith
  have h3 := two_pow_le_add F.card hs
  rw [e, card_powerset, h2]
  push_cast
  linarith

/-- At most `2 ^ (r t) (1 + 2 ^ (-r)) ^ #F` subsets of `F` have fewer than `t` elements. -/
lemma card_filter_card_lt_le (F : Finset V) (r t : ℕ) :
    ((F.powerset.filter fun U => U.card < t).card : ℚ) ≤
      2 ^ (r * t) * (1 / 2 ^ r + 1) ^ F.card := by
  have h := sum_pow_mul_eq_add_pow (1 / 2 ^ r : ℚ) 1 F
  simp only [one_pow, mul_one] at h
  rw [← h, mul_sum, card_eq_sum_ones, Nat.cast_sum]
  refine le_trans (sum_le_sum fun U hU => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => by positivity)
  have h1 : r * U.card ≤ r * t := Nat.mul_le_mul_left r (mem_filter.1 hU).2.le
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h1
  rw [one_div, inv_pow, ← pow_mul, Nat.cast_one, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact h2

lemma add_one_pow_le_two {x : ℚ} {m : ℕ} (h0 : 0 ≤ x) (h : m * x ≤ 1 / 2) (h1 : x ≤ 1) :
    (x + 1) ^ m ≤ 2 := by
  have h2 := one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ -x) m
  have h3 : (x + 1) ^ m * (1 + -x) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have h4 : (0 : ℚ) ≤ (x + 1) ^ m := by positivity
  have h5 : (1 / 2 : ℚ) ≤ (1 + -x) ^ m := by linarith
  nlinarith

/-- **Large independent sets in every part.** Suppose that every `F ⊆ T` contains an independent set
of size at least `#F / q`, and `8 q ≤ 2 ^ r`. If `F ⊆ T` has more than `2 ^ (4 r t)` independent
subsets, then at least half of them have `t` or more elements. -/
theorem localOccupancy_of_hall {G : SimpleGraph V} {T : Finset V} {q r t : ℕ} (hq : 0 < q)
    (hr : 8 * q ≤ 2 ^ r) (ht : 0 < t)
    (hT : ∀ F ⊆ T, ∃ I ⊆ F, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ F.card ≤ q * I.card) :
    LocalOccupancy G T (2 ^ (4 * r * t) + 1) (2 / t) := by
  intro F hF
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  set i : ℚ := ((indepSets G F).card : ℚ) with hi
  have hi0 : 0 ≤ i := by positivity
  have hS0 : 0 ≤ ∑ U ∈ indepSets G F, (U.card : ℚ) := sum_nonneg fun U _ => by positivity
  rcases le_or_gt i (2 ^ (4 * r * t)) with hle | hlt
  · have := mul_nonneg (by positivity : (0 : ℚ) ≤ 2 / t) hS0
    linarith
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by
    rw [h, pow_zero] at hr
    omega
  -- there are at least `2 ^ (#F / q)` independent subsets
  have h2n : (2 : ℚ) ^ F.card ≤ i ^ q := by
    obtain ⟨I, hIF, hIi, hIc⟩ := hT F hF
    have h1 : 2 ^ I.card ≤ (indepSets G F).card := by
      rw [← card_powerset]
      refine card_le_card fun U hU => mem_indepSets.2 ?_
      have hU := mem_powerset.1 hU
      exact ⟨hU.trans hIF, fun u hu w hw => hIi u (hU hu) w (hU hw)⟩
    have h1' : (2 : ℚ) ^ I.card ≤ i := by rw [hi]; exact_mod_cast h1
    calc (2 : ℚ) ^ F.card ≤ 2 ^ (q * I.card) := pow_le_pow_right₀ (by norm_num) hIc
      _ = (2 ^ I.card) ^ q := by rw [mul_comm, pow_mul]
      _ ≤ i ^ q := pow_le_pow_left₀ (by positivity) h1' q
  set Y : ℚ := (1 / 2 ^ r + 1) ^ F.card with hY
  have hY0 : 0 ≤ Y := by positivity
  have hr' : (8 * q : ℚ) ≤ 2 ^ r := by exact_mod_cast hr
  have hY4 : Y ^ 4 ≤ i := by
    have h1 : (1 / 2 ^ r + 1 : ℚ) ^ (4 * q) ≤ 2 := by
      refine add_one_pow_le_two (by positivity) ?_ ?_
      · rw [mul_one_div, div_le_iff₀ (by positivity)]
        push_cast
        linarith
      · rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
    refine (pow_le_pow_iff_left₀ (by positivity) hi0 hq.ne').1 (le_trans ?_ h2n)
    calc (Y ^ 4) ^ q = ((1 / 2 ^ r + 1) ^ (4 * q)) ^ F.card := by
          rw [hY, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ F.card := pow_le_pow_left₀ (by positivity) h1 _
  -- so at most `√i ≤ i / 2` of them have fewer than `t` elements
  set B : ℚ := (((indepSets G F).filter fun U => U.card < t).card : ℚ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hBY : B ≤ 2 ^ (r * t) * Y := by
    refine le_trans ?_ (card_filter_card_lt_le F r t)
    exact Nat.cast_le.2 (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have hB4 : (B ^ 2) ^ 2 ≤ i ^ 2 := by
    calc (B ^ 2) ^ 2 = B ^ 4 := by ring
      _ ≤ (2 ^ (r * t) * Y) ^ 4 := pow_le_pow_left₀ hB0 hBY 4
      _ = 2 ^ (4 * r * t) * Y ^ 4 := by
          rw [mul_pow, ← pow_mul]
          congr 2
          ring
      _ ≤ i * i := mul_le_mul hlt.le hY4 (by positivity) hi0
      _ = i ^ 2 := by ring
  have hB2 : B ^ 2 ≤ i := (pow_le_pow_iff_left₀ (by positivity) hi0 two_ne_zero).1 hB4
  have hi4 : 4 ≤ i := by
    have h1 : 2 ≤ 4 * r * t := by
      have := Nat.mul_pos hr0 ht
      rw [mul_assoc]
      omega
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h1
    norm_num at h2
    linarith
  have hB1 : 2 * B ≤ i := by nlinarith
  have hsplit : i = B + ((indepSets G F).filter fun U => ¬ U.card < t).card := by
    rw [hi, hB]
    exact_mod_cast (card_filter_add_card_filter_not (s := indepSets G F) fun U => U.card < t).symm
  have hbig : (t : ℚ) * ((indepSets G F).filter fun U => ¬ U.card < t).card ≤
      ∑ U ∈ indepSets G F, (U.card : ℚ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun U => ¬ U.card < t) _) fun U _ _ => by positivity)
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun U hU => by exact_mod_cast not_lt.1 (mem_filter.1 hU).2
  have h1 : (t : ℚ) * (i / 2) ≤ ∑ U ∈ indepSets G F, (U.card : ℚ) :=
    (mul_le_mul_of_nonneg_left (by linarith) ht'.le).trans hbig
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 / t)
  have h3 : (2 : ℚ) / t * (t * (i / 2)) = i := by field_simp
  have h4 : (0 : ℚ) ≤ 2 ^ (4 * r * t) := by positivity
  linarith

/-- A proper colouring of `T` with `q` colours gives the hypothesis of `localOccupancy_of_hall`. -/
lemma exists_indep_of_coloring {G : SimpleGraph V} {T : Finset V} {q : ℕ} (hq : 0 < q)
    (c : V → Fin q) (hc : ∀ u ∈ T, ∀ w ∈ T, G.Adj u w → c u ≠ c w) :
    ∀ F ⊆ T, ∃ I ⊆ F, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ F.card ≤ q * I.card := by
  intro F hF
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (Fin q))
    (fun j => (F.filter fun u => c u = j).card) univ_nonempty
  refine ⟨F.filter fun u => c u = j, filter_subset _ _, fun u hu w hw h => ?_, ?_⟩
  · obtain ⟨hu, hu'⟩ := mem_filter.1 hu
    obtain ⟨hw, hw'⟩ := mem_filter.1 hw
    exact hc u (hF hu) w (hF hw) h (hu'.trans hw'.symm)
  · rw [card_eq_sum_card_fiberwise (f := c) (t := univ) fun u _ => mem_coe.2 (mem_univ _)]
    refine (sum_le_card_nsmul _ _ _ fun k _ => hj k (mem_univ k)).trans_eq ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]

/-- `filter_sdiff_eq` for any set `T` of neighbours of `v`: the independent `S ⊆ A` that avoid `E`
and have the part `J` outside `T ∪ {v}` are `J ∪ {v}` and the sets `J ∪ U`, for `U` an independent
set of vertices of `T` without neighbours in `J`. -/
lemma filter_sdiff_eq_image {G : SimpleGraph V} {A T E J : Finset V} {v : V} (hv : v ∈ A)
    (hTA : T ⊆ A) (hTv : ∀ u ∈ T, G.Adj v u) (hEv : ∀ u ∈ E, G.Adj v u ∧ u ∉ T) (hJA : J ⊆ A)
    (hJi : ∀ u ∈ J, ∀ w ∈ J, ¬ G.Adj u w) (hvJ : v ∉ J) (hJT : ∀ u ∈ J, u ∉ T)
    (hJv : ∀ u ∈ J, ¬ G.Adj v u) :
    ((indepSets G A).filter fun S => S ∩ E = ∅).filter (fun S => S \ insert v T = J) =
      insert (insert v J)
        ((indepSets G (T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w)).image (J ∪ ·)) := by
  have hFT : (T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w) ⊆ T := filter_subset _ _
  ext S
  simp only [mem_filter, mem_insert, mem_image, mem_indepSets]
  constructor
  · rintro ⟨⟨⟨hSA, hSi⟩, hSE⟩, hSJ⟩
    have hu : ∀ u, u ∈ J ↔ u ∈ S ∧ u ∉ insert v T := fun u => by rw [← hSJ]; exact mem_sdiff
    by_cases hvS : v ∈ S
    · left
      ext u
      rw [mem_insert, hu, mem_insert]
      constructor
      · intro h
        by_cases huv : u = v
        · exact .inl huv
        · exact .inr ⟨h, not_or.2 ⟨huv, fun hT => hSi v hvS u h (hTv u hT)⟩⟩
      · rintro (rfl | h)
        exacts [hvS, h.1]
    · right
      refine ⟨S ∩ T, ⟨fun u h => ?_, fun u h w h' =>
        hSi u (mem_inter.1 h).1 w (mem_inter.1 h').1⟩, ?_⟩
      · obtain ⟨huS, huT⟩ := mem_inter.1 h
        exact mem_filter.2 ⟨huT, fun w hw => hSi u huS w ((hu w).1 hw).1⟩
      · ext u
        rw [mem_union, hu, mem_inter, mem_insert]
        have : u ∈ S → u ≠ v := fun h e => hvS (e ▸ h)
        tauto
  · rintro (rfl | ⟨U, ⟨hU, hUi⟩, rfl⟩)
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
    · refine ⟨⟨⟨union_subset hJA fun u hu => hTA (hFT (hU hu)), ?_⟩, ?_⟩, ?_⟩
      · intro u hu w hw
        rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hw with hw | hw
        · exact hJi u hu w hw
        · exact fun h => (mem_filter.1 (hU hw)).2 u hu h.symm
        · exact (mem_filter.1 (hU hu)).2 w hw
        · exact hUi u hu w hw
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

/-- **The local count.** Let `T` be a set of neighbours of `v` in `A` with
`LocalOccupancy G T α β`, and `β ≥ 0`. Over all independent `S ⊆ A`, the sum of
`α [v ∈ S] + β #(S ∩ T) + #(S ∩ (N(v) \ T))` is at least the number of these sets. -/
theorem card_indep_le_of_occupancy {G : SimpleGraph V} {A T : Finset V} {v : V} {α β : ℚ}
    (hβ : 0 ≤ β) (hv : v ∈ A) (hT : T ⊆ A.filter (G.Adj v)) (hocc : LocalOccupancy G T α β) :
    ((indepSets G A).card : ℚ) ≤ ∑ S ∈ indepSets G A, (α * (if v ∈ S then 1 else 0) +
      β * (S ∩ T).card + (S ∩ (A.filter (G.Adj v) \ T)).card) := by
  have hα := hocc.nonneg
  set E := A.filter (G.Adj v) \ T with hE
  let g : Finset V → ℚ := fun S => α * (if v ∈ S then 1 else 0) + β * (S ∩ T).card + (S ∩ E).card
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
    have h3 : (0 : ℚ) ≤ α * (if v ∈ S then 1 else 0) + β * (S ∩ T).card := by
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
  let F := T.filter fun u => ∀ w ∈ J, ¬ G.Adj u w
  have hFT : F ⊆ T := filter_subset _ _
  have hUF : ∀ U ∈ indepSets G F, U ⊆ F := fun U hU => (mem_indepSets.1 hU).1
  have hfib : I.filter (fun S => f S = J) = insert (insert v J) ((indepSets G F).image (J ∪ ·)) :=
    filter_sdiff_eq_image hv (fun u hu => (mem_filter.1 (hT hu)).1)
      (fun u hu => (mem_filter.1 (hT hu)).2)
      (fun u hu => ⟨(mem_filter.1 (mem_sdiff.1 hu).1).2, (mem_sdiff.1 hu).2⟩) (hJS.trans hS₀A)
      (fun u hu w hw => hS₀i u (hJS hu) w (hJS hw)) hvJ hJT hJv
  have hinj : Set.InjOn (J ∪ ·) (indepSets G F : Set (Finset V)) := by
    intro U hU U' hU' h
    have hd : ∀ W ∈ indepSets G F, (J ∪ W) ∩ T = W := fun W hW => by
      ext u
      rw [mem_inter, mem_union]
      have h2 := hJT u
      have h3 : u ∈ W → u ∈ T := fun h => hFT (hUF W hW h)
      tauto
    rw [← hd U hU, ← hd U' hU']
    exact congrArg (· ∩ T) h
  have hnot : insert v J ∉ (indepSets G F).image (J ∪ ·) := by
    intro h
    obtain ⟨U, hU, h⟩ := mem_image.1 h
    have : v ∈ J ∪ U := h ▸ mem_insert_self v J
    rcases mem_union.1 this with h | h
    · exact hvJ h
    · exact hvT (hFT (hUF U hU h))
  rw [hfib, card_insert_of_notMem hnot, card_image_of_injOn hinj, sum_insert hnot, sum_image hinj]
  have h1 : α ≤ g (insert v J) := by
    simp only [g, mem_insert_self, if_true, mul_one]
    have : (0 : ℚ) ≤ β * ((insert v J) ∩ T).card + ((insert v J) ∩ E).card := by positivity
    linarith
  have h2 : β * ∑ U ∈ indepSets G F, (U.card : ℚ) ≤ ∑ U ∈ indepSets G F, g (J ∪ U) := by
    rw [mul_sum]
    refine sum_le_sum fun U hU => ?_
    have h3 : (U.card : ℚ) ≤ ((J ∪ U) ∩ T).card := by
      exact_mod_cast card_le_card (subset_inter subset_union_right ((hUF U hU).trans hFT))
    have h4 := mul_le_mul_of_nonneg_left h3 hβ
    have h5 : (0 : ℚ) ≤ α * (if v ∈ J ∪ U then 1 else 0) + ((J ∪ U) ∩ E).card := by
      split_ifs <;> positivity
    simp only [g]
    linarith
  have h3 := hocc F hFT
  push_cast
  linarith

/-- **A uniformly random independent subset of `A`.** Its marginals `p` form a point of the
stable-set polytope that satisfies the averaged form of `card_indep_le_of_occupancy` at every
`v ∈ A`. -/
theorem exists_stab_point_occupancy {G : SimpleGraph V} (A : Finset V) :
    ∃ p ∈ stab G, (∀ u, 0 ≤ p u) ∧ (∀ u ∉ A, p u = 0) ∧
      ∀ v ∈ A, ∀ α β : ℚ, 0 ≤ β → ∀ T ⊆ A.filter (G.Adj v), LocalOccupancy G T α β →
        1 ≤ α * p v + β * ∑ u ∈ T, p u + ∑ u ∈ A.filter (G.Adj v) \ T, p u := by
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
  · intro v hv α β hβ T hT hocc
    have h := card_indep_le_of_occupancy hβ hv hT hocc
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hsum, ← hsum] at h
    have e : α * (q v / I.card) + β * ∑ u ∈ T, q u / I.card +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / I.card = (α * q v + β * ∑ u ∈ T, q u +
          ∑ u ∈ A.filter (G.Adj v) \ T, q u) / I.card := by
      rw [← sum_div, ← sum_div]
      ring
    change 1 ≤ α * (q v / I.card) + β * ∑ u ∈ T, q u / I.card +
        ∑ u ∈ A.filter (G.Adj v) \ T, q u / I.card
    rw [e, one_le_div hI]
    exact h

/-- **The criterion for weights.** Let `x ≥ 0`. For every `v` let `T v` be a set of neighbours of
`v` with `LocalOccupancy G (T v) (α v) (β v)` and `β v ≥ 0`. If
`α x(v) + β x(T v) + x(N(v) \ T v) ≤ a` for every `v`, then `x / a` lies in the stable-set
polytope. -/
theorem div_mem_stab_of_occupancy_sum_le [Fintype V] {G : SimpleGraph V} {x : V → ℚ} {a : ℚ}
    (ha : 0 < a) (h0 : ∀ u, 0 ≤ x u) (T : V → Finset V) (α β : V → ℚ) (hβ : ∀ v, 0 ≤ β v)
    (hT : ∀ v, ∀ u ∈ T v, G.Adj v u) (hocc : ∀ v, LocalOccupancy G (T v) (α v) (β v))
    (hN : ∀ v, α v * x v + β v * ∑ u ∈ T v, x u + ∑ u ∈ univ.filter (G.Adj v) \ T v, x u ≤ a) :
    (fun u => x u / a) ∈ stab G := by
  let c : V → V → ℚ := fun v u => (if u = v then α v else 0) +
    (if u ∈ T v then β v else 0) + if G.Adj v u ∧ u ∉ T v then 1 else 0
  have hc : ∀ v u, 0 ≤ c v u := fun v u => by
    have h1 := (hocc v).nonneg
    have h2 := hβ v
    simp only [c]
    split_ifs <;> positivity
  have hrow : ∀ (A : Finset V) (v : V), v ∈ A → ∀ r : V → ℚ, ∑ u ∈ A, c v u * r u =
      α v * r v + β v * ∑ u ∈ A.filter (· ∈ T v), r u +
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
    obtain ⟨p, hp, hp0, hpA, hp1⟩ := exists_stab_point_occupancy (G := G) A
    refine ⟨p, hp, hp0, hpA, fun v hv => ?_⟩
    rw [hrow A v hv]
    refine hp1 v hv _ _ (hβ v) _ (fun u hu => ?_) ((hocc v).mono fun u hu => (mem_filter.1 hu).2)
    obtain ⟨huA, hu⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨huA, hT v u hu⟩) A (subset_univ _) x a ha.le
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
      have h3 := mul_le_mul_of_nonneg_left h1 (hβ v)
      linarith
  refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr hy
  rw [hxy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

variable [DecidableEq V]

/-- Some set `T` of neighbours of `v` in `G[Z]` and some `α` and `β ≥ 0` satisfy
`LocalOccupancy G T α β` and `(α + β #T + #(N(v) \ T)) δ ≤ a`. -/
def OccupancyRestorable (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  ∃ α β : ℚ, 0 ≤ β ∧ ∃ T ⊆ Z.filter (G.Adj v), LocalOccupancy G T α β ∧
    (α + β * T.card + (Z.filter (G.Adj v) \ T).card) * δ ≤ a

lemma SparseRestorable.occupancyRestorable {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} {v : V}
    (h : SparseRestorable δ a G Z v) : OccupancyRestorable δ a G Z v := by
  obtain ⟨s, hs, T, hT, hTi, hd⟩ := h
  exact ⟨_, _, by positivity, T, hT, localOccupancy_of_indep hs hTi, hd⟩

/-- The condition with the constants of `localOccupancy_of_hall`. -/
lemma OccupancyRestorable.of_hall {δ a : ℚ} {G : SimpleGraph V} {Z T : Finset V} {v : V}
    {q r t : ℕ} (hq : 0 < q) (hr : 8 * q ≤ 2 ^ r) (ht : 0 < t) (hTZ : T ⊆ Z.filter (G.Adj v))
    (hT : ∀ F ⊆ T, ∃ I ⊆ F, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ F.card ≤ q * I.card)
    (hd : (2 ^ (4 * r * t) + 1 + 2 / t * T.card + (Z.filter (G.Adj v) \ T).card) * δ ≤ a) :
    OccupancyRestorable δ a G Z v :=
  ⟨_, _, by positivity, T, hTZ, localOccupancy_of_hall hq hr ht hT, hd⟩

lemma OccupancyRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {Z W : Finset V} {v : V} (hδ : 0 ≤ δ)
    (hZW : Z ⊆ W) (h : OccupancyRestorable δ a G W v) : OccupancyRestorable δ a G Z v := by
  obtain ⟨α, β, hβ, T, hT, hocc, hd⟩ := h
  refine ⟨α, β, hβ, T ∩ Z, fun u hu => ?_, hocc.mono inter_subset_left, le_trans ?_ hd⟩
  · obtain ⟨huT, huZ⟩ := mem_inter.1 hu
    exact mem_filter.2 ⟨huZ, (mem_filter.1 (hT huT)).2⟩
  · have h1 : ((T ∩ Z).card : ℚ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_left
    have h2 : ((Z.filter (G.Adj v) \ (T ∩ Z)).card : ℚ) ≤ (W.filter (G.Adj v) \ T).card := by
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_sdiff, mem_filter, mem_inter] at hu ⊢
      exact ⟨⟨hZW hu.1.1, hu.1.2⟩, fun h => hu.2 ⟨h, hu.1.1⟩⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hβ
    exact mul_le_mul_of_nonneg_right (by linarith) hδ

/-- **All vertices satisfy the occupancy condition.** Then `G[Y]` is `(δ, a)`-clique-tight. The
clique rows are not used. -/
theorem ApproxCliqueTight.of_occupancyRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} (h : ∀ v ∈ Y, OccupancyRestorable δ a G Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 _
  choose α β hβ T hT hocc hd using h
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
  refine div_mem_stab_of_occupancy_sum_le ha h0
    (fun v => univ.filter fun u => u.1 ∈ T v.1 (hY v)) (fun v => α v.1 (hY v))
    (fun v => β v.1 (hY v)) (fun v => hβ _ _) (fun v u hu => ?_) (fun v => ?_) fun v => ?_
  · exact (mem_filter.1 (hT _ _ (mem_filter.1 hu).2)).2
  · exact (hocc v.1 (hY v)).induce fun u hu => (mem_filter.1 hu).2
  · have hδ : 0 ≤ δ := (h0 v).trans (h1 v)
    have e4 := mul_le_mul_of_nonneg_left (h1 v) (hocc v.1 (hY v)).nonneg
    refine le_trans ((add_le_add (add_le_add e4 (mul_le_mul_of_nonneg_left
      (hcard hδ _ (T v.1 (hY v)) fun u hu => (mem_filter.1 hu).2) (hβ _ _)))
      (hcard hδ _ (Y.filter (G.Adj v.1) \ T v.1 (hY v)) fun u hu => ?_)).trans_eq ?_)
      (hd v.1 (hY v))
    · simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨⟨hY u, hu.1⟩, hu.2⟩
    · ring

/-- The vertices of `G[Z]` that fail the occupancy condition. -/
noncomputable def occupancyExcess (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ¬ OccupancyRestorable δ a G Z v

lemma occupancyExcess_subset {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    occupancyExcess δ a G Z ⊆ sparseExcess δ a G Z := fun v hv => by
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨hvZ, fun h => hv h.occupancyRestorable⟩

/-- **A neighbourhood with large independent sets in every part must be large.** If `v` fails the
occupancy condition in `G[Z]`, every set `F` of its neighbours there contains an independent set of
size at least `#F / q`, and `8 q ≤ 2 ^ r`, then `(2 ^ (4 r t) + 1 + 2 #N(v) / t) δ > a` for every
`t ≥ 1`. -/
lemma lt_of_mem_occupancyExcess {G : SimpleGraph V} {δ a : ℚ} {Z : Finset V} {v : V}
    (h : v ∈ occupancyExcess δ a G Z) {q r t : ℕ} (hq : 0 < q) (hr : 8 * q ≤ 2 ^ r) (ht : 0 < t)
    (hT : ∀ F ⊆ Z.filter (G.Adj v), ∃ I ⊆ F, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧
      F.card ≤ q * I.card) :
    a < (2 ^ (4 * r * t) + 1 + 2 / t * (Z.filter (G.Adj v)).card) * δ := by
  refine lt_of_not_ge fun hd => (mem_filter.1 h).2 (.of_hall hq hr ht subset_rfl hT ?_)
  rwa [Finset.sdiff_self, card_empty, Nat.cast_zero, add_zero]

/-- Deleting the vertices that fail the occupancy condition makes `G[Z]` clique-tight up to the
factor `a`. -/
theorem approxCliqueTight_sdiff_occupancyExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) (Z : Finset V) :
    ApproxCliqueTight δ a (G.induce ((Z \ occupancyExcess δ a G Z : Finset V) : Set V)) :=
  .of_occupancyRestorable ha fun v hv => by
    obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
    exact OccupancyRestorable.mono hδ sdiff_subset
      (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩))

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only weightings with much weight on both kinds of failing sites matter.** Let `ε_K / √K → 0`,
`a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every
final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites of total at
least `ε_K m` that puts more than an `η_K`-fraction of it on the sites failing the local Reed
condition, and more than an `η_K`-fraction on the sites failing the occupancy condition. Then some
set `X` of live sites carries at most `η_K` of the weight, and the graph without `X` is
`(b (2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The
hypothesis is open. -/
theorem limsup_le_of_deletion_occupancy {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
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
          ∑ v ∈ occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_sparse hε ha hη hlim halim hηlim (h.mono fun K hK A hA => ?_)
  have hδ : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    · have h1 : (1 : ℚ) / K ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hK)]
        exact_mod_cast hK
      exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB h1 _
  rcases lt_or_ge (η K * ∑ v ∈ P.live, w v) (∑ v ∈ occupancyExcess
    ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v) with h2 | h2
  · exact hM C hC hcard P hP w hw0 hw1 hwB h1 h2
  · exact ⟨_, filter_subset _ _, h2, approxCliqueTight_sdiff_occupancyExcess hδ (ha K) _⟩

end ErdosSwarm.Erdos530Marginal
