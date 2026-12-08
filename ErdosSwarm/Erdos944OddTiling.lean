import ErdosSwarm.Erdos944Odd

/-!
# Four-site tiles in the odd circulant for Erdős #944

`Odd.puncture_colorable` colors the punctured cycle using the period-sixteen tiling by
translates of `{0, 1, 8, 9}` and `{0, 3, 8, 11}`. For `m ≥ 7`, the puncture has `4 * m`
sites and every independent set has at most four, so each of the `m` colors occurs
exactly four times. When `m` is odd, the shapes of all independent four-sets can be
read modulo 29 by lifting the displacements from one site to integers between −11 and 11.
-/

namespace ErdosSwarm.Erdos944

private theorem colorClass_image_indep {m : ℕ} {v : OddSite m}
    (c : ((oddGraph m).induce {v}ᶜ).Coloring (Fin m)) (i : Fin m) :
    (oddGraph m).IsIndepSet (Subtype.val '' c.colorClass i) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ h
  exact c.not_adj_of_mem_colorClass ha hb h

/-- Every color in an `m`-coloring of a vertex deletion occurs exactly four times. -/
theorem odd_puncture_colorClass_ncard {m : ℕ} (hm : 7 ≤ m) (v : OddSite m)
    (c : ((oddGraph m).induce {v}ᶜ).Coloring (Fin m)) (i : Fin m) :
    (c.colorClass i).ncard = 4 := by
  classical
  let fiber (j : Fin m) := Finset.univ.filter fun x => c x = j
  have hset (j : Fin m) : (fiber j : Set _) = c.colorClass j := by
    ext x
    simp [fiber, SimpleGraph.Coloring.colorClass]
  have hle (j : Fin m) : (fiber j).card ≤ 4 := by
    let e := Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (OddSite m)))
    have hind : (oddGraph m).IsIndepSet ((fiber j).map e : Finset _) := by
      simpa only [Finset.coe_map, hset, e, Function.Embedding.coe_subtype]
        using colorClass_image_indep c j
    simpa using odd_card_le_four_of_indep hm _ hind
  have hsum : (∑ j, (fiber j).card) = ∑ _j : Fin m, 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ) (fun x _ => Finset.mem_univ (c x))]
    rw [Finset.card_univ, Fintype.card_compl_set]
    simp [OddSite, Odd.Site, ZMod.card, Nat.mul_comm]
  rw [← hset, Set.ncard_coe_finset]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)

private theorem step_bounds : ∀ a ∈ Odd.signedSteps, -11 ≤ a ∧ a ≤ 11 := by decide

/-- For larger odd parameters a relation between three signed steps already holds in ℤ,
so it also holds on the smallest cycle, of length 29. -/
private theorem near_offsets_at_seven {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) (u : OddSite m)
    {a b : ℤ} (ha : a ∈ Odd.signedSteps) (hb : b ∈ Odd.signedSteps)
    (h : OddNear m (u + (a : OddSite m)) (u + (b : OddSite m))) :
    OddNear 7 (a : OddSite 7) (b : OddSite 7) := by
  by_cases hseven : m = 7
  · subst m
    simpa only [OddNear, Odd.Near, add_sub_add_left_eq_sub] using h
  have hlarge : 9 ≤ m := by
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨d, hd, he⟩ := Odd.near_iff.mp h
  have heq : ((b - a : ℤ) : OddSite m) = d := by
    simpa only [Int.cast_sub, add_sub_add_left_eq_sub] using he
  have habs : |d - (b - a)| < ((4 * m + 1 : ℕ) : ℤ) := by
    have := step_bounds a ha
    have := step_bounds b hb
    have := step_bounds d hd
    rw [abs_lt]
    push_cast
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq) habs
  exact Odd.near_iff.mpr ⟨d, hd, by rw [show d = b - a by omega, Int.cast_sub]⟩

/-- The four displacements in a tile, seen from any one of its sites. -/
private theorem shapes_at_29 :
    ∀ D ∈ Odd.signedSteps.powersetCard 4, 0 ∈ D →
      (∀ a ∈ D, ∀ b ∈ D, OddNear 7 (a : OddSite 7) (b : OddSite 7)) →
      ∃ t ∈ Odd.signedSteps,
        D = {t, t + 1, t + 8, t + 9} ∨ D = {t, t + 3, t + 8, t + 11} := by
  decide +kernel

/-- Every independent set of four sites is a translate of one of the two tile shapes. -/
theorem odd_four_site_shape {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m)
    {S : Set (OddSite m)} (hind : (oddGraph m).IsIndepSet S) (hcard : S.ncard = 4) :
    ∃ t : OddSite m, S = {t, t + 1, t + 8, t + 9} ∨ S = {t, t + 3, t + 8, t + 11} := by
  classical
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
  have near {x y : OddSite m} (hx : x ∈ S) (hy : y ∈ S) : OddNear m x y := by
    by_contra h
    have hadj : (oddGraph m).Adj x y := h
    exact hind hx hy hadj.ne hadj
  let site (d : ℤ) : OddSite m := u + (d : OddSite m)
  let D := Odd.signedSteps.filter fun d => site d ∈ S
  have hsub : D ⊆ Odd.signedSteps := Finset.filter_subset _ _
  have hmap : (D.image site : Set (OddSite m)) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hd).2
    · intro hx
      obtain ⟨d, hd, he⟩ := Odd.near_iff.mp (near hu hx)
      have he' : site d = x := by dsimp [site]; linear_combination -he
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, he' ▸ hx⟩, he'⟩
  have hinj : Set.InjOn site (D : Set ℤ) := by
    intro a ha b hb hab
    have he : (a : OddSite m) = b := add_left_cancel hab
    have ha' := step_bounds a (hsub ha)
    have hb' := step_bounds b (hsub hb)
    have hz := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
      (show |b - a| < ((4 * m + 1 : ℕ) : ℤ) by rw [abs_lt]; push_cast; omega)
    omega
  have hDcard : D.card = 4 := by
    rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, hmap, hcard]
  have h0 : 0 ∈ D := Finset.mem_filter.mpr ⟨by decide, by simpa [site] using hu⟩
  obtain ⟨t, _, hA | hB⟩ := shapes_at_29 D (Finset.mem_powersetCard.mpr ⟨hsub, hDcard⟩) h0
    (fun a ha b hb => near_offsets_at_seven hm hodd u (hsub ha) (hsub hb)
      (near (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2))
  · exact ⟨site t, Or.inl (by rw [← hmap, hA]; simp [site, add_assoc])⟩
  · exact ⟨site t, Or.inr (by rw [← hmap, hB]; simp [site, add_assoc])⟩

/-- After deleting any vertex, the period-sixteen coloring partitions the other sites into
translates of `{0, 1, 8, 9}` and `{0, 3, 8, 11}`. -/
theorem odd_puncture_tiling {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) (v : OddSite m) :
    ∃ c : ((oddGraph m).induce {v}ᶜ).Coloring (Fin m), ∀ i, ∃ t : OddSite m,
      Subtype.val '' c.colorClass i = {t, t + 1, t + 8, t + 9} ∨
      Subtype.val '' c.colorClass i = {t, t + 3, t + 8, t + 11} := by
  obtain ⟨c⟩ := Odd.puncture_colorable hodd v
  refine ⟨c, fun i => odd_four_site_shape hm hodd (colorClass_image_indep c i) ?_⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, odd_puncture_colorClass_ncard hm]

/-- For odd `m ≥ 7`, the circulant has chromatic number `m + 1`. Every vertex is critical
and deleting a single edge preserves the chromatic number. -/
theorem oddGraph_isErdos944 {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    Erdos944.SimpleGraph.IsErdos944 (oddGraph m) (m + 1) 1 :=
  isErdos944_one_of_indep (oddGraph m) 4 m (ZMod.card _) (odd_card_le_four_of_indep_deleteEdge hm)
    (Odd.puncture_colorable hodd)

end ErdosSwarm.Erdos944
