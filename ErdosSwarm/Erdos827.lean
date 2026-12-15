import FormalConjectures.ErdosProblems.«827»

/-!
# Erdős Problem 827: `n 4 ≤ 9`

Formal Conjectures states `erdos_827.variants.n_four_le` (Martínez and Roldán-Pensado,
Theorem 1.2): every 9 points of the plane in general position contain 4 points whose four
triples lie on circles of pairwise different radii.

The proof is a counting argument; only "no four concyclic" is used.

* `center_unique`: three distinct points lie on at most one circle.
* `third_center`: if `a ≠ b`, at most two points are at the same distance `r` from both.
* `partner`: fix a pair `{a, b}` and a third point `x`. At most one further point `y` makes
  `{x, a, b}` and `{y, a, b}` lie on circles of the same radius. The two centres are distinct
  (no four concyclic), so they are the two points at distance `r` from `a` and `b`; a second
  partner `y'` would lie with `a, b, y` on the second circle.
* So at each pair `p` the bad pairs `e = {x, y}` (`badPairs`) are pairwise disjoint subsets of
  the 7 other points, and there are at most 3 of them (`card_badPairs`).
* Every 4-set without distinct circumradii is `p ∪ e` for some pair `p` and some `e` in
  `badPairs X p` (`mem_cover`). Counting, `C(9, 4) = 126 > 36 · 3 = 108`.
-/

namespace ErdosSwarm.Erdos827

open _root_.Erdos827 EuclideanGeometry Finset

/-- Three distinct points lie on at most one circle (equal centres). -/
lemma center_unique {a b c o o' : ℝ²} {r r' : ℝ} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r)
    (ha' : dist a o' = r') (hb' : dist b o' = r') (hc' : dist c o' = r') : o = o' := by
  by_contra h
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin h hab
    ha hb hc ha' hb' hc' with h | h
  · exact hca h
  · exact hcb h

/-- If `a ≠ b`, at most two points are at the same distance `r` from both `a` and `b`. -/
lemma third_center {a b o₁ o₂ o₃ : ℝ²} {r : ℝ} (hab : a ≠ b) (h12 : o₁ ≠ o₂)
    (h1a : dist a o₁ = r) (h1b : dist b o₁ = r) (h2a : dist a o₂ = r) (h2b : dist b o₂ = r)
    (h3a : dist a o₃ = r) (h3b : dist b o₃ = r) : o₃ = o₁ ∨ o₃ = o₂ := by
  rw [dist_comm] at h1a h1b h2a h2b h3a h3b
  exact eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hab h12
    h1a h2a h3a h1b h2b h3b

/-- Four distinct points of a set with no four concyclic points are not on one circle. -/
lemma not_four {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a b c d o : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha' : dist a o = r) (hb' : dist b o = r) (hc' : dist c o = r) (hd' : dist d o = r) :
    False := by
  apply hX ({a, b, c, d} : Set ℝ²)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simpa
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  · refine ⟨o, r, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- At a fixed pair `{a, b}`, a point `x` has at most one partner `y` with `{x, a, b}` and
`{y, a, b}` on circles of the same radius. -/
lemma partner {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a b x y y' : ℝ²}
    {r r' : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hy' : y' ∈ X)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hy'a : y' ≠ a) (hy'b : y' ≠ b) (hxy : x ≠ y) (hxy' : x ≠ y')
    (h1 : OnCircleOfRadius {x, a, b} r) (h2 : OnCircleOfRadius {y, a, b} r)
    (h3 : OnCircleOfRadius {x, a, b} r') (h4 : OnCircleOfRadius {y', a, b} r') : y = y' := by
  obtain ⟨o₁, h₁⟩ := h1
  obtain ⟨o₂, h₂⟩ := h2
  obtain ⟨o₃, h₃⟩ := h3
  obtain ⟨o₄, h₄⟩ := h4
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h₁ h₂ h₃ h₄
  obtain ⟨h1x, h1a, h1b⟩ := h₁
  obtain ⟨h2y, h2a, h2b⟩ := h₂
  obtain ⟨h3x, h3a, h3b⟩ := h₃
  obtain ⟨h4y, h4a, h4b⟩ := h₄
  have e13 : o₁ = o₃ := center_unique hab hxa hxb h1a h1b h1x h3a h3b h3x
  subst e13
  have err : r' = r := h3a.symm.trans h1a
  subst err
  have h12 : o₁ ≠ o₂ := by
    rintro rfl
    exact not_four hX ha hb hx hy hab (Ne.symm hxa) (Ne.symm hya) (Ne.symm hxb) (Ne.symm hyb)
      hxy h1a h1b h1x h2y
  have h14 : o₁ ≠ o₄ := by
    rintro rfl
    exact not_four hX ha hb hx hy' hab (Ne.symm hxa) (Ne.symm hy'a) (Ne.symm hxb) (Ne.symm hy'b)
      hxy' h1a h1b h1x h4y
  rcases third_center hab h12 h1a h1b h2a h2b h4a h4b with h | h
  · exact absurd h.symm h14
  · subst h
    by_contra hne
    exact not_four hX ha hb hy hy' hab (Ne.symm hya) (Ne.symm hy'a) (Ne.symm hyb) (Ne.symm hy'b)
      hne h2a h2b h2y h4y

open Classical in
/-- The bad pairs at `p`: 2-sets `e` of the other points of `X` whose two points `c, d` make
`insert c p` and `insert d p` lie on circles of the same radius. -/
noncomputable def badPairs (X p : Finset ℝ²) : Finset (Finset ℝ²) :=
  ((X \ p).powersetCard 2).filter fun e => ∃ r : ℝ, ∃ c ∈ e, ∃ d ∈ e, c ≠ d ∧
    OnCircleOfRadius (insert c p) r ∧ OnCircleOfRadius (insert d p) r

/-- A bad pair through `x` is `{x, y}` for a partner `y` of `x`. -/
lemma partner_of_mem {X p e : Finset ℝ²} {x : ℝ²} (he : e ∈ badPairs X p) (hx : x ∈ e) :
    e ⊆ X \ p ∧ ∃ y, y ≠ x ∧ e = {x, y} ∧
      ∃ r : ℝ, OnCircleOfRadius (insert x p) r ∧ OnCircleOfRadius (insert y p) r := by
  classical
  simp only [badPairs, Finset.mem_filter, Finset.mem_powersetCard] at he
  obtain ⟨⟨hsub, hcard⟩, r, c, hc, d, hd, hcd, h1, h2⟩ := he
  refine ⟨hsub, ?_⟩
  have hecd : e = {c, d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [hcard, Finset.card_pair hcd]
  rw [hecd] at hx ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨d, Ne.symm hcd, rfl, r, h1, h2⟩
  · exact ⟨c, hcd, Finset.pair_comm _ _, r, h2, h1⟩

/-- At a pair `p ⊆ X`, the bad pairs are pairwise disjoint, so twice their number is at most
the number of the other points. -/
lemma card_badPairs {X p : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) (hpX : p ⊆ X)
    (hp : p.card = 2) : 2 * (badPairs X p).card ≤ (X \ p).card := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp
  have ha : a ∈ X := hpX (by simp)
  have hb : b ∈ X := hpX (by simp)
  have hdisj : ((badPairs X {a, b} : Finset (Finset ℝ²)) : Set (Finset ℝ²)).PairwiseDisjoint
      id := by
    intro e he e' he' hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hxe hxe'
    obtain ⟨hsub, y, hyx, rfl, r, h1, h2⟩ := partner_of_mem he hxe
    obtain ⟨hsub', y', hy'x, rfl, r', h3, h4⟩ := partner_of_mem he' hxe'
    have hx' := hsub (by simp : x ∈ ({x, y} : Finset ℝ²))
    have hy := hsub (by simp : y ∈ ({x, y} : Finset ℝ²))
    have hy' := hsub' (by simp : y' ∈ ({x, y'} : Finset ℝ²))
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx' hy hy'
    have := partner hX ha hb hx'.1 hy.1 hy'.1 hab hx'.2.1 hx'.2.2 hy.2.1 hy.2.2 hy'.2.1 hy'.2.2
      (Ne.symm hyx) (Ne.symm hy'x) h1 h2 h3 h4
    exact hne (by rw [this])
  have hU := Finset.card_biUnion hdisj
  have hsum : ∑ e ∈ badPairs X {a, b}, (id e).card = ∑ _e ∈ badPairs X {a, b}, 2 := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [badPairs, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact he.1.2
  rw [hsum, Finset.sum_const, smul_eq_mul] at hU
  have hle : ((badPairs X {a, b}).biUnion id).card ≤ (X \ {a, b}).card := by
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_biUnion, id] at hz
    obtain ⟨e, he, hze⟩ := hz
    simp only [badPairs, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact he.1.1 hze
  omega

/-- A 4-subset without distinct circumradii is `p ∪ e` for a pair `p ⊆ X` and a bad pair `e`
at `p`. -/
lemma mem_cover {X Y : Finset ℝ²} (hYX : Y ⊆ X) (hY : Y.card = 4)
    (hbad : ¬ HasDistinctCircumradii Y) :
    ∃ p ∈ X.powersetCard 2, ∃ e ∈ badPairs X p, p ∪ e = Y := by
  classical
  simp only [HasDistinctCircumradii, not_forall, not_not, exists_prop] at hbad
  obtain ⟨T, hT, T', hT', hT3, hT'3, hne, r, h1, h2⟩ := hbad
  set p := T ∩ T' with hp_def
  have hpT : p ⊆ T := Finset.inter_subset_left
  have hpT' : p ⊆ T' := Finset.inter_subset_right
  have hunion : (T ∪ T').card ≤ 4 := hY ▸ Finset.card_le_card (Finset.union_subset hT hT')
  have hui : (T ∪ T').card + p.card = T.card + T'.card := Finset.card_union_add_card_inter T T'
  have hp2 : p.card = 2 := by
    have hlt : p.card < 3 := by
      by_contra hge
      rw [not_lt] at hge
      have e1 : p = T := Finset.eq_of_subset_of_card_le hpT (by omega)
      have e2 : p = T' := Finset.eq_of_subset_of_card_le hpT' (by omega)
      exact hne (e1.symm.trans e2)
    omega
  have hc1 : (T \ p).card = 1 := by rw [Finset.card_sdiff_of_subset hpT]; omega
  have hd1 : (T' \ p).card = 1 := by rw [Finset.card_sdiff_of_subset hpT']; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hd1
  have hcT : c ∈ T \ p := by rw [hc]; simp
  have hdT' : d ∈ T' \ p := by rw [hd]; simp
  rw [Finset.mem_sdiff] at hcT hdT'
  have hTeq : T = insert c p := by
    rw [← Finset.sdiff_union_of_subset hpT, hc]; rfl
  have hT'eq : T' = insert d p := by
    rw [← Finset.sdiff_union_of_subset hpT', hd]; rfl
  have hcd : c ≠ d := by
    rintro rfl
    exact hcT.2 (Finset.mem_inter.2 ⟨hcT.1, hdT'.1⟩)
  refine ⟨p, ?_, {c, d}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    exact ⟨hpT.trans (hT.trans hYX), hp2⟩
  · simp only [badPairs, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair hcd⟩, r, c, by simp, d, by simp, hcd, hTeq ▸ h1, hT'eq ▸ h2⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_sdiff.2 ⟨hYX (hT hcT.1), hcT.2⟩
    · exact Finset.mem_sdiff.2 ⟨hYX (hT' hdT'.1), hdT'.2⟩
  · apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset (hpT.trans hT)
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hT hcT.1
      · exact hT' hdT'.1
    · rw [Finset.card_union_of_disjoint, hp2, Finset.card_pair hcd, hY]
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact hcT.2 hz
      · exact hdT'.2 hz

/-- **Erdős #827, `n 4 ≤ 9`** (Martínez and Roldán-Pensado, Theorem 1.2). -/
theorem n_four_le : n 4 ≤ 9 := by
  classical
  apply n_le
  intro X hX hgp
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsub : X.powersetCard 4 ⊆
      (X.powersetCard 2).biUnion (fun p => (badPairs X p).image (p ∪ ·)) := by
    intro Y hY
    rw [Finset.mem_powersetCard] at hY
    obtain ⟨p, hp, e, he, rfl⟩ := mem_cover hY.1 hY.2 (hcon Y hY.1 hY.2)
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨e, he, rfl⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_biUnion_le (s := X.powersetCard 2)
    (t := fun p => (badPairs X p).image (p ∪ ·)))
  have h3 : ∑ p ∈ X.powersetCard 2, ((badPairs X p).image (p ∪ ·)).card ≤
      ∑ _p ∈ X.powersetCard 2, 3 := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_powersetCard] at hp
    have h4 := card_badPairs hgp.2 hp.1 hp.2
    rw [Finset.card_sdiff_of_subset hp.1, hX, hp.2] at h4
    have h5 := Finset.card_image_le (s := badPairs X p) (f := (p ∪ ·))
    omega
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hX] at h3
  rw [Finset.card_powersetCard, hX] at h1
  have e94 : Nat.choose 9 4 = 126 := by decide
  have e92 : Nat.choose 9 2 = 36 := by decide
  omega

end ErdosSwarm.Erdos827

