import ErdosSwarm.Erdos530Gap103.Data

/-!
# Erdős #530, the 102/103 row: the list of heavy isometries

First paragraph of the proof of the incidence lemma, §2 of
`experiments/erdos530/upper-new-cover/NOTES.md`. For a Sidon seed `S` and outsiders `B₀`,
the isometries `z ↦ ±z + t` sending at least `H` points of `B₀` into `S`, together with
their inverses, form a list of at most `3|B₀|(|S| + |B₀|)/H²` maps. Two distinct isometries
send at most two common points into `S`, so at most the square of that many outsiders are
sent into `S` by two listed maps.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset

theorem mem_hits {S B : Finset ℕ} {g : Bool × ℤ} {x : ℕ} :
    x ∈ hits S B g ↔ x ∈ B ∧ ∃ a ∈ S, iso g x = (a : ℤ) := by
  classical
  simp [hits]

theorem hits_mono {S B B' : Finset ℕ} (h : B ⊆ B') (g : Bool × ℤ) :
    hits S B g ⊆ hits S B' g := fun _ hx =>
  mem_hits.mpr ⟨h (mem_hits.mp hx).1, (mem_hits.mp hx).2⟩

theorem isoInv_isoInv (g : Bool × ℤ) : isoInv (isoInv g) = g := by
  rcases g with ⟨s, t⟩
  cases s <;> simp [isoInv]

theorem isoInv_of_reflection {g : Bool × ℤ} (h : g.1 = true) : isoInv g = g := by
  rcases g with ⟨s, t⟩
  cases s <;> simp_all [isoInv]

theorem iso_isoInv (g : Bool × ℤ) (z : ℤ) : iso (isoInv g) (iso g z) = z := by
  rcases g with ⟨s, t⟩
  cases s <;> simp [isoInv, iso]

/-- Two isometries of the same sign that agree at a point are equal. -/
theorem iso_injective_of_sign {g g' : Bool × ℤ} (h : g.1 = g'.1) {z : ℤ}
    (hz : iso g z = iso g' z) : g = g' := by
  rcases g with ⟨s, t⟩
  rcases g' with ⟨s', t'⟩
  simp only at h
  subst h
  cases s <;> simp_all [iso]

/-- Two isometries of the same sign sending two distinct points into a Sidon set are equal. -/
theorem iso_unique_of_sign {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {g g' : Bool × ℤ}
    (h : g.1 = g'.1) {x y : ℕ} (hxy : x ≠ y) {a a' c c' : ℕ} (ha : a ∈ S) (ha' : a' ∈ S)
    (hc : c ∈ S) (hc' : c' ∈ S) (h1 : iso g x = a) (h2 : iso g y = a') (h3 : iso g' x = c)
    (h4 : iso g' y = c') : g = g' := by
  rcases g with ⟨s, t⟩
  rcases g' with ⟨s', t'⟩
  simp only at h
  subst h
  have key : a + c' = c + a' := by
    cases s <;> simp [iso] at h1 h2 h3 h4 <;> omega
  rcases hsid a (mem_coe.mpr ha) c (mem_coe.mpr hc) c' (mem_coe.mpr hc') a' (mem_coe.mpr ha')
    key with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · cases s <;> simp [iso] at h1 h2 h3 h4 ⊢ <;> omega
  · exfalso
    cases s <;> simp [iso] at h1 h2 h3 h4 <;> omega

/-- Two distinct isometries send at most two common points into a Sidon set. -/
theorem card_hits_inter_le_two {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {g g' : Bool × ℤ}
    (hne : g ≠ g') : (hits S B g ∩ hits S B g').card ≤ 2 := by
  by_contra hcon
  rw [not_le, two_lt_card] at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hcon
  simp only [mem_inter, mem_hits] at hx hy hz
  obtain ⟨⟨-, a₁, ha₁, e₁⟩, -, c₁, hc₁, f₁⟩ := hx
  obtain ⟨⟨-, a₂, ha₂, e₂⟩, -, c₂, hc₂, f₂⟩ := hy
  obtain ⟨⟨-, a₃, ha₃, e₃⟩, -, c₃, hc₃, f₃⟩ := hz
  by_cases hs : g.1 = g'.1
  · exact hne (iso_unique_of_sign hsid hs hxy ha₁ ha₂ hc₁ hc₂ e₁ e₂ f₁ f₂)
  · rcases g with ⟨s, t⟩
    rcases g' with ⟨s', t'⟩
    have k12 : a₁ + c₁ = a₂ + c₂ := by
      cases s <;> cases s' <;> simp [iso] at hs e₁ e₂ f₁ f₂ <;> omega
    have k13 : a₁ + c₁ = a₃ + c₃ := by
      cases s <;> cases s' <;> simp [iso] at hs e₁ e₃ f₁ f₃ <;> omega
    rcases hsid a₁ (mem_coe.mpr ha₁) a₂ (mem_coe.mpr ha₂) c₁ (mem_coe.mpr hc₁) c₂
      (mem_coe.mpr hc₂) k12 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · cases s <;> cases s' <;> simp [iso] at hs e₁ e₂ f₁ f₂ <;> omega
    · rcases hsid a₁ (mem_coe.mpr ha₁) a₃ (mem_coe.mpr ha₃) c₁ (mem_coe.mpr hc₁) c₃
        (mem_coe.mpr hc₃) k13 with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · cases s <;> cases s' <;> simp [iso] at hs e₁ e₃ f₁ f₃ <;> omega
      · cases s <;> cases s' <;> simp [iso] at hs e₂ e₃ f₂ f₃ <;> omega

/-- The additive energy bound: for isometries of one sign, the squares of the numbers of
points of `B` sent into a Sidon set `S` sum to at most `|B|(|S| + |B|)`. -/
theorem sum_card_hits_sq_le {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (s : Bool)
    {T : Finset (Bool × ℤ)} (hT : ∀ g ∈ T, g.1 = s) :
    ∑ g ∈ T, (hits S B g).card ^ 2 ≤ B.card * (S.card + B.card) := by
  classical
  have hc : ∀ g, (hits S B g).card = ∑ x ∈ B, if x ∈ hits S B g then 1 else 0 := by
    intro g
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_hits]
    tauto
  calc ∑ g ∈ T, (hits S B g).card ^ 2
      = ∑ g ∈ T, ∑ x ∈ B, ∑ y ∈ B,
          (if x ∈ hits S B g ∧ y ∈ hits S B g then 1 else 0) := by
        refine sum_congr rfl fun g _ => ?_
        rw [sq, hc g, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ hits S B g <;> by_cases hy : y ∈ hits S B g <;> simp [hx, hy]
    _ = ∑ x ∈ B, ∑ y ∈ B, (T.filter fun g => x ∈ hits S B g ∧ y ∈ hits S B g).card := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [card_filter]
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, ((if x = y then S.card else 0) + 1) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        split_ifs with hxy
        · subst hxy
          refine le_trans ?_ (Nat.le_succ _)
          refine card_le_card_of_injOn (fun g => (iso g x).toNat) ?_ ?_
          · intro g hg
            obtain ⟨-, hgx, -⟩ := mem_filter.mp (mem_coe.mp hg)
            obtain ⟨-, a, ha, e⟩ := mem_hits.mp hgx
            simpa [e] using ha
          · intro g hg g' hg' he
            obtain ⟨hgT, hgx, -⟩ := mem_filter.mp (mem_coe.mp hg)
            obtain ⟨hgT', hgx', -⟩ := mem_filter.mp (mem_coe.mp hg')
            obtain ⟨-, a, ha, e⟩ := mem_hits.mp hgx
            obtain ⟨-, a', ha', e'⟩ := mem_hits.mp hgx'
            simp only [e, e', Int.toNat_natCast] at he
            exact iso_injective_of_sign ((hT g hgT).trans (hT g' hgT').symm)
              (by rw [e, e', he])
        · rw [zero_add, card_le_one]
          intro g hg g' hg'
          obtain ⟨hgT, hgx, hgy⟩ := mem_filter.mp hg
          obtain ⟨hgT', hgx', hgy'⟩ := mem_filter.mp hg'
          obtain ⟨-, a, ha, e⟩ := mem_hits.mp hgx
          obtain ⟨-, a', ha', e2⟩ := mem_hits.mp hgy
          obtain ⟨-, c, hc, e3⟩ := mem_hits.mp hgx'
          obtain ⟨-, c', hc', e4⟩ := mem_hits.mp hgy'
          exact iso_unique_of_sign hsid ((hT g hgT).trans (hT g' hgT').symm) hxy ha ha' hc hc'
            e e2 e3 e4
    _ = B.card * (S.card + B.card) := by
        have : ∀ x ∈ B, ∑ y ∈ B, ((if x = y then S.card else 0) + 1) = S.card + B.card := by
          intro x hx
          rw [sum_add_distrib, sum_ite_eq, if_pos hx]
          simp
        rw [sum_congr rfl this]
        simp

/-- **The heavy list** (§2, first paragraph of the proof). -/
theorem heavy_list {S B₀ : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {H : ℝ} (hH : 0 < H) :
    ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), Z ⊆ B₀ ∧
      (Z.card : ℝ) ≤ (3 * B₀.card * (S.card + B₀.card) / H ^ 2) ^ 2 ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧
      (∀ g ∉ Λ, ((hits S B₀ g).card : ℝ) < H) ∧
      ∀ x ∈ B₀ \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B₀ g → x ∈ hits S B₀ g' → g = g' := by
  classical
  obtain ⟨heavy, hheavy⟩ : ∃ heavy : Bool → Finset (Bool × ℤ), heavy = fun s =>
      ((B₀ ×ˢ S).image fun p : ℕ × ℕ =>
        ((s, if s then (p.2 : ℤ) + p.1 else (p.2 : ℤ) - p.1) : Bool × ℤ)).filter
        fun g => H ≤ ((hits S B₀ g).card : ℝ) := ⟨_, rfl⟩
  have hsign : ∀ s, ∀ g ∈ heavy s, g.1 = s := by
    intro s g hg
    simp only [hheavy, mem_filter, mem_image] at hg
    obtain ⟨⟨p, -, rfl⟩, -⟩ := hg
    rfl
  have hge : ∀ s, ∀ g ∈ heavy s, H ≤ ((hits S B₀ g).card : ℝ) := by
    intro s g hg
    simp only [hheavy, mem_filter] at hg
    exact hg.2
  have hmem : ∀ g : Bool × ℤ, H ≤ ((hits S B₀ g).card : ℝ) → g ∈ heavy g.1 := by
    intro g hg
    have hpos : 0 < (hits S B₀ g).card := by
      have : (0 : ℝ) < (hits S B₀ g).card := hH.trans_le hg
      exact_mod_cast this
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    obtain ⟨hxB, a, ha, e⟩ := mem_hits.mp hx
    simp only [hheavy, mem_filter, mem_image, mem_product]
    refine ⟨⟨(x, a), ⟨hxB, ha⟩, ?_⟩, hg⟩
    rcases g with ⟨s, t⟩
    cases s <;> simp [iso] at e ⊢ <;> omega
  have hcard : ∀ s, ((heavy s).card : ℝ) * H ^ 2 ≤ B₀.card * (S.card + B₀.card) := by
    intro s
    have h := sum_card_hits_sq_le (B := B₀) hsid s (hsign s)
    have h2 : ((heavy s).card : ℝ) * H ^ 2 ≤
        ∑ g ∈ heavy s, ((hits S B₀ g).card : ℝ) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun g hg => ?_
      have := hge s g hg
      gcongr
    exact h2.trans (by exact_mod_cast h)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = heavy true ∪ heavy false ∪ (heavy false).image isoInv := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = B₀.filter fun x =>
      ∃ g ∈ Λ, ∃ g' ∈ Λ, g ≠ g' ∧ x ∈ hits S B₀ g ∧ x ∈ hits S B₀ g' := ⟨_, rfl⟩
  have hΛcard : (Λ.card : ℝ) ≤ 3 * B₀.card * (S.card + B₀.card) / H ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Λ.card ≤ (heavy true).card + (heavy false).card + (heavy false).card := by
      rw [hΛ]
      exact (card_union_le _ _).trans (add_le_add (card_union_le _ _) card_image_le)
    have h1' : (Λ.card : ℝ) ≤
        (heavy true).card + (heavy false).card + (heavy false).card := by exact_mod_cast h1
    nlinarith [hcard true, hcard false, sq_nonneg H]
  have hZle : Z.card ≤ Λ.card ^ 2 := by
    have hsub : Z ⊆ (Λ.powersetCard 2).biUnion fun p =>
        B₀.filter fun x => ∀ g ∈ p, x ∈ hits S B₀ g := by
      intro x hx
      rw [hZ] at hx
      obtain ⟨hxB, g, hg, g', hg', hne, h, h'⟩ := mem_filter.mp hx
      refine mem_biUnion.mpr ⟨{g, g'}, mem_powersetCard.mpr ⟨?_, card_pair hne⟩,
        mem_filter.mpr ⟨hxB, ?_⟩⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hg
        · rw [mem_singleton.mp hk]; exact hg'
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact h
        · rw [mem_singleton.mp hk]; exact h'
    calc Z.card ≤ ∑ p ∈ Λ.powersetCard 2,
          (B₀.filter fun x => ∀ g ∈ p, x ∈ hits S B₀ g).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Λ.powersetCard 2, 2 := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨g, g', hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
          refine le_trans (card_le_card ?_) (card_hits_inter_le_two (B := B₀) hsid hne)
          intro x hx
          have hx' := (mem_filter.mp hx).2
          exact mem_inter.mpr ⟨hx' g (by simp), hx' g' (by simp)⟩
      _ = Λ.card.choose 2 * 2 := by rw [sum_const, card_powersetCard, smul_eq_mul]
      _ ≤ Λ.card ^ 2 := by
          rw [Nat.choose_two_right, sq]
          exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine ⟨Λ, Z, by rw [hZ]; exact filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · calc (Z.card : ℝ) ≤ (Λ.card : ℝ) ^ 2 := by exact_mod_cast hZle
      _ ≤ _ := by gcongr
  · intro g hg
    simp only [hΛ, mem_union, mem_image] at hg ⊢
    rcases hg with (hg | hg) | ⟨h, hh, rfl⟩
    · left; left
      rwa [isoInv_of_reflection (hsign true g hg)]
    · right
      exact ⟨g, hg, rfl⟩
    · left; right
      rwa [isoInv_isoInv]
  · intro g hg
    by_contra hcon
    rw [not_lt] at hcon
    apply hg
    have h := hmem g hcon
    rw [hΛ]
    rcases hb : g.1 with _ | _
    · rw [hb] at h
      exact mem_union_left _ (mem_union_right _ h)
    · rw [hb] at h
      exact mem_union_left _ (mem_union_left _ h)
  · intro x hx g hg g' hg' h h'
    by_contra hne
    refine (mem_sdiff.mp hx).2 ?_
    rw [hZ]
    exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, g, hg, g', hg', hne, h, h'⟩

end ErdosSwarm.Erdos530Gap103
