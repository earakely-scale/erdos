import ErdosSwarm.Erdos5DifferenceCover

/-!
# Erdős #5: an interval of fixed length in every long window

Let `S` be closed and suppose every nondecreasing list of `k + 1` nonnegative reals has two
entries whose difference lies in `S`. Take a largest finite set `A` of nonnegative reals with
no difference in `S`, shifted so that its elements are at least `1`. Since the complement of
`S` is open, there is `ε > 0` such that moving each element of `A` by at most `ε` keeps every
difference outside `S` and keeps the order. Let `x` lie beyond every element of `A`. Suppose
that for each `a ∈ A` the reflected interval `x - [a - ε, a + ε]` is not contained in `S`.
Then choosing from each interval a point `t` with `x - t ∉ S`, and adjoining `x`, gives an
avoiding set with `|A| + 1` elements, which is impossible. So some whole interval of length
`2ε` lies in `S`, at a bounded distance below `x`.

For the limit points of normalized prime gaps, the hypotheses are the Banks–Freiberg–Maynard
nine-point property and Merikoski's four-point property, taken from Formal Conjectures. Both
are assumed here, not proved. The conclusion strengthens the single point in each window of
`merikoski_bounded_gaps`.
-/

open Set Filter Topology

namespace ErdosSwarm.Erdos5

section

variable {S : Set ℝ} {k : ℕ}

/-- A thickened version of the finite-difference cover: for some `ε > 0` and a finite set `A`
of nonnegative reals, every large `x` has some `a ∈ A` with `[x - a - ε, x - a + ε] ⊆ S`. -/
theorem exists_thick_cover_of_finite_differences (hS : IsClosed S)
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ ε > (0 : ℝ), ∃ (A : Finset ℝ) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ A, 0 ≤ a ∧ a + ε ≤ C) ∧
      ∀ x ≥ C, ∃ a ∈ A, Icc (x - a - ε) (x - a + ε) ⊆ S := by
  classical
  let P (n : ℕ) := ∃ A : Finset ℝ, Spread S A ∧ A.card = n
  have hP0 : P 0 := ⟨∅, by simp [Spread], rfl⟩
  obtain ⟨A₀, hA₀, hcard⟩ : P (Nat.findGreatest P k) :=
    Nat.findGreatest_spec (Nat.zero_le k) hP0
  -- Shift by one, so that small perturbations stay nonnegative.
  set A := A₀.image (· + 1) with hAdef
  have hAcard : A.card = Nat.findGreatest P k := by
    rw [hAdef, Finset.card_image_of_injective _ (add_left_injective 1), hcard]
  have hA1 : ∀ a ∈ A, 1 ≤ a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    linarith [hA₀.1 b hb]
  have hAsep : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∉ S := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    have hd := hA₀.2 a' ha' b' hb' (by linarith)
    rwa [add_sub_add_right_eq_sub]
  -- A uniform margin around every difference of `A`.
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, a < b →
      2 * ε < b - a ∧ ∀ z, |z - (b - a)| ≤ 2 * ε → z ∉ S := by
    refine (Filter.eventually_all_finset A).2 fun a ha =>
      (Filter.eventually_all_finset A).2 fun b hb => ?_
    by_cases hab : a < b
    · obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.mp hS.isOpen_compl (b - a) (hAsep a ha b hb hab)
      have hpos : 0 < min r (b - a) / 2 := half_pos (lt_min hr (sub_pos.mpr hab))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε _
      have h1 : ε < min r (b - a) / 2 := hε
      refine ⟨by linarith [min_le_right r (b - a)], fun z hz => ?_⟩
      have hz' : z ∈ Metric.ball (b - a) r := by
        rw [Metric.mem_ball, Real.dist_eq]
        linarith [min_le_left r (b - a)]
      exact hball hz'
    · exact Filter.Eventually.of_forall fun _ h' => (hab h').elim
  obtain ⟨ε, ⟨hsep, hhalf⟩, hε⟩ :=
    ((hev.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
      self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hε1 : ε < 1 / 2 := hhalf
  set C := (insert 0 A).max' (Finset.insert_nonempty _ _) + 1 with hCdef
  have haC : ∀ a ∈ A, a + 1 ≤ C := fun a ha => by
    have := (insert 0 A).le_max' a (Finset.mem_insert_of_mem ha)
    linarith
  have hC1 : 1 ≤ C := by
    have := (insert 0 A).le_max' 0 (Finset.mem_insert_self _ _)
    linarith
  refine ⟨ε, hε0, A, C, by linarith, fun a ha => ⟨by linarith [hA1 a ha], by
    linarith [haC a ha]⟩, ?_⟩
  intro x hx
  by_contra! hmiss
  have hpick : ∀ a ∈ A, ∃ t, a - ε ≤ t ∧ t ≤ a + ε ∧ x - t ∉ S := by
    intro a ha
    obtain ⟨z, hz, hzS⟩ := Set.not_subset.mp (hmiss a ha)
    exact ⟨x - z, by linarith [hz.2], by linarith [hz.1], by simpa using hzS⟩
  choose! f hf₁ hf₂ hf₃ using hpick
  have hmono : ∀ a ∈ A, ∀ b ∈ A, a < b → f a < f b := by
    intro a ha b hb hab
    linarith [(hsep a ha b hb hab).1, hf₁ b hb, hf₂ a ha]
  have hinj : Set.InjOn f A := by
    intro a ha b hb hfab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hmono a ha b hb hlt).ne hfab
    · exact (hmono b hb a ha hlt).ne' hfab
  have hfx : ∀ a ∈ A, f a < x := fun a ha => by linarith [hf₂ a ha, haC a ha]
  have hxB : x ∉ A.image f := by
    intro hxm
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hxm
    exact (hfx a ha).ne hfa
  have hspread : Spread S (insert x (A.image f)) := by
    constructor
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · linarith
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        linarith [hf₁ a ha, hA1 a ha]
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (lt_irrefl _ hpq).elim
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
          exact ((hfx b hb).not_gt hpq).elim
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hf₃ a ha
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
          have hab : a < b := by
            rcases lt_trichotomy a b with h' | rfl | h'
            · exact h'
            · exact (lt_irrefl _ hpq).elim
            · exact ((hmono b hb a ha h').not_gt hpq).elim
          apply (hsep a ha b hb hab).2
          rw [abs_le]
          constructor <;> linarith [hf₁ a ha, hf₂ a ha, hf₁ b hb, hf₂ b hb]
  have hle := Nat.le_findGreatest (card_le_of_spread h hspread)
    (show P (insert x (A.image f)).card from ⟨_, hspread, rfl⟩)
  rw [Finset.card_insert_of_notMem hxB, Finset.card_image_of_injOn hinj, hAcard] at hle
  omega

/-- If `S` is closed and every nondecreasing list of `k + 1` nonnegative reals has a difference
in `S`, then for some `δ > 0` every window `[T, T + C]` with `T ≥ 0` contains an interval of
length `δ` lying in `S`. -/
theorem exists_uniform_interval_of_finite_differences (hS : IsClosed S)
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ S := by
  obtain ⟨ε, hε, A, C, hC, hA, hcover⟩ := exists_thick_cover_of_finite_differences hS h
  refine ⟨2 * ε, by positivity, C + ε, by linarith, fun T hT => ?_⟩
  obtain ⟨a, ha, hsub⟩ := hcover (T + C) (by linarith)
  obtain ⟨ha0, haC⟩ := hA a ha
  refine ⟨T + C - a - ε, by linarith, by linarith, fun z hz => hsub ⟨?_, ?_⟩⟩
  · linarith [hz.1]
  · linarith [hz.2]

end

/-- Conditional on Merikoski's four-point property, every long window contains an interval of
a fixed positive length made of limit points of normalized prime gaps. -/
theorem uniform_intervals_of_merikoski
    (h : type_of% @_root_.Erdos5.erdos_5.variants.merikoski) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  exists_uniform_interval_of_finite_differences (k := 3)
    _root_.Erdos5.isClosed_limitPointSet (fun β _ hβ => h β hβ)

/-- The same conclusion from the nine-point Banks–Freiberg–Maynard property. -/
theorem uniform_intervals_of_banks_freiberg_maynard
    (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  exists_uniform_interval_of_finite_differences (k := 8) _root_.Erdos5.isClosed_limitPointSet h

end ErdosSwarm.Erdos5
