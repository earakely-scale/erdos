import ErdosSwarm.Erdos530BoxSpan

/-!
# Triple spans on squared-norm levels of the eight-digit box

For primes greater than 98, reduction modulo the prime preserves a nonzero
two-by-two minor of digit differences. Consequently a squared-norm level
has no three collinear points. Slicing a triple's plane by a nonconstant
coordinate bounds its intersection with the level by twice the digit count.
-/

namespace ErdosSwarm.Erdos530LevelSpan

open Finset Erdos530ProjectionMoments
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- A line through two distinct points of an integer squared-norm level
meets that level only at those points. The line equations express the
vanishing of the two-by-two minors at a nonconstant coordinate `i`. -/
private theorem eq_endpoints_of_equal_norm {a b c : ι → ℤ} (i : ι) (hi : b i ≠ a i)
    (hb : ∑ j, b j ^ 2 = ∑ j, a j ^ 2) (hc : ∑ j, c j ^ 2 = ∑ j, a j ^ 2)
    (hline : ∀ j, (b i - a i) * (c j - a j) = (c i - a i) * (b j - a j)) :
    c = a ∨ c = b := by
  let d := b i - a i
  let e := c i - a i
  have hd : d ≠ 0 := sub_ne_zero.mpr hi
  have hpos : 0 < ∑ j, (b j - a j) ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hd⟩
  -- Eliminate the linear terms from the two equalities of squared norms.
  have hsum : e * (e - d) * (∑ j, (b j - a j) ^ 2) = 0 := by
    calc
      _ = ∑ j, e * (e - d) * (b j - a j) ^ 2 := mul_sum _ _ _
      _ = ∑ j, (d ^ 2 * (c j ^ 2 - a j ^ 2) - d * e * (b j ^ 2 - a j ^ 2)) := by
        apply sum_congr rfl
        intro j _
        have heq : d * (c j - a j) = e * (b j - a j) := hline j
        calc
          _ = (d * (c j - a j)) ^ 2 + 2 * d * a j * (d * (c j - a j)) -
              d * e * (b j ^ 2 - a j ^ 2) := by rw [heq]; ring
          _ = _ := by ring
      _ = 0 := by simp only [sum_sub_distrib, ← mul_sum, hb, hc, sub_self, mul_zero]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hpos.ne') with he | he
  · left
    funext j
    have hj : d * (c j - a j) = 0 := (hline j).trans (by change e * _ = 0; rw [he, zero_mul])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hd)
  · right
    funext j
    have hj : d * (c j - a j) = d * (b j - a j) := by
      calc
        _ = e * (b j - a j) := hline j
        _ = _ := by rw [sub_eq_zero.mp he]
    exact sub_left_inj.mp (mul_left_cancel₀ hd hj)

/-- Three distinct points in a modular eight-digit box with common
integer squared norm are noncollinear once the prime exceeds 98. -/
theorem not_collinear_of_digit_level {p : ℕ} [Fact p.Prime] (hp : 98 < p)
    {X T : Finset (ι → ZMod p)} {t : ℕ} (hbox : ∀ x ∈ X, ∀ i, (x i).val < 8)
    (hlevel : ∀ x ∈ X, ∑ i, (x i).val ^ 2 = t) (hT : T ∈ X.powersetCard 3) :
    ¬ Collinear (ZMod p) (T : Set (ι → ZMod p)) := by
  obtain ⟨hTX, hcard⟩ := mem_powersetCard.mp hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  have ha : a ∈ X := hTX (by simp)
  have hb : b ∈ X := hTX (by simp)
  have hc : c ∈ X := hTX (by simp)
  let lift (x : ι → ZMod p) (i : ι) : ℤ := (x i).val
  have hcast (x : ι → ZMod p) (i : ι) : (lift x i : ZMod p) = x i := by simp [lift]
  have hinj : Function.Injective lift := by
    intro x y h
    funext i
    simpa only [hcast] using congrArg (fun n : ℤ => (n : ZMod p)) (congrFun h i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun he => hab.symm (hinj he))
  have hdiff {x y : ι → ZMod p} (hx : x ∈ X) (hy : y ∈ X) (j : ι) :
      |lift x j - lift y j| ≤ 7 := by
    have := hbox x hx j
    have := hbox y hy j
    dsimp only [lift]
    rw [abs_le]
    omega
  intro hcol
  have hmem := hcol.mem_affineSpan_of_mem_of_ne (show a ∈ _ by simp)
    (show b ∈ _ by simp) (show c ∈ _ by simp) hab
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  rw [AffineMap.lineMap_apply_module'] at hu
  have hmod (j : ι) : c j - a j = u * (b j - a j) :=
    sub_eq_iff_eq_add.mpr (congrFun hu j).symm
  have hline (j : ι) : (lift b i - lift a i) * (lift c j - lift a j) =
      (lift c i - lift a i) * (lift b j - lift a j) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ))
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_sub, Int.cast_mul, hcast, hmod]
      ring
    · calc
        _ ≤ |(lift b i - lift a i) * (lift c j - lift a j)| +
            |(lift c i - lift a i) * (lift b j - lift a j)| := abs_sub _ _
        _ ≤ 7 * 7 + 7 * 7 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hdiff hb ha i) (hdiff hc ha j) (abs_nonneg _) (by decide))
            (mul_le_mul (hdiff hc ha i) (hdiff hb ha j) (abs_nonneg _) (by decide))
        _ < (p : ℤ) := by omega
  have heq (x : ι → ZMod p) (hx : x ∈ X) : ∑ j, lift x j ^ 2 = ∑ j, lift a j ^ 2 := by
    dsimp only [lift]
    exact_mod_cast (hlevel x hx).trans (hlevel a ha).symm
  rcases eq_endpoints_of_equal_norm i hi (heq b hb) (heq c hc) hline with h | h
  · exact hac (hinj h).symm
  · exact hbc (hinj h).symm

/-- If every coordinate takes at most `b` values and no three points are
collinear, the span of any triple meets the set in at most `2 * b` points. -/
theorem spanCount_le_two_mul_of_no_collinear {F : Type*} [Field F] [DecidableEq F]
    {X T : Finset (ι → F)} {b : ℕ} (hwidth : ∀ i, (X.image fun x => x i).card ≤ b)
    (hno : ∀ U ∈ X.powersetCard 3, ¬ Collinear F (U : Set (ι → F))) (hT : T ∈ X.powersetCard 3) :
    spanCount F X T ≤ 2 * b := by
  let P := affineSpan F (T : Set (ι → F))
  let Y := X.filter fun x => x ∈ P
  have hcard := (mem_powersetCard.mp hT).2
  have hdim : Module.finrank F P.direction ≤ 2 := by
    rw [show P = affineSpan F (T : Set (ι → F)) from rfl, direction_affineSpan,
      ← @Subtype.range_coe _ (T : Set (ι → F))]
    exact finrank_vectorSpan_range_le F _ ((Fintype.card_coe T).trans hcard)
  obtain ⟨a, b', ha, hb, hab⟩ := one_lt_card_iff.mp (show 1 < T.card by omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  -- Fixing coordinate i cuts the direction space of P down to dimension at most one.
  let D := P.direction ⊓ (LinearMap.proj (R := F) (φ := fun _ : ι => F) i).ker
  have hproper : D < P.direction := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have hv : a - b' ∈ P.direction := P.vsub_mem_direction
      (subset_affineSpan F _ ha) (subset_affineSpan F _ hb)
    have hd : a - b' ∈ D := heq ▸ hv
    exact hi (sub_eq_zero.mp (show a i - b' i = 0 from hd.2))
  have hdimD : Module.finrank F D ≤ 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hproper
    omega
  have hfiber (z : F) : (Y.filter fun x => x i = z).card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨U, hU, hUcard⟩ := exists_subset_card_eq (show 3 ≤ _ from hlarge)
    have hmem {x} (hx : x ∈ U) : (x ∈ X ∧ x ∈ P) ∧ x i = z := by
      simpa only [Y, mem_filter] using hU hx
    apply hno U (mem_powersetCard.mpr ⟨fun _ hx => (hmem hx).1.1, hUcard⟩)
    apply collinear_iff_finrank_le_one.mpr
    apply le_trans (Submodule.finrank_mono (t := D) ?_) hdimD
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨P.vsub_mem_direction (hmem hx).1.2 (hmem hy).1.2, ?_⟩
    exact sub_eq_zero.mpr ((hmem hx).2.trans (hmem hy).2.symm)
  calc
    Y.card ≤ 2 * (Y.image fun x => x i).card := card_le_mul_card_image _ _ fun z _ => hfiber z
    _ ≤ 2 * b := Nat.mul_le_mul_left _ ((card_le_card (image_subset_image (filter_subset _ _))).trans
      (hwidth i))

/-- At primes above 98, each triple span meets a single integer
squared-norm level of the modular eight-digit box in at most 16 points. -/
theorem spanCount_le_16_of_digit_level {p : ℕ} [Fact p.Prime] (hp : 98 < p)
    {X T : Finset (ι → ZMod p)} {t : ℕ} (hbox : ∀ x ∈ X, ∀ i, (x i).val < 8)
    (hlevel : ∀ x ∈ X, ∑ i, (x i).val ^ 2 = t) (hT : T ∈ X.powersetCard 3) :
    spanCount (ZMod p) X T ≤ 16 := by
  apply spanCount_le_two_mul_of_no_collinear (b := 8) _
    (fun _ => not_collinear_of_digit_level hp hbox hlevel) hT
  intro i
  calc
    (X.image fun x => x i).card ≤ (range 8).card := by
      apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective p).injOn
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (hbox x hx i)
    _ = 8 := card_range _

end ErdosSwarm.Erdos530LevelSpan
