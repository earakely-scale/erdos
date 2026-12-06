import ErdosSwarm.Erdos955UntouchableGcd

/-!
# Upper densities of iterated aliquot images in an even gcd class

For a fixed modulus `M`, almost every even input has the same gcd with `M` as
its aliquot sum. If that gcd is `d`, scaling the proper divisors of `d` gives
`n * s d ≤ d * s n`. This bounds the input cutoff for each represented value.
Even values reached from odd inputs form a set of density zero.

The resulting upper-density bound applies to the image of any set. Iterating
it gives a geometric bound in each even abundant gcd class.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical Topology

/-- Count distinct values of `s` in an even gcd class below the strict cutoff
`X`. The three terms count possible regular inputs, exceptional inputs, and even
values with an odd preimage. -/
theorem card_gcdClass_image_s_lt_le {M d : ℕ} (hd : 0 < d) (he : Even d)
    (hs : 0 < s d) (A : Set ℕ) (X : ℕ) :
    ((range X).filter (· ∈ {y : ℕ | M.gcd y = d} ∩ s '' A)).card ≤
      ((range ⌈((d : ℝ) / s d) * X⌉₊).filter (· ∈ {n : ℕ | M.gcd n = d} ∩ A)).card +
      ((range (2 * X)).filter (fun n => ¬M ∣ σ 1 n)).card +
      ((range X).filter (fun y => Even y ∧ ∃ n, Odd n ∧ s n = y)).card := by
  let regular := (range ⌈((d : ℝ) / s d) * X⌉₊).filter (· ∈ {n : ℕ | M.gcd n = d} ∩ A)
  let exceptional := (range (2 * X)).filter (fun n => ¬M ∣ σ 1 n)
  let fromOdd := (range X).filter (fun y => Even y ∧ ∃ n, Odd n ∧ s n = y)
  have hcover : (range X).filter (· ∈ {y : ℕ | M.gcd y = d} ∩ s '' A) ⊆
      (regular.image s ∪ exceptional.image s) ∪ fromOdd := by
    intro y hy
    obtain ⟨hyX, hgy, n, hnA, rfl⟩ := mem_filter.mp hy
    have hX : s n < X := mem_range.mp hyX
    rcases Nat.even_or_odd n with hn | hn
    · apply mem_union_left
      by_cases hσ : M ∣ σ 1 n
      · have hgn : M.gcd n = d := (gcd_s_eq_gcd_of_dvd_sigma_one hσ).symm.trans hgy
        obtain ⟨k, hk⟩ : d ∣ n := hgn ▸ Nat.gcd_dvd_right M n
        have hscale : n * s d ≤ d * s n := by
          rw [hk, Nat.mul_assoc]
          exact Nat.mul_le_mul_left d (by simpa only [mul_comm k d] using mul_s_le_s_mul k d)
        have hshort : (n : ℝ) < (d : ℝ) / s d * X := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (Nat.cast_pos.mpr hs)]
          exact_mod_cast hscale.trans_lt (Nat.mul_lt_mul_of_pos_left hX hd)
        apply mem_union_left
        exact mem_image_of_mem s (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hshort), hgn, hnA⟩)
      · have hbound := (le_two_mul_s_of_even hn).trans_lt
          (Nat.mul_lt_mul_of_pos_left hX (by decide : 0 < 2))
        exact mem_union_right _ (mem_image_of_mem s (mem_filter.mpr ⟨mem_range.mpr hbound, hσ⟩))
    · have hdvd : d ∣ s n := (show M.gcd (s n) = d from hgy) ▸ Nat.gcd_dvd_right M (s n)
      exact mem_union_right _ (mem_filter.mpr
        ⟨hyX, even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hdvd), n, hn, rfl⟩)
  have hinputs := (card_union_le (regular.image s) (exceptional.image s)).trans
    (Nat.add_le_add card_image_le card_image_le)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right hinputs _))

private theorem partialDensity_mul_cutoff (S : Set ℕ) (X : ℕ) [DecidablePred (· ∈ S)] :
    S.partialDensity Set.univ X * X = (((range X).filter (· ∈ S)).card : ℝ) := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  · rw [partialDensity_eq_filter, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hX)]

/-- In an even gcd class, taking the aliquot image of an arbitrary set
multiplies its upper natural density by at most `d / s d`. -/
theorem upperDensity_gcdClass_image_s_le {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M)
    (he : Even d) (hs : 0 < s d) (A : Set ℕ) :
    ({y : ℕ | M.gcd y = d} ∩ s '' A).upperDensity ≤
      (d : ℝ) / s d * ({y : ℕ | M.gcd y = d} ∩ A).upperDensity := by
  let C := {y : ℕ | M.gcd y = d}
  let E := {n : ℕ | ¬M ∣ σ 1 n}
  let O := {y : ℕ | Even y ∧ ∃ n, Odd n ∧ s n = y}
  let r := (d : ℝ) / s d
  let Y (X : ℕ) := ⌈r * X⌉₊
  have hd := Nat.pos_of_dvd_of_pos hdM hM
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hs)
  have hY : Tendsto Y atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hratio : Tendsto (fun X : ℕ => (Y X : ℝ) / X) atTop (𝓝 r) :=
    (tendsto_nat_ceil_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop
  have hdouble : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun X => Nat.le_mul_of_pos_left X (by decide : 0 < 2)) tendsto_id
  have hE : Tendsto (fun X : ℕ => E.partialDensity Set.univ (2 * X)) atTop (𝓝 0) :=
    (hasDensity_zero_not_dvd_sigma_one hM).comp hdouble
  have hcount (X : ℕ) :
      (C ∩ s '' A).partialDensity Set.univ X * X ≤
      (C ∩ A).partialDensity Set.univ (Y X) * (Y X) +
        E.partialDensity Set.univ (2 * X) * (2 * X : ℕ) + O.partialDensity Set.univ X * X := by
    simp only [partialDensity_mul_cutoff, C, E, O, Y, r, Set.mem_ofPred_eq]
    exact_mod_cast card_gcdClass_image_s_lt_le (M := M) hd he hs A X
  change (C ∩ s '' A).upperDensity ≤ r * (C ∩ A).upperDensity
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  -- At the scaled cutoff the input proportion is eventually below `b / r`.
  have hab : (C ∩ A).upperDensity < b / r := (lt_div_iff₀ hr).mpr (by rwa [mul_comm])
  have hA := hY.eventually (eventually_lt_of_limsup_lt hab
    (isBoundedUnder_of ⟨1, (C ∩ A).partialDensity_le_one Set.univ⟩))
  have hlim : Tendsto (fun X : ℕ => (b / r) * ((Y X : ℝ) / X) +
      2 * E.partialDensity Set.univ (2 * X) + O.partialDensity Set.univ X) atTop (𝓝 b) := by
    simpa only [div_mul_cancel₀ _ hr.ne', mul_zero, add_zero] using
      (((hratio.const_mul (b / r)).add (hE.const_mul 2)).add hasDensity_zero_even_aliquot_of_odd)
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x := 0) fun X => by positivity)
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  filter_upwards [hA, eventually_gt_atTop (0 : ℕ)] with X hAX hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  apply (mul_le_mul_iff_left₀ hXpos).mp
  calc
    _ ≤ _ := hcount X
    _ ≤ (b / r) * (Y X) +
        E.partialDensity Set.univ (2 * X) * (2 * X : ℕ) + O.partialDensity Set.univ X * X := by
      gcongr
    _ = _ := by push_cast; field_simp

/-- The upper density of the range of the `k`th aliquot iterate in a fixed even
gcd class. For an abundant divisor the bound tends geometrically to zero. -/
theorem upperDensity_gcdClass_range_iterate_s_le {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M)
    (he : Even d) (hs : 0 < s d) (k : ℕ) :
    ({y : ℕ | M.gcd y = d} ∩ Set.range (s^[k])).upperDensity ≤
      ((M / d).totient : ℝ) / M * ((d : ℝ) / s d) ^ k := by
  induction k with
  | zero =>
    simpa only [Function.iterate_zero, Set.range_id, Set.inter_univ, Set.upperDensity,
      pow_zero, mul_one] using
      (hasDensity_gcdClass hM hdM).limsup_eq.le
  | succ k ih =>
    rw [Function.iterate_succ', Set.range_comp]
    calc
      _ ≤ _ := upperDensity_gcdClass_image_s_le hM hdM he hs (Set.range (s^[k]))
      _ ≤ (d : ℝ) / s d * (((M / d).totient : ℝ) / M * ((d : ℝ) / s d) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

end ErdosSwarm.Erdos955
