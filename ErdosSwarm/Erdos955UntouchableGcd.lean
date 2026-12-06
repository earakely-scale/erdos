import ErdosSwarm.Erdos955Untouchable

/-!
# Untouchable numbers in an exact gcd class

If `M ∣ σ 1 n`, then `n` and its aliquot sum have the same gcd with `M`.
In the class with gcd `d`, write `n = k * d`. The cofactor is coprime to
`M / d`, and `k * s d ≤ s n`. The multiples `k * s d` with such cofactors
occupy `φ(M / d)` residues in a period of length `s d * (M / d)`. The
output class occupies the same number of residues in a period of length `M`.
The exceptional inputs and the even outputs of odd inputs have density zero,
so subtracting the two periodic densities gives the lower bound for untouchables.

At `M = d = 12` this recovers the lower bound `1/48` of Banks and Luca,
*Nonaliquots and Robbins numbers* (2005). The pinned Erdős #418 statement
also records Chen and Zhao's lower bound `0.06`, *Nonaliquot numbers* (2011).
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma Topology

/-- The density of the residues with gcd exactly `d` with the modulus `M`. -/
theorem hasDensity_gcdClass {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) :
    {y : ℕ | M.gcd y = d}.HasDensity (((M / d).totient : ℝ) / M) := by
  have hper : Function.Periodic (fun y : ℕ => M.gcd y = d) M := fun y => by simp
  simpa only [Nat.count_eq_card_filter_range, ← Nat.totient_div_of_dvd hdM] using
    ErdosSwarm.Erdos929.hasDensity_of_periodic hM hper

/-- Cofactors coprime to `q` whose multiple by the positive scale `a` is below `X`. -/
def coprimeCofactorsBelow (q a X : ℕ) : Finset ℕ :=
  (range X).filter (fun k => q.Coprime k ∧ k * a < X)

/-- Multiplication by `a` bijects the admissible cofactors with a gcd class below
the same strict cutoff, including zero exactly when `q = 1` and `X > 0`. -/
theorem card_coprimeCofactorsBelow (q : ℕ) {a : ℕ} (ha : 0 < a) (X : ℕ) :
    (coprimeCofactorsBelow q a X).card =
      ((range X).filter (fun y => (a * q).gcd y = a)).card := by
  unfold coprimeCofactorsBelow
  apply card_bij (fun k _ => a * k)
  · intro k hk
    obtain ⟨_, hcop, hX⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by rwa [mul_comm]),
      by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]⟩
  · intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_left ha h
  · intro y hy
    obtain ⟨hyX, hgy⟩ := mem_filter.mp hy
    have hdy : a ∣ y := hgy ▸ Nat.gcd_dvd_right _ _
    obtain ⟨k, rfl⟩ := hdy
    have hX := mem_range.mp hyX
    rw [Nat.gcd_mul_left, Nat.mul_eq_left ha.ne'] at hgy
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_left k ha).trans_lt hX),
      hgy, by simpa only [mul_comm] using hX⟩, rfl⟩

/-- Outside the divisor-sum exception, the input and output share a gcd with `M`. -/
theorem gcd_s_eq_gcd_of_dvd_sigma_one {M n : ℕ} (hσ : M ∣ σ 1 n) :
    M.gcd (s n) = M.gcd n := by
  rw [sigma_one_eq_s_add] at hσ
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp
      ((Nat.gcd_dvd_left M (s n)).trans hσ))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp
      ((Nat.gcd_dvd_left M n).trans hσ))

/-- Distinct aliquot values in an exact gcd class attained by an even input. -/
def evenAliquotGcdClass (M d : ℕ) : Set ℕ :=
  {y | M.gcd y = d ∧ ∃ n, Even n ∧ s n = y}

open scoped Classical

/-- At every strict cutoff, count possible cofactors for the regular inputs
and count exceptional inputs below `2 * X`. Multiple preimages contribute only
one value to the left hand side. -/
theorem card_evenAliquotGcdClass_lt_le {M d : ℕ} (hM : 0 < M) (hs : 0 < s d) (X : ℕ) :
    ((range X).filter (· ∈ evenAliquotGcdClass M d)).card ≤
      (coprimeCofactorsBelow (M / d) (s d) X).card +
        ((range (2 * X)).filter (fun n => ¬M ∣ σ 1 n)).card := by
  let cofactors := coprimeCofactorsBelow (M / d) (s d) X
  let exceptional := (range (2 * X)).filter (fun n => ¬M ∣ σ 1 n)
  have hcover : (range X).filter (· ∈ evenAliquotGcdClass M d) ⊆
      cofactors.image (fun k => s (k * d)) ∪ exceptional.image s := by
    intro y hy
    obtain ⟨hyX, hgy, n, hn, rfl⟩ := mem_filter.mp hy
    have hX : s n < X := mem_range.mp hyX
    by_cases hσ : M ∣ σ 1 n
    · have hgn : M.gcd n = d := (gcd_s_eq_gcd_of_dvd_sigma_one hσ).symm.trans hgy
      have hkn : n / d * d = n := Nat.div_mul_cancel (hgn ▸ Nat.gcd_dvd_right M n)
      have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n hM)
      rw [hgn] at hcop
      have hkX : n / d * s d < X := (mul_s_le_s_mul (n / d) d).trans_lt (by rwa [hkn])
      apply mem_union_left
      exact mem_image.mpr ⟨n / d, mem_filter.mpr
        ⟨mem_range.mpr ((Nat.le_mul_of_pos_right _ hs).trans_lt hkX), hcop, hkX⟩,
        congrArg s hkn⟩
    · have hnX := (le_two_mul_s_of_even hn).trans_lt
        (Nat.mul_lt_mul_of_pos_left hX (by decide : 0 < 2))
      exact mem_union_right _ (mem_image_of_mem s (mem_filter.mpr ⟨mem_range.mpr hnX, hσ⟩))
  exact (card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

private theorem partialDensity_evenAliquotGcdClass_le {M d : ℕ}
    (hM : 0 < M) (hs : 0 < s d) (X : ℕ) :
    (evenAliquotGcdClass M d).partialDensity Set.univ X ≤
      {y : ℕ | (s d * (M / d)).gcd y = s d}.partialDensity Set.univ X +
        2 * {n : ℕ | ¬M ∣ σ 1 n}.partialDensity Set.univ (2 * X) := by
  have hcard := card_evenAliquotGcdClass_lt_le hM hs X
  rw [card_coprimeCofactorsBelow _ hs] at hcard
  have h := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard) (Nat.cast_nonneg X)
  simpa only [partialDensity_eq_filter, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_add,
    add_div] using h

/-- Lower natural density of the untouchable numbers in one exact gcd class, for
every even abundant divisor of a positive modulus. -/
theorem le_lowerDensity_untouchable_gcdClass {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M)
    (he : Even d) (hab : d < s d) :
    ((M / d).totient : ℝ) / M * (1 - (d : ℝ) / s d) ≤
      {y : ℕ | M.gcd y = d ∧ y.IsUntouchable}.lowerDensity := by
  let q := M / d
  let gcdClass : Set ℕ := {y | M.gcd y = d}
  let untouchable : Set ℕ := {y | M.gcd y = d ∧ y.IsUntouchable}
  let scaledClass : Set ℕ := {y | (s d * q).gcd y = s d}
  let exceptional : Set ℕ := {n | ¬M ∣ σ 1 n}
  let fromOddInputs : Set ℕ := {y | Even y ∧ ∃ n, Odd n ∧ s n = y}
  have hd := Nat.pos_of_dvd_of_pos hdM hM
  have hs := hd.trans hab
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hM hdM) hd
  have hClass : gcdClass.HasDensity ((q.totient : ℝ) / M) := hasDensity_gcdClass hM hdM
  have hScaled : scaledClass.HasDensity ((q.totient : ℝ) / ((s d : ℝ) * q)) := by
    simpa only [Nat.mul_div_cancel_left q hs, Nat.cast_mul] using
      (hasDensity_gcdClass (Nat.mul_pos hs hq) (dvd_mul_right (s d) q))
  have hdouble : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun X => Nat.le_mul_of_pos_left X (by decide : 0 < 2)) tendsto_id
  have hExc : Tendsto (fun X : ℕ => exceptional.partialDensity Set.univ (2 * X)) atTop (𝓝 0) :=
    (hasDensity_zero_not_dvd_sigma_one hM).comp hdouble
  let lower (X : ℕ) := gcdClass.partialDensity Set.univ X - scaledClass.partialDensity Set.univ X -
    2 * exceptional.partialDensity Set.univ (2 * X) - fromOddInputs.partialDensity Set.univ X
  have hLower : Tendsto lower atTop (𝓝 ((q.totient : ℝ) / M - q.totient / ((s d : ℝ) * q))) := by
    simpa only [mul_zero, sub_zero] using
      (((hClass.sub hScaled).sub (hExc.const_mul 2)).sub hasDensity_zero_even_aliquot_of_odd)
  have hcover : gcdClass ⊆ (untouchable ∪ evenAliquotGcdClass M d) ∪ fromOddInputs := by
    intro y hy
    by_cases h : y ∈ Set.range s
    · obtain ⟨n, rfl⟩ := h
      rcases Nat.even_or_odd n with hn | hn
      · exact Or.inl (Or.inr ⟨hy, n, hn, rfl⟩)
      · have hdvd : d ∣ s n := (show M.gcd (s n) = d from hy) ▸ Nat.gcd_dvd_right M (s n)
        exact Or.inr ⟨even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hdvd), n, hn, rfl⟩
    · exact Or.inl (Or.inl ⟨hy, Nat.isUntouchable_iff_sigma.mpr h⟩)
  have hle (X : ℕ) : lower X ≤ untouchable.partialDensity Set.univ X := by
    have hrepr : (evenAliquotGcdClass M d).partialDensity Set.univ X ≤
        scaledClass.partialDensity Set.univ X + 2 * exceptional.partialDensity Set.univ (2 * X) :=
      partialDensity_evenAliquotGcdClass_le hM hs X
    dsimp only [lower]
    linarith only [hrepr, partialDensity_le_add_of_subset_union hcover X,
      partialDensity_le_add_of_subset_union (A := untouchable ∪ evenAliquotGcdClass M d)
        Set.Subset.rfl X]
  calc
    (q.totient : ℝ) / M * (1 - (d : ℝ) / s d) =
        (q.totient : ℝ) / M - q.totient / ((s d : ℝ) * q) := by
      have hprod : (q : ℝ) * d = M := by exact_mod_cast Nat.div_mul_cancel hdM
      rw [← hprod]
      field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hs.ne',
        Nat.cast_ne_zero.mpr hq.ne']
    _ = liminf lower atTop := hLower.liminf_eq.symm
    _ ≤ untouchable.lowerDensity := liminf_le_liminf (.of_forall hle) hLower.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_le atTop (untouchable.partialDensity_le_one Set.univ))

end ErdosSwarm.Erdos955
