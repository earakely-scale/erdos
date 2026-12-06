import ErdosSwarm.Erdos955PeriodicMultiples
import ErdosSwarm.Erdos955PersistentRange

/-!
# Persistent aliquot values among the multiples of an even perfect or abundant number

Fix a positive even `d ≤ s d` and a primorial `Q`. Partition the multiples of `d`
by their gcd with `d * Q`. Every gcd greater than `d` is an abundant multiple of
`d`, so the persistent range has density zero in each of these finitely many
classes. The remaining class has density `φ(Q)/(d*Q)`, which can be made
arbitrarily small. Applying this to 6, 20, 28 and 70 shows that the integers
missing from some finite iterate range have lower natural density at least `47/210`.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)

/-- A set meeting each of finitely many sets in density zero also meets their
union in density zero. -/
private theorem hasDensity_zero_inter_biUnion {A : Set ℕ} (D : Finset ℕ) (C : ℕ → Set ℕ)
    (h : ∀ e ∈ D, (A ∩ C e).HasDensity 0) : (A ∩ ⋃ e ∈ D, C e).HasDensity 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    rw [set_biUnion_insert, Set.inter_union_distrib_left]
    apply hasDensity_of_agree_off (ih fun j hj => h j (mem_insert_of_mem hj))
      (h e (mem_insert_self e D))
    exact fun _ hn => or_iff_right hn

/-- If a set meets the multiples of each even abundant number in density zero,
the same holds for the multiples of every positive even `d` with `d ≤ s d`. -/
theorem hasDensity_zero_inter_multiples_of_nondeficient {A : Set ℕ}
    (hA : ∀ e : ℕ, 0 < e → Even e → e < s e → (A ∩ {n : ℕ | e ∣ n}).HasDensity 0)
    {d : ℕ} (hd : 0 < d) (heven : Even d) (hs : d ≤ s d) :
    (A ∩ {n : ℕ | d ∣ n}).HasDensity 0 := by
  apply hasDensity_zero_of_arbitrarily_small_supersets
  intro ε hε
  obtain ⟨z, hz⟩ := ErdosSwarm.Erdos5.exists_primorial_totient_le
    (mul_pos (half_pos hε) (Nat.cast_pos.mpr hd))
  let Q := primorial z
  let M := d * Q
  have hM : 0 < M := Nat.mul_pos hd (primorial_pos z)
  let C (e : ℕ) := {n : ℕ | M.gcd n = e}
  let D := M.divisors.filter fun e => d ∣ e ∧ d < e
  let E := A ∩ ⋃ e ∈ D, C e
  have hE : E.HasDensity 0 := by
    apply hasDensity_zero_inter_biUnion
    intro e he
    obtain ⟨_, hde, hlt⟩ := mem_filter.mp he
    have hepos := hd.trans hlt
    have heven' := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans hde)
    have hab : e < s e := by
      obtain ⟨k, hk, rfl⟩ := (Nat.mem_properDivisors_iff_exists hepos.ne').mp
        (Nat.mem_properDivisors.mpr ⟨hde, hlt⟩)
      simpa only [mul_comm k] using (Nat.mul_le_mul_left k hs).trans_lt (mul_s_lt_s_mul hk hd)
    have hsub : A ∩ C e ⊆ A ∩ {n : ℕ | e ∣ n} := by
      intro n hn
      exact ⟨hn.1, (show M.gcd n = e from hn.2) ▸ Nat.gcd_dvd_right _ _⟩
    exact hasDensity_zero_of_arbitrarily_small_supersets fun _ hδ =>
      ⟨_, 0, hsub, hA e hepos heven' hab, hδ⟩
  have hC : (C d).HasDensity ((Q.totient : ℝ) / M) := by
    simpa only [C, M, Nat.mul_div_cancel_left Q hd] using
      (hasDensity_gcdClass hM (dvd_mul_right d Q))
  refine ⟨C d ∪ E, (Q.totient : ℝ) / M, ?_, ?_, ?_⟩
  · intro n hn
    let e := M.gcd n
    have hde : d ∣ e := Nat.dvd_gcd (dvd_mul_right d Q) hn.2
    by_cases he : e = d
    · exact Or.inl he
    · have hepos : 0 < e := Nat.gcd_pos_of_pos_left n hM
      have heD : e ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hM.ne'⟩,
        hde, lt_of_le_of_ne (Nat.le_of_dvd hepos hde) (Ne.symm he)⟩
      exact Or.inr ⟨hn.1, Set.mem_iUnion₂.mpr ⟨e, heD, rfl⟩⟩
  · exact hasDensity_of_agree_off hC hE (fun _ hn => or_iff_left hn)
  · apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    simpa only [M, Nat.cast_mul, ← mul_assoc] using hz

/-- Among the multiples of a positive even perfect or abundant integer,
the numbers admitting arbitrarily long finite aliquot prehistories have density zero. -/
theorem hasDensity_zero_persistentAliquotRange_inter_multiples {d : ℕ}
    (hd : 0 < d) (heven : Even d) (hs : d ≤ s d) :
    (persistentAliquotRange ∩ {n : ℕ | d ∣ n}).HasDensity 0 := by
  apply hasDensity_zero_inter_multiples_of_nondeficient _ hd heven hs
  intro e he heven' hab
  simpa only [Set.inter_comm, Nat.gcd_eq_left_iff_dvd] using
    hasDensity_zero_gcdClass_inter_persistentAliquotRange he (dvd_refl e) heven' hab

/-- The multiples of 6, 20, 28 or 70 contribute their full density to the
lower density of the integers missing from some finite aliquot iterate range. -/
theorem forty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange :
    (47 / 210 : ℝ) ≤ persistentAliquotRangeᶜ.lowerDensity := by
  let D : Finset ℕ := {6, 20, 28, 70}
  let U : Set ℕ := ⋃ d ∈ D, {n : ℕ | d ∣ n}
  have hU : U.HasDensity (47 / 210 : ℝ) := by
    simpa only [U, D, set_biUnion_insert, set_biUnion_singleton, Set.ofPred_or] using
      hasDensity_multiples_6_20_28_70
  have hD : ∀ d ∈ D, 0 < d ∧ Even d ∧ d ≤ s d := by decide +kernel
  have hz : (persistentAliquotRange ∩ U).HasDensity 0 := by
    apply hasDensity_zero_inter_biUnion
    intro d hd
    obtain ⟨hpos, heven, hs⟩ := hD d hd
    exact hasDensity_zero_persistentAliquotRange_inter_multiples hpos heven hs
  have hdiff : (U \ persistentAliquotRange).HasDensity (47 / 210 : ℝ) :=
    hasDensity_of_agree_off hU hz fun _ hn =>
      ⟨And.left, fun hu => ⟨hu, fun hp => hn ⟨hp, hu⟩⟩⟩
  exact hdiff.liminf_eq.ge.trans (lowerDensity_mono_nat
    (show U \ persistentAliquotRange ⊆ persistentAliquotRangeᶜ from fun _ hn => hn.2))

end ErdosSwarm.Erdos955
