import ErdosSwarm.Erdos955BijectiveImages
import ErdosSwarm.Erdos955SmallOutputs

/-!
# Aliquot cycles with bounded decreases

When every input `n ∈ A` satisfies `n ≤ B * s n`, each image below `X`
comes from an input below `B * X`. For fixed positive `B` this preserves
density zero under forward images. The image criterion then gives density
zero for any domain on which the aliquot sum acts bijectively with this
bound. In particular, the bound may hold around cycles of arbitrary period.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Count distinct aliquot images below a strict cutoff by their possible
inputs. The cutoff on the inputs is also strict. -/
theorem card_image_s_le_of_bounded_decrease {B : ℕ} (hB : 1 ≤ B) {A : Set ℕ}
    (hA : A ⊆ {n | n ≤ B * s n}) (X : ℕ) :
    ((range X).filter (· ∈ s '' A)).card ≤ ((range (B * X)).filter (· ∈ A)).card := by
  refine le_trans (b := (((range (B * X)).filter (· ∈ A)).image s).card)
    (card_le_card ?_) card_image_le
  intro y hy
  obtain ⟨hyX, n, hnA, rfl⟩ := mem_filter.mp hy
  have hn : n ≤ B * s n := hA hnA
  exact mem_image_of_mem s (mem_filter.mpr
    ⟨mem_range.mpr (hn.trans_lt (Nat.mul_lt_mul_of_pos_left (mem_range.mp hyX) hB)), hnA⟩)

/-- A uniform bound on decreases preserves density zero under the aliquot image. -/
theorem hasDensity_zero_image_s_of_bounded_decrease {B : ℕ} (hB : 1 ≤ B) {A : Set ℕ}
    (hA : A ⊆ {n | n ≤ B * s n}) (hz : A.HasDensity 0) : (s '' A).HasDensity 0 := by
  have hscale : Tendsto (fun X : ℕ => B * X) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun X => Nat.le_mul_of_pos_left X hB) tendsto_id
  have hlim : Tendsto (fun X : ℕ => (B : ℝ) * A.partialDensity Set.univ (B * X))
      atTop (𝓝 0) := by simpa using (hz.comp hscale).const_mul (B : ℝ)
  refine tendsto_const_nhds.squeeze hlim (fun _ => by positivity) fun X => ?_
  have hBr : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  rw [partialDensity_eq_filter, partialDensity_eq_filter, Nat.cast_mul, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ hBr]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_image_s_le_of_bounded_decrease hB hA X))
    (Nat.cast_nonneg X)

/-- A bijective aliquot domain with uniformly bounded decreases has natural density zero. -/
theorem hasDensity_zero_of_aliquot_bijOn_bounded_decrease {P : Set ℕ} (hP : Set.BijOn s P P)
    {B : ℕ} (hB : 1 ≤ B) (hdec : ∀ n ∈ P, n ≤ B * s n) : P.HasDensity 0 :=
  (hasDensity_zero_iff_image_of_aliquot_bijOn hP).2 fun _ hA hz =>
    hasDensity_zero_image_s_of_bounded_decrease hB (fun n hn => hdec n (hA hn)) hz

/-- Periodic inputs whose whole forward orbit lies in `S`. Each input may
have its own positive return time. -/
def periodicAliquotWithin (S : Set ℕ) : Set ℕ :=
  {n | n ∈ Function.periodicPts s ∧ ∀ k : ℕ, s^[k] n ∈ S}

/-- The aliquot sum is a bijection on the union of all cycles contained in `S`. -/
theorem bijOn_periodicAliquotWithin (S : Set ℕ) :
    Set.BijOn s (periodicAliquotWithin S) (periodicAliquotWithin S) := by
  have hmap : Set.MapsTo s (periodicAliquotWithin S) (periodicAliquotWithin S) :=
    fun _ hn => ⟨(Function.bijOn_periodicPts s).mapsTo hn.1, fun k => hn.2 (k + 1)⟩
  refine ⟨hmap, (Function.bijOn_periodicPts s).injOn.mono (fun _ hn => hn.1), ?_⟩
  intro n hn
  obtain ⟨k, hk, hret⟩ := hn.1
  refine ⟨s^[k.pred] n, hmap.iterate _ hn, ?_⟩
  rw [← Function.comp_apply (f := s), Function.comp_iterate_pred_of_pos s hk, hret.eq]

/-- Periodic inputs have density zero when every step around their cycle
satisfies the same decrease bound. -/
theorem hasDensity_zero_periodic_aliquot_of_bounded_decrease {B : ℕ} (hB : 1 ≤ B) :
    (periodicAliquotWithin {n | n ≤ B * s n}).HasDensity 0 :=
  hasDensity_zero_of_aliquot_bijOn_bounded_decrease (bijOn_periodicAliquotWithin _) hB
    fun _ hn => hn.2 0

/-- Periodic inputs for which every cycle member has a prime divisor at most
`B` have density zero. The prime may vary around the cycle. The cofactor bound
`n ≤ p * s n` also holds at the fixed point zero. -/
theorem hasDensity_zero_periodic_aliquot_of_small_prime_divisor {B : ℕ} (hB : 1 ≤ B) :
    (periodicAliquotWithin {n | ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ n}).HasDensity 0 := by
  apply hasDensity_zero_of_aliquot_bijOn_bounded_decrease (bijOn_periodicAliquotWithin _) hB
  intro n hn
  obtain ⟨p, hp, hpB, hpn⟩ := hn.2 0
  exact (le_prime_mul_s_of_dvd hp hpn).trans (Nat.mul_le_mul_right (s n) hpB)

end ErdosSwarm.Erdos955
