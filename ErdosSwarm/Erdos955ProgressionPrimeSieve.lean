import ErdosSwarm.Erdos955TranslatedPrimeSieve
import Mathlib.Data.Nat.Totient

/-!
# A translated prime sieve in an arithmetic progression

For an affine row `q * k + b`, the small primes coprime to `q` can all be
sieved by translating the index `k`. Choose one such translate in every
residue class modulo `q`. Each surviving index is coprime to `q` in exactly
`q.totient` of these translates, where it survives the full interval sieve.

This gives a main term `16 H / (φ(q) log Y)` for the large primes in a
length-`H` interval in one prescribed class. The totient factor is used
when summing aliquot prime-cofactor rows for Erdős problem 955.
-/

namespace ErdosSwarm.Erdos955

open Finset
open scoped Classical

-- The shifts are positive so that indices starting at zero can be counted
-- by the sieve on left-open, right-closed intervals.
private theorem exists_sieve_shift {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hcop : q.Coprime T) (b r : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ≡ r [MOD q] ∧ q * t ≡ b [MOD T] := by
  let z := Nat.chineseRemainder hcop 0 b
  obtain ⟨v, hv⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  have hvT : q * v ≡ b [MOD T] := hv ▸ z.prop.2
  let w := Nat.chineseRemainder hcop r v
  refine ⟨w.val + q * T, by positivity, Nat.add_modulus_mul_modEq_iff.mpr w.prop.1, ?_⟩
  exact ((Nat.add_mul_modulus_modEq_iff.mpr w.prop.2).mul_left q).trans hvT

private theorem sum_coprime_offsets (q k : ℕ) :
    (∑ r ∈ range q, if q.Coprime (k + r) then (1 : ℝ) else 0) = q.totient := by
  calc
    _ = ∑ n ∈ Ico k (k + q), if q.Coprime n then (1 : ℝ) else 0 := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = _ := by rw [sum_boole, Nat.filter_coprime_Ico_eq_totient]

/-- Transfer a uniform interval bound for integers with no prime divisor
through `Y` to an affine row of the same number of indices. -/
private theorem card_rough_affine_mul_totient_le {q Y L : ℕ} (hq : 0 < q) (b : ℕ)
    {B : ℝ} (hB : ∀ u : ℕ,
      (((Ioc u (u + L)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ n).card : ℝ) ≤ B) :
    (((range L).filter fun k => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ q * k + b).card : ℝ) *
      q.totient ≤ q * B := by
  let P := (Icc 1 Y).filter fun p => p.Prime ∧ ¬p ∣ q
  let T := ∏ p ∈ P, p
  have hT : 0 < T := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hcop : q.Coprime T := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm
  choose t htpos htq htT using exists_sieve_shift hq hT hcop b
  let S := (range L).filter fun k => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ q * k + b
  let E (r : ℕ) := S.filter fun k => q.Coprime (k + r)
  have hcol (r : ℕ) : ((E r).card : ℝ) ≤ B := by
    let u := t r - 1
    have hstart : u + 1 = t r := by dsimp [u]; have := htpos r; omega
    have hsub : (E r).image (· + t r) ⊆
        (Ioc u (u + L)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ n := by
      rintro n hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨hkS, hunit⟩ := mem_filter.mp hk
      obtain ⟨hkL, hrow⟩ := mem_filter.mp hkS
      have hlt := mem_range.mp hkL
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, fun p hp hpY hpn => ?_⟩
      by_cases hpq : p ∣ q
      · have hg : (k + t r).Coprime q := ((htq r).add_left k).gcd_eq.trans hunit.symm
        exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hpn hpq)
      · have hpT : p ∣ T := dvd_prod_of_mem id (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp.pos, hpY⟩, hp, hpq⟩ : p ∈ P)
        have hmod : q * (k + t r) ≡ q * k + b [MOD T] := by
          simpa only [mul_add] using (htT r).add_left (q * k)
        exact hrow p hp hpY ((hmod.dvd_iff hpT).mp (dvd_mul_of_dvd_right hpn q))
    have hc := card_le_card hsub
    rw [card_image_of_injective _ (add_left_injective (t r))] at hc
    exact (Nat.cast_le.mpr hc).trans (hB u)
  calc
    (S.card : ℝ) * q.totient =
        ∑ k ∈ S, ∑ r ∈ range q, if q.Coprime (k + r) then (1 : ℝ) else 0 := by
      simp only [sum_coprime_offsets, sum_const, nsmul_eq_mul]
    _ = ∑ r ∈ range q, ((E r).card : ℝ) := by rw [sum_comm]; simp [E]
    _ ≤ ∑ _r ∈ range q, B := sum_le_sum fun r _ => hcol r
    _ = _ := by simp

/-- Among the first `L` terms of an affine row, the number avoiding every
prime divisor at most `Y` is at most `q / φ(q)` times the interval bound. -/
theorem card_rough_affine_le_sieve {q Y : ℕ} (hq : 0 < q) (hY : 2 ≤ Y) (b L : ℕ) :
    (((range L).filter fun k => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ q * k + b).card : ℝ) ≤
      ((q : ℝ) / q.totient) * (16 * L / Real.log Y + Real.sqrt Y) := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
  exact card_rough_affine_mul_totient_le hq b (fun u => card_rough_translated_interval_le_sqrt hY u L)

/-- With arbitrary starting point and residue, the main term for the large
primes of one progression has denominator `φ(q) log Y`. Counting the first
member separately accounts for the final rounding unit. -/
theorem card_prime_translated_progression_le_totient {q Y : ℕ} (hq : 0 < q) (hY : 2 ≤ Y) (u H a : ℕ) :
    (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD q]).card : ℝ) ≤
      16 * H / (q.totient * Real.log Y) + ((q : ℝ) / q.totient) * Real.sqrt Y + 1 := by
  let S := (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD q]
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
  rcases S.eq_empty_or_nonempty with hempty | hS
  · change (S.card : ℝ) ≤ _
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  let l := S.min' hS
  obtain ⟨hlI, _, _, hlmod⟩ := mem_filter.mp (min'_mem S hS)
  let f (k : ℕ) := q * k + (l + q)
  let row := (range (H / q)).filter fun k => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ f k
  have hsub : S ⊆ insert l (row.image f) := by
    intro p hp
    obtain ⟨hpI, hprime, hYp, hpmod⟩ := mem_filter.mp hp
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (min'_le S p hp)).mp (hlmod.trans hpmod.symm)
    cases k with
    | zero => simp [hk, l]
    | succ k =>
      have hstep : q * (k + 1) ≤ H := by
        have := (mem_Ioc.mp hlI).1
        have := (mem_Ioc.mp hpI).2
        omega
      have hkL := (Nat.le_div_iff_mul_le hq).mpr (show (k + 1) * q ≤ H by
        simpa only [mul_comm] using hstep)
      have hval : f k = p := by rw [hk]; dsimp [f, l]; ring
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, hval⟩
      intro d hd hdY hdp
      rw [hval] at hdp
      exact hYp.not_ge ((Nat.prime_dvd_prime_iff_eq hd hprime).mp hdp ▸ hdY)
  have hcard := (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right card_image_le 1))
  have hL : (↑(H / q) : ℝ) ≤ (H : ℝ) / q := Nat.cast_div_le
  calc
    (S.card : ℝ) ≤ (row.card : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ ((q : ℝ) / q.totient) * (16 * (↑(H / q) : ℝ) / Real.log Y + Real.sqrt Y) + 1 :=
      add_le_add_left (card_rough_affine_le_sieve hq hY (l + q) (H / q)) 1
    _ ≤ ((q : ℝ) / q.totient) * (16 * ((H : ℝ) / q) / Real.log Y + Real.sqrt Y) + 1 := by
      gcongr
    _ = _ := by field_simp

/-- The single constant `16` works for every positive modulus, every residue
and every translated interval, starting with the prime threshold `Y = 2`. -/
theorem card_prime_translated_progression_le {q Y : ℕ} (hq : 0 < q) (hY : 2 ≤ Y) (u H a : ℕ) :
    (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD q]).card : ℝ) ≤
      16 * ((H : ℝ) / (q.totient * Real.log Y) + q * Real.sqrt Y) := by
  have hφ : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqrt : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Y by omega))
  have hratio := mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg (α := ℝ) q) hφ)
    (Real.sqrt_nonneg (Y : ℝ))
  have hone : 1 ≤ (q : ℝ) * Real.sqrt Y := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hq) hqrt
  have h := card_prime_translated_progression_le_totient hq hY u H a
  rw [mul_div_assoc] at h
  linarith only [h, hratio, hone]

/-- One positive constant works before the modulus, threshold, interval and
residue are chosen. -/
theorem exists_prime_translated_progression_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ Y : ℕ, 2 ≤ Y → ∀ u H a : ℕ,
      (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD q]).card : ℝ) ≤
        C * ((H : ℝ) / (q.totient * Real.log Y) + q * Real.sqrt Y) :=
  ⟨16, by norm_num, fun _ hq _ hY => card_prime_translated_progression_le hq hY⟩

end ErdosSwarm.Erdos955
