import ErdosSwarm.Erdos28DigitExponentRegroup
import ErdosSwarm.Erdos28DigitLogExponentUpper

/-!
# Convergence of the finite carry bounds for Erdős #28

For a radix alphabet whose ordinary pair sums cover every digit, the lower block log
means converge to the typical representation exponent. The regrouped upper bounds
from the two possible incoming carries converge to the same exponent.

Each cyclic pair at residue `r` supplies a representation of `q + r` in the infinite
digit family. The predecessor permutation accounts for the second incoming carry.
The density bound for unusually large representation counts therefore controls the
upper log mean as the block length grows.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology

/-- The upper endpoint obtained by treating a block of `b` digits as one digit. -/
noncomputable def digitCarryLogUpper (q : ℕ) (D : Finset ℕ) (b : ℕ) : ℝ :=
  let Q := q ^ b
  (∑ r ∈ range Q, Real.log (carryDigitCount Q (digitBlock q D b) r)) /
    ((Q : ℝ) * Real.log Q)

private theorem zero_mem_of_covering {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) : 0 ∈ D := by
  obtain ⟨a, ha, b, _, h⟩ := hcover 0 (by omega)
  exact (show a = 0 by omega) ▸ ha

/-- Both incoming carry states are bounded by ordinary ordered representations in
the next radix interval. At zero the second target wraps around to `2*q - 1`. -/
theorem carryDigitCount_le_max_sumRep {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    {r : ℕ} (hr : r < q) :
    carryDigitCount q D r ≤ max (sumRep (digitFamily q D) (q + r))
      (sumRep (digitFamily q D) (q + (r + q - 1) % q)) := by
  have h0 := zero_mem_of_covering hq hcover
  have hpos (n : ℕ) : 0 < sumRep (digitFamily q D) n :=
    (pow_pos (by decide : 0 < 2) _).trans_le (two_pow_onesCount_le_sumRep hq hD hcover n)
  have hres (s : ℕ) (hs : s < q) :
      (digitResiduePairs q D s).card ≤ sumRep (digitFamily q D) (q + s) := by
    have hrec := sumRep_digitFamily_add_mul_eq_carry hq hD h0 hs 1
    simp only [Nat.mul_one, one_ne_zero, if_false, Nat.sub_self, add_comm s q] at hrec
    rw [card_digitResiduePairs_eq_add hD hs, hrec]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (hpos 1))
      (Nat.le_mul_of_pos_right _ (hpos 0))
  exact max_le_max (hres r hr) (hres _ (Nat.mod_lt _ (by omega)))

private theorem card_filter_two_maps_le {q : ℕ} (hq : 0 < q) (p : ℕ → Prop)
    [DecidablePred p] :
    ((range q).filter fun r => p (q + r) ∨ p (q + (r + q - 1) % q)).card ≤
      2 * ((range (2 * q)).filter p).card := by
  have hmap (f : ℕ → ℕ) (hsmall : ∀ r < q, f r < 2 * q)
      (hinj : ∀ a < q, ∀ b < q, f a = f b → a = b) :
      ((range q).filter fun r => p (f r)).card ≤ ((range (2 * q)).filter p).card := by
    apply card_le_card_of_injOn f
    · intro r hr
      obtain ⟨hr, hp⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (hsmall r (mem_range.mp hr)), hp⟩
    · intro a ha b hb hab
      exact hinj a (mem_range.mp (mem_filter.mp ha).1) b (mem_range.mp (mem_filter.mp hb).1) hab
  have h₁ := hmap (fun r => q + r) (fun r hr => by omega) (fun a _ b _ h => by simpa using h)
  have h₂ := hmap (fun r => q + (r + q - 1) % q)
    (fun r _ => by have := Nat.mod_lt (r + q - 1) hq; omega) (by
      intro a ha b hb h
      have hmod : a + (q - 1) ≡ b + (q - 1) [MOD q] := by
        change (a + (q - 1)) % q = (b + (q - 1)) % q
        simpa only [← Nat.add_sub_assoc (by omega : 1 ≤ q), Nat.add_right_inj] using h
      exact (Nat.ModEq.add_right_cancel' (q - 1) hmod).eq_of_lt_of_lt ha hb)
  rw [filter_or]
  exact (card_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

/-- An upper bound on the finite carry log mean in terms of the proportion of
large ordinary representation counts below twice the radix. Each large target
can occur once in each of the two carry states. -/
private theorem carry_log_mean_le {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {β : ℝ} (hβ : 0 ≤ β) :
    (∑ r ∈ range q, Real.log (carryDigitCount q D r)) / ((q : ℝ) * Real.log q) ≤
      (β + 4 * ({n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.partialDensity
        Set.univ (2 * q))) * (1 + Real.log 2 / Real.log q) := by
  classical
  let R := sumRep (digitFamily q D)
  let high (n : ℕ) := (n : ℝ) ^ β ≤ (R n : ℝ)
  let bad (r : ℕ) := high (q + r) ∨ high (q + (r + q - 1) % q)
  let L := Real.log (2 * (q : ℝ))
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq
  have hlog := Real.log_pos hqR
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hpos (n : ℕ) : 0 < (R n : ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < 2) _).trans_le
      (two_pow_onesCount_le_sumRep hq hD hcover n)
  have htotal (n : ℕ) (hn : n < 2 * q) : Real.log (R n) ≤ L := by
    have hcount : R n ≤ n + 1 := by
      rw [show R n = sumRep (digitFamily q D) n from rfl, sumRep_def, ← Finset.Nat.card_antidiagonal n]
      exact card_filter_le _ _
    exact Real.log_le_log (hpos n) (by exact_mod_cast hcount.trans hn)
  have hlow (n : ℕ) (hn : n < 2 * q) (hh : ¬ high n) : Real.log (R n) ≤ β * L := by
    have hbound : (R n : ℝ) ≤ (2 * (q : ℝ)) ^ β :=
      (lt_of_not_ge hh).le.trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn.le) hβ)
    simpa only [L, Real.log_rpow (by positivity : (0 : ℝ) < 2 * q)] using
      Real.log_le_log (hpos n) hbound
  have hsum : ∑ r ∈ range q, Real.log (carryDigitCount q D r) ≤
      (q : ℝ) * (β * L) + (((range q).filter bad).card : ℝ) * L := by
    calc
      _ ≤ ∑ r ∈ range q, (β * L + if bad r then L else 0) := by
        apply sum_le_sum
        intro r hr
        have hr := mem_range.mp hr
        have hs := Nat.mod_lt (r + q - 1) (by omega : 0 < q)
        have hmax := carryDigitCount_le_max_sumRep hq hD hcover hr
        have hbound {M : ℝ} (h₁ : Real.log (R (q + r)) ≤ M)
            (h₂ : Real.log (R (q + (r + q - 1) % q)) ≤ M) :
            Real.log (carryDigitCount q D r) ≤ M := by
          have hposC : 0 < (carryDigitCount q D r : ℝ) := by
            exact_mod_cast one_le_carryDigitCount hD hcover hr
          change carryDigitCount q D r ≤ max (R _) (R _) at hmax
          rcases le_total (R (q + r)) (R (q + (r + q - 1) % q)) with h | h
          · rw [max_eq_right h] at hmax
            exact (Real.log_le_log hposC (by exact_mod_cast hmax)).trans h₂
          · rw [max_eq_left h] at hmax
            exact (Real.log_le_log hposC (by exact_mod_cast hmax)).trans h₁
        by_cases hb : bad r
        · rw [if_pos hb]
          exact (hbound (htotal _ (by omega)) (htotal _ (by omega))).trans
            (le_add_of_nonneg_left (mul_nonneg hβ hL))
        · rw [if_neg hb, add_zero]
          exact hbound (hlow _ (by omega) (fun h => hb (Or.inl h)))
            (hlow _ (by omega) (fun h => hb (Or.inr h)))
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  have hbad : (((range q).filter bad).card : ℝ) ≤
      2 * (((range (2 * q)).filter high).card : ℝ) := by
    exact_mod_cast card_filter_two_maps_le (by omega : 0 < q) high
  have hraw := hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_right hbad hL) _)
  change _ ≤ (β + 4 * ({n : ℕ | high n}.partialDensity Set.univ (2 * q))) * _
  rw [partialDensity_setOf_eq]
  push_cast
  apply (div_le_iff₀ (mul_pos (by positivity) hlog)).mpr
  refine hraw.trans_eq ?_
  rw [show L = Real.log 2 + Real.log q from Real.log_mul (by norm_num) (by positivity)]
  field_simp [hlog.ne', (zero_lt_one.trans hqR).ne']
  ring

/-- The finite carry upper endpoints converge to the typical exponent. -/
theorem tendsto_digitCarryLogUpper {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    Tendsto (digitCarryLogUpper q D) atTop (𝓝 (digitLogExponent q D)) := by
  have h0 := zero_mem_of_covering hq hcover
  have hpow : Tendsto (fun b : ℕ => q ^ b) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hdouble : Tendsto (fun b : ℕ => 2 * q ^ b) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega : ∀ b : ℕ, q ^ b ≤ 2 * q ^ b) hpow
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with b hb using
      ha.trans_le (digitBlockLogMean_div_le_digitLogExponent_le_carry hq hD hcover hb).2.2
  · intro u hu
    let β := (digitLogExponent q D + u) / 2
    have hτβ : digitLogExponent q D < β := by dsimp [β]; linarith
    have hβu : β < u := by dsimp [β]; linarith
    have hβ := (digitLogExponent_mem_Icc D hq).1.trans hτβ.le
    let E := {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}
    have hdens : E.HasDensity 0 :=
      hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt hq hD hcover hτβ
    have hfrac : Tendsto (fun b : ℕ => Real.log 2 / Real.log (q ^ b : ℕ)) atTop (𝓝 0) :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hpow).const_div_atTop _
    have hbound : Tendsto (fun b : ℕ =>
        (β + 4 * E.partialDensity Set.univ (2 * q ^ b)) *
          (1 + Real.log 2 / Real.log (q ^ b : ℕ))) atTop (𝓝 β) := by
      simpa using ((hdens.comp hdouble).const_mul 4 |>.const_add β).mul (hfrac.const_add 1)
    filter_upwards [eventually_ge_atTop 1, hbound.eventually_lt_const hβu] with b hb hbu
    have h := carry_log_mean_le (one_lt_pow₀ hq (by omega : b ≠ 0)) (digitBlock_subset_range hD b)
      (exists_add_digitBlock (by omega) hcover b) hβ
    rw [digitFamily_regroup hb h0] at h
    exact h.trans_lt hbu

/-- The difference between the two finite endpoints tends to zero. -/
theorem tendsto_digitCarryLogUpper_sub_blockMean {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    Tendsto (fun b : ℕ => digitCarryLogUpper q D b -
      digitBlockLogMean q D b / ((b : ℝ) * Real.log q)) atTop (𝓝 0) := by
  simpa using (tendsto_digitCarryLogUpper hq hD hcover).sub
    (tendsto_digitBlockLogMean_div hq hD hcover)

/-- For every positive tolerance there is a finite enclosing bracket of smaller width. -/
theorem exists_digitCarryLogUpper_bracket {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧
      digitBlockLogMean q D b / ((b : ℝ) * Real.log q) ≤ digitLogExponent q D ∧
      digitLogExponent q D ≤ digitCarryLogUpper q D b ∧
      digitCarryLogUpper q D b - digitBlockLogMean q D b / ((b : ℝ) * Real.log q) < ε := by
  obtain ⟨b, hb, hwidth⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_digitCarryLogUpper_sub_blockMean hq hD hcover).eventually_lt_const hε)).exists
  obtain ⟨_, hlo, hhi⟩ := digitBlockLogMean_div_le_digitLogExponent_le_carry hq hD hcover hb
  exact ⟨b, hb, hlo, hhi, hwidth⟩

end ErdosSwarm.Erdos28Windows
