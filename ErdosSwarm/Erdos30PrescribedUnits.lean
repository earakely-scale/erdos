import ErdosSwarm.Erdos30CosetBound
import ErdosSwarm.Erdos30UnitMainTerm

/-!
# Units of a Singer set in a prescribed class

For a reduced residue a modulo b dividing the Singer modulus, only
primes outside b need to be sieved. Each inclusion-exclusion term is
a single residue count by the Chinese remainder theorem. Retaining
the saving in the coset bound gives an explicit error term. This is
a finite input to the five-gap construction for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {q m b : ℕ} [NeZero m] (hm : m = q^2+q+1)
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) (hk : S.card = q+1)
    (hb : b ∣ m) {a : ℕ} (ha : a.Coprime b)

private def classCount (a b d : ℕ) (P : Finset ℕ) :=
  (S.filter fun x => x.val ≡ a [MOD b] ∧ d ∣ x.val ∧ ∀ p ∈ P, ¬ p ∣ x.val).card

omit [NeZero m] in
private theorem class_split (a b d p : ℕ) (P : Finset ℕ) (hc : d.Coprime p) :
    classCount S a b d (insert p P) + classCount S a b (d*p) P = classCount S a b d P := by
  let T := S.filter fun x => x.val ≡ a [MOD b] ∧ d ∣ x.val ∧ ∀ r ∈ P, ¬ r ∣ x.val
  have he (x : ZMod m) : d*p ∣ x.val ↔ d ∣ x.val ∧ p ∣ x.val :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [add_comm, ← show T.card = classCount S a b d P from rfl,
    ← card_filter_add_card_filter_not (s := T) (fun x => p ∣ x.val)]
  congr 1 <;> unfold classCount <;> apply congrArg Finset.card <;> ext x <;>
    simp only [T, mem_filter, forall_mem_insert, he] <;> tauto

include hm hS hk hb in
private theorem class_bound (a : ℕ) {P : Finset ℕ}
    (hP : P ⊆ m.primeFactors) {d : ℕ} (hd : d ∣ m) (hbd : b.Coprime d)
    (hc : ∀ p ∈ P, (b*d).Coprime p) :
    |(classCount S a b d P : ℝ) - (q+1 : ℝ) / (b*d) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤
      (2^P.card - 1 / (b*d : ℝ) * ∏ p ∈ P, (1 + 1 / (p : ℝ))) * Real.sqrt q := by
  induction P using Finset.induction_on generalizing d with
  | empty =>
    obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hbd a 0
    have he (x : ZMod m) : x.val ≡ a [MOD b] ∧ d ∣ x.val ↔ x.val ≡ r [MOD b*d] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hbd, ← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => ⟨h.1.trans hr.symm, h.2.trans hr'.symm⟩,
        fun h => ⟨h.1.trans hr, h.2.trans hr'⟩⟩
    simpa [classCount, he] using
      perfect_residue_bound hm S hS hk (hbd.mul_dvd_of_dvd_of_dvd hb hd) r
  | @insert p P hp ih =>
    have hp' := hP (mem_insert_self p P)
    have ht : P ⊆ m.primeFactors := (subset_insert p P).trans hP
    rw [forall_mem_insert] at hc
    obtain ⟨hbp,hdp⟩ := Nat.coprime_mul_iff_left.mp hc.1
    have h₁ := ih ht hd hbd hc.2
    have h₂ := ih ht (hdp.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hp'))
      (hbd.mul_right hbp) (fun r hr => by
        rw [← mul_assoc]
        exact (hc.2 r hr).mul_left ((Nat.coprime_primes
          (Nat.prime_of_mem_primeFactors hp') (Nat.prime_of_mem_primeFactors (ht hr))).mpr
            (fun he => hp (he.symm ▸ hr))))
    have he : (classCount S a b d (insert p P) : ℝ) + classCount S a b (d*p) P =
        classCount S a b d P := by exact_mod_cast class_split S a b d p P hdp
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp, pow_succ, eq_sub_of_add_eq he]
    rw [Nat.cast_mul] at h₂
    simp only [div_eq_mul_inv, mul_inv_rev] at h₁ h₂ ⊢
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

include hm hS hk hb ha

/-- Sieve discrepancy including the saving from every divisor. -/
theorem prescribed_unit_discrepancy :
    let P := m.primeFactors.filter fun p => ¬ p ∣ b
    |((S.filter fun x => IsUnit x ∧ x.val ≡ a [MOD b]).card : ℝ) -
      (q+1 : ℝ) / b * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤
      (2^P.card - 1 / (b : ℝ) * ∏ p ∈ P, (1 + 1 / (p : ℝ))) * Real.sqrt q := by
  let P := m.primeFactors.filter fun p => ¬ p ∣ b
  have hc (p : ℕ) (hp : p ∈ P) : (b*1).Coprime p := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    rw [mul_one]
    exact ((Nat.prime_of_mem_primeFactors h).coprime_iff_not_dvd.mpr h').symm
  have he : classCount S a b 1 P = (S.filter fun x => IsUnit x ∧ x.val ≡ a [MOD b]).card := by
    unfold classCount
    apply congrArg Finset.card
    ext x
    have hu : IsUnit x ↔ x.val.Coprime m := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val m
    simp only [mem_filter, one_dvd, true_and, hu]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨Nat.coprime_of_dvd fun p hp hd hm' => ?_, hx⟩
      by_cases h : p ∣ b
      · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes ha ((hx.dvd_iff h).mp hd) h)
      exact hn p (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hm',NeZero.ne m⟩,h⟩) hd
    · rintro ⟨hx, hz⟩
      refine ⟨hz, fun p hp hd => ?_⟩
      have h := (mem_filter.mp hp).1
      exact (Nat.prime_of_mem_primeFactors h).ne_one
        (Nat.eq_one_of_dvd_coprimes hx hd (Nat.dvd_of_mem_primeFactors h))
  simpa only [he, Nat.cast_one, mul_one] using
    class_bound hm S hS hk hb a (P := P) (filter_subset _ _) (one_dvd m) (Nat.coprime_one_right _) hc

omit hS hk hb ha [NeZero m] in
private theorem scaled_main (hq : 2^28 * b^6 ≤ q) :
    2 * 2^m.primeFactors.card * Real.sqrt q * b <
      (q+1 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  let P := m.primeFactors
  let δ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
  have hd : 0 < δ := by
    refine prod_pos fun p hp => ?_
    have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have he : ((2 : ℝ)^P.card / δ)^6 ≤ 4000000 * (m : ℝ) := by
    unfold δ P
    rw [hm]
    exact unit_sieve_sixth q
  have hl : (2 : ℝ)^28 * (b : ℝ)^6 ≤ q := by exact_mod_cast hq
  have hm' : (m : ℝ) ≤ (q+1 : ℝ)^2 := by
    rw [hm]
    push_cast
    nlinarith
  change 2 * 2^P.card * Real.sqrt q * b < (q+1 : ℝ) * δ
  rw [← div_lt_iff₀ hd, show 2 * 2^P.card * Real.sqrt q * b / δ =
    2 * Real.sqrt q * b * (2^P.card / δ) by ring]
  apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
  rw [mul_pow, mul_pow, mul_pow, show Real.sqrt q ^ 6 = (q : ℝ)^3 by
    rw [show 6 = 2*3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  calc
    _ ≤ (2^6 * (q+1 : ℝ)^3 * (b : ℝ)^6) * (4000000 * (q+1 : ℝ)^2) := by
      apply mul_le_mul _ (he.trans (by gcongr)) (by positivity) (by positivity)
      gcongr
      linarith
    _ = 256000000 * (b : ℝ)^6 * (q+1 : ℝ)^5 := by ring
    _ < (q+1 : ℝ) * (q+1 : ℝ)^5 :=
      mul_lt_mul_of_pos_right (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 6])
        (by positivity)
    _ = _ := by ring

/-- More than √q units have the prescribed reduced residue. -/
theorem many_prescribed_units (hq : 2^28 * b^6 ≤ q) :
    Real.sqrt q < ((S.filter fun x => IsUnit x ∧ x.val ≡ a [MOD b]).card : ℝ) := by
  let P := m.primeFactors.filter fun p => ¬ p ∣ b
  have hp : P ⊆ m.primeFactors := filter_subset _ _
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_dvd_of_pos hb (NeZero.pos m)
  have hd : (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    refine prod_le_prod_of_subset_of_le_one hp ?_ (fun _ _ _ => sub_le_self _ (by positivity))
    intro p h
    have h1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h1.le)
  have hmain : 2 * 2^P.card * Real.sqrt q < (q+1 : ℝ) / b * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hb']
    apply lt_of_le_of_lt _ ((scaled_main hm hq).trans_le (mul_le_mul_of_nonneg_left hd
      (by positivity)))
    have := card_le_card hp
    gcongr
    norm_num
  have h := (abs_le.mp (prescribed_unit_discrepancy hm S hS hk hb ha)).1
  have h1 : Real.sqrt q ≤ 2^P.card * Real.sqrt q :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h2 : 0 ≤ 1 / (b : ℝ) * (∏ p ∈ P, (1 + 1 / (p : ℝ))) * Real.sqrt q := by
    positivity
  unfold P at *
  linarith only [h, hmain, h1, h2]

/-- A prescribed unit, for instance for a nonzero class modulo seven. -/
theorem exists_prescribed_unit (hq : 2^28 * b^6 ≤ q) :
    ∃ x ∈ S, IsUnit x ∧ x.val ≡ a [MOD b] := by
  have h := (Real.sqrt_nonneg _).trans_lt (many_prescribed_units hm S hS hk hb ha hq)
  exact filter_nonempty_iff.mp (card_pos.mp (by exact_mod_cast h))

end ErdosSwarm.Erdos30
