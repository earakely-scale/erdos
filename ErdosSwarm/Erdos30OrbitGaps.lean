import ErdosSwarm.Erdos30CyclicGap
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Three forbidden gaps in a doubling orbit

Let `q = 2 ^ n` and `m = q ^ 2 + q + 1`. If a cyclic Sidon set modulo `m` is closed under doubling
and contains the inverse of `2 * (q - 2)`, then none of `2 * q`, `2 * q + 1`, `2 * q + 2` is one of
its gaps: each of these directed differences is realised by a pair with a third point in between.

For `n = 3 ^ a` with `a ≥ 2` we also record the arithmetic of `m`: the order of `2` modulo any prime
factor is `3 * n`, so the prime factors are large and few, and `2 * (q - 2)` is a unit.

The triples and the choice of `n` were proposed by cx-north-wren in the Erdős #30 discussion
(entry 99547). This file contains finite statements only.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- A directed difference of a Sidon set with a third point strictly inside is not a gap. -/
theorem notMem_cyclicGaps_of_between {m : ℕ} {S : Finset (ZMod m)}
    (hS : IsSidon (S : Set (ZMod m))) {a b c : ZMod m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {h g : ℕ} (h0 : 0 < h) (hhg : h < g) (hgm : g < m) (hab : b - a = h) (hac : c - a = g) :
    g ∉ cyclicGaps S := by
  have : NeZero m := ⟨by omega⟩
  intro hg
  obtain ⟨a', ha', b', hb', hne, hval, hmin⟩ := mem_cyclicGaps_iff.mp hg
  have hdiff : b' - a' = c - a := by rw [hac, ← hval, ZMod.natCast_zmod_val]
  have hbval : (b - a).val = h := by rw [hab, ZMod.val_natCast_of_lt (hhg.trans hgm)]
  rcases hS _ hb' _ hc _ ha _ ha' (sub_eq_sub_iff_add_eq_add.mp hdiff) with h' | h'
  · have hba : b ≠ a := by
      rintro rfl
      rw [sub_self, ZMod.val_zero] at hbval
      omega
    have hle := hmin b hb (h'.2 ▸ hba)
    rw [← h'.2, hbval] at hle
    omega
  · exact hne h'.1

/-- A gap of length at least `2 * q` in a doubling-stable Sidon set modulo `q ^ 2 + q + 1`
containing the inverse of `2 * (q - 2)` has length at least `2 * q + 3`. -/
theorem two_mul_add_three_le_of_mem_cyclicGaps (n : ℕ) (hn : 2 ≤ n) :
    let q := 2 ^ n
    let m := q ^ 2 + q + 1
    ∀ S : Finset (ZMod m), IsSidon (S : Set (ZMod m)) → (∀ x ∈ S, 2 * x ∈ S) →
      ∀ r ∈ S, 2 * ((q : ZMod m) - 2) * r = 1 →
        ∀ g ∈ cyclicGaps S, 2 * q ≤ g → 2 * q + 3 ≤ g := by
  intro q m S hS hdouble r hr hunit g hg hle
  have hpow (k : ℕ) : (2 : ZMod m) ^ k * r ∈ S := by
    induction k with
    | zero => simpa using hr
    | succ k ih => rw [pow_succ', mul_assoc]; exact hdouble _ ih
  obtain ⟨t, ht⟩ : ∃ t, q = 2 * t :=
    ⟨2 ^ (n - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  have hq : 4 ≤ q := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
  have hqm : 2 * q + 2 < m := by simp only [m]; nlinarith only [hq]
  have hcast : (q : ZMod m) = 2 ^ n := by simp [q]
  have hqt : (q : ZMod m) = 2 * (t : ZMod m) := by rw [ht]; push_cast; rfl
  have hm : (q : ZMod m) ^ 2 + q + 1 = 0 := by exact_mod_cast ZMod.natCast_self m
  have h2 : 2 * (q : ZMod m) * r ∈ S := by
    have := hpow (n + 1)
    rwa [pow_succ', ← hcast] at this
  have h8 : 8 * (q : ZMod m) * r ∈ S := by
    convert hpow (n + 3) using 2
    rw [pow_add, ← hcast]; ring
  have hs : (q : ZMod m) ^ 2 * r ∈ S := by
    convert hpow (n * 2) using 2
    rw [pow_mul, ← hcast]
  have hs4 : 4 * (q : ZMod m) ^ 2 * r ∈ S := by
    convert hpow (n * 2 + 2) using 2
    rw [pow_add, pow_mul, ← hcast]; ring
  have hs8 : 8 * (q : ZMod m) ^ 2 * r ∈ S := by
    convert hpow (n * 2 + 3) using 2
    rw [pow_add, pow_mul, ← hcast]; ring
  have h4 : 4 * r ∈ S := by
    convert hpow 2 using 2
    norm_num
  have e0 : 2 * q ∉ cyclicGaps S :=
    notMem_cyclicGaps_of_between hS h8 (hdouble r hr) hs4 (h := q - 1)
      (by omega) (by omega) (by omega)
      (by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linear_combination ((q : ZMod m) - 1) * hunit - 2 * r * hm)
      (by push_cast; linear_combination 2 * (q : ZMod m) * hunit)
  have e1 : 2 * q + 1 ∉ cyclicGaps S :=
    notMem_cyclicGaps_of_between hS h2 hs hs8 (h := t)
      (by omega) (by omega) (by omega)
      (by linear_combination (t : ZMod m) * hunit + ((q : ZMod m) - 2) * r * hqt)
      (by push_cast; linear_combination (2 * (q : ZMod m) + 1) * hunit + 4 * r * hm)
  have e2 : 2 * q + 2 ∉ cyclicGaps S :=
    notMem_cyclicGaps_of_between hS h4 h2 hs8 (h := 1)
      (by omega) (by omega) (by omega)
      (by push_cast; linear_combination hunit)
      (by push_cast; linear_combination (2 * (q : ZMod m) + 2) * hunit + 4 * r * hm)
  have n0 : g ≠ 2 * q := fun h => e0 (h ▸ hg)
  have n1 : g ≠ 2 * q + 1 := fun h => e1 (h ▸ hg)
  have n2 : g ≠ 2 * q + 2 := fun h => e2 (h ▸ hg)
  omega

private theorem four_mul_sq_le_two_pow {n : ℕ} (hn : 9 ≤ n) : 4 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith only [hn, ih]

/-- The order of `2` modulo a prime factor of `q ^ 2 + q + 1` is `3 * n` for `q = 2 ^ n` and
`n = 3 ^ a`. Hence that prime factor exceeds `3 * n`. -/
private theorem three_mul_le_of_prime_dvd (a p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ (2 ^ 3 ^ a) ^ 2 + 2 ^ 3 ^ a + 1) : 3 * 3 ^ a ≤ p := by
  have h21 : (2 : ZMod 3) = -1 := by decide
  have h11 : (-1 : ZMod 3) ≠ 1 := by decide
  have : Fact p.Prime := ⟨hp⟩
  have hm : ((2 : ZMod p) ^ 3 ^ a) ^ 2 + 2 ^ 3 ^ a + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hcube : (2 : ZMod p) ^ 3 ^ (a + 1) = 1 := by
    rw [pow_succ, pow_mul]
    linear_combination ((2 : ZMod p) ^ 3 ^ a - 1) * hm
  have hone : ¬ (2 : ZMod p) ^ 3 ^ a = 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      rw [h] at hm
      push_cast
      linear_combination hm
    have hp3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    subst hp3
    have hodd : Odd (3 ^ a) := Odd.pow (by decide)
    rw [h21, hodd.neg_one_pow] at h
    exact h11 h
  have horder := orderOf_eq_prime_pow hone hcube
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ (by norm_num))] at hcube
    exact zero_ne_one hcube
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2))
  rw [horder, pow_succ] at hle
  omega

/-- For `n = 3 ^ a` with `a ≥ 2`, the modulus `q ^ 2 + q + 1` with `q = 2 ^ n` has at most `n` prime
factors, each at least `3 * n`, and `2 * (q - 2)` is a unit. -/
theorem orbit_gap_arithmetic (a : ℕ) (ha : 2 ≤ a) :
    let n := 3 ^ a
    let q := 2 ^ n
    let m := q ^ 2 + q + 1
    4 * n ^ 2 ≤ q ∧ m.primeFactors.card ≤ n ∧ (∀ p ∈ m.primeFactors, 3 * n ≤ p) ∧
      IsUnit (2 * ((q : ZMod m) - 2)) := by
  intro n q m
  have hn : 9 ≤ n := Nat.pow_le_pow_right (n := 3) (by norm_num) ha
  have hprime (p) (hp : p ∈ m.primeFactors) : 3 * n ≤ p :=
    three_mul_le_of_prime_dvd a p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hsq : 4 * n ^ 2 ≤ q := four_mul_sq_le_two_pow hn
  have hq : 4 ≤ q := by nlinarith only [hn, hsq]
  refine ⟨hsq, ?_, hprime, ?_⟩
  · have hlow : 8 ^ m.primeFactors.card ≤ m :=
      (Finset.pow_card_le_prod _ _ _ fun p hp => (by have := hprime p hp; omega : 8 ≤ p)).trans
        (Nat.le_of_dvd (Nat.succ_pos _) (Nat.prod_primeFactors_dvd m))
    have hhigh : m < 8 ^ n := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
      change q ^ 2 + q + 1 < q ^ 3
      nlinarith only [hq, mul_le_mul hq (le_refl (q ^ 2)) (Nat.zero_le _) (Nat.zero_le _)]
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (hlow.trans_lt hhigh)).le
  · have hsmall (p : ℕ) (hp : p.Prime) (hlt : p < 27) : IsUnit ((p : ℕ) : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
      intro h
      have := hprime p (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.succ_ne_zero _⟩)
      omega
    have hm : (q : ZMod m) ^ 2 + q + 1 = 0 := by exact_mod_cast ZMod.natCast_self m
    have h7 : ((q : ZMod m) - 2) * (q + 3) = -((7 : ℕ) : ZMod m) := by
      push_cast
      linear_combination hm
    have hprod : IsUnit (((q : ZMod m) - 2) * (q + 3)) := by
      rw [h7]
      exact (hsmall 7 Nat.prime_seven (by norm_num)).neg
    exact IsUnit.mul (by exact_mod_cast hsmall 2 Nat.prime_two (by norm_num))
      (isUnit_of_mul_isUnit_left hprod)

end ErdosSwarm.Erdos30
