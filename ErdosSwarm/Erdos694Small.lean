import FormalConjectures.ErdosProblems.«694»

/-!
# Erdős Problem 694, Carmichael's question, for `n ≤ 100`

Formal Conjectures asks (`erdos_694.variants.carmichael`, research open) whether some `n > 0`
has exactly one `m` with `φ m = n`. This file proves that no `0 < n ≤ 100` does
(`carmichael_le_100`).

Method:
* `primeFactor_le`: if `p` is a prime factor of `m`, then `p - 1 = φ p` divides `φ m`, so
  `p ≤ φ m + 1`.
* `mul_prod_le`: by Mathlib's `Nat.totient_mul_prod_primeFactors`, if `0 < φ m ≤ X` then
  `m * ∏ (p - 1) ≤ X * ∏ p`, both products over the primes `p ≤ X + 1`. So every preimage of
  `n ≤ X` is at most `bound X = X * ∏ p / ∏ (p - 1)`, and `bound 100 = 839`.
* `cert_ok`: for every `m ≤ 839` with `0 < φ m ≤ 100`, `cert.getD m 0` is a second preimage of
  `φ m`, checked by `decide +kernel` with `φ` computed by `phiC`, a gcd count (`phiC_eq`).

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos694Small

open Finset

/-- `φ n` as a gcd count. -/
def phiC (n : ℕ) : ℕ := (List.range n).countP fun a => Nat.gcd n a == 1

theorem phiC_eq (n : ℕ) : phiC n = Nat.totient n := by
  rw [Nat.totient, Finset.card, Finset.filter_val, Finset.range_val, Multiset.range,
    Multiset.filter_coe, Multiset.coe_card, phiC, List.countP_eq_length_filter]
  congr 1

/-- A prime factor `p` of `m` has `p - 1 ∣ φ m`, so `p ≤ φ m + 1`. -/
theorem primeFactor_le {m p : ℕ} (h0 : 0 < Nat.totient m) (hp : p ∈ m.primeFactors) :
    p ≤ Nat.totient m + 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime hpp] at hd
  have := Nat.le_of_dvd h0 hd
  omega

/-- The primes `p ≤ X + 1`. -/
def P (X : ℕ) : Finset ℕ := (range (X + 2)).filter Nat.Prime

theorem mul_prod_le {m X : ℕ} (h0 : 0 < Nat.totient m) (hX : Nat.totient m ≤ X) :
    m * ∏ p ∈ P X, (p - 1) ≤ X * ∏ p ∈ P X, p := by
  have hsub : m.primeFactors ⊆ P X := fun p hp => by
    have := primeFactor_le h0 hp
    exact mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_of_mem_primeFactors hp⟩
  rw [← prod_sdiff hsub, ← prod_sdiff hsub (f := fun p => p)]
  have key := Nat.totient_mul_prod_primeFactors m
  have hle : ∏ p ∈ P X \ m.primeFactors, (p - 1) ≤ ∏ p ∈ P X \ m.primeFactors, p :=
    prod_le_prod' fun p _ => Nat.sub_le p 1
  calc m * ((∏ p ∈ P X \ m.primeFactors, (p - 1)) * ∏ p ∈ m.primeFactors, (p - 1))
      = (∏ p ∈ P X \ m.primeFactors, (p - 1)) * (m * ∏ p ∈ m.primeFactors, (p - 1)) := by ring
    _ = (∏ p ∈ P X \ m.primeFactors, (p - 1)) * (Nat.totient m * ∏ p ∈ m.primeFactors, p) := by
        rw [key]
    _ ≤ (∏ p ∈ P X \ m.primeFactors, p) * (X * ∏ p ∈ m.primeFactors, p) :=
        Nat.mul_le_mul hle (Nat.mul_le_mul_right _ hX)
    _ = X * ((∏ p ∈ P X \ m.primeFactors, p) * ∏ p ∈ m.primeFactors, p) := by ring

/-- Every preimage of a value in `(0, X]` is at most `bound X`. -/
def bound (X : ℕ) : ℕ := X * (∏ p ∈ P X, p) / ∏ p ∈ P X, (p - 1)

theorem le_bound {m X : ℕ} (h0 : 0 < Nat.totient m) (hX : Nat.totient m ≤ X) : m ≤ bound X := by
  have hpos : 0 < ∏ p ∈ P X, (p - 1) := prod_pos fun p hp => by
    have := (mem_filter.1 hp).2.two_le
    omega
  exact (Nat.le_div_iff_mul_le hpos).2 (mul_prod_le h0 hX)

theorem bound_100 : bound 100 = 839 := by decide +kernel

/-- The partner check: every `m ≤ B` with `0 < φ m ≤ X` has `C.getD m 0 ≠ m` with the same `φ`. -/
def certOK (X B : ℕ) (C : List ℕ) : Bool :=
  (List.range (B + 1)).all fun m =>
    !(decide (0 < phiC m) && decide (phiC m ≤ X)) ||
      (C.getD m 0 != m && phiC (C.getD m 0) == phiC m)

theorem partner {X B : ℕ} {C : List ℕ} (h : certOK X B C = true) {m : ℕ} (hm : m ≤ B)
    (h0 : 0 < Nat.totient m) (hX : Nat.totient m ≤ X) :
    ∃ m', m' ≠ m ∧ Nat.totient m' = Nat.totient m := by
  unfold certOK at h
  rw [List.all_eq_true] at h
  have := h m (List.mem_range.2 (by omega))
  simp only [phiC_eq, h0, hX, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact ⟨C.getD m 0, this.1, this.2⟩

/-- If every `m ≤ bound X` with `0 < φ m ≤ X` has a partner, no `n ∈ (0, X]` has a unique
preimage. -/
theorem not_unique {X : ℕ} {C : List ℕ} (h : certOK X (bound X) C = true) {n : ℕ} (hn : 0 < n)
    (hX : n ≤ X) : ¬ ∃! m, Nat.totient m = n := by
  rintro ⟨m, hm, huniq⟩
  subst hm
  obtain ⟨m', hne, heq⟩ := partner h (le_bound hn hX) hn hX
  exact hne (huniq m' heq)

/-- `cert.getD m 0` is a second preimage of `φ m` for `m ≤ 839` with `0 < φ m ≤ 100`. -/
def cert : List ℕ := [
  0,2,1,4,3,8,3,9,5,7,5,22,5,21,7,16,15,32,7,27,15,13,11,46,15,33,13,19,13,58,
  15,62,17,25,17,39,13,57,19,35,17,55,13,49,25,35,23,94,17,43,25,64,35,106,19,41,35,37,29,118,
  17,77,31,37,51,104,25,134,51,92,35,142,35,91,37,41,37,61,35,158,51,162,41,166,35,128,43,116,41,115,
  35,73,69,61,47,73,51,119,43,61,41,125,51,0,65,65,53,0,37,0,41,73,65,0,37,89,87,73,59,97,
  51,0,61,164,61,101,37,0,85,147,65,0,41,0,67,73,85,0,69,0,65,188,71,0,65,0,73,129,73,0,
  41,0,73,97,61,0,65,0,79,0,85,0,81,0,123,123,83,0,65,0,85,0,129,0,87,0,123,0,89,0,
  65,0,73,0,89,0,61,0,141,0,73,0,85,0,97,97,129,0,61,0,123,0,101,0,85,0,0,0,97,0,
  65,0,0,0,0,0,73,0,0,0,123,0,73,0,97,0,0,0,73,0,89,0,0,0,73,0,0,0,97,0,
  85,0,0,0,0,0,123,0,0,0,101,0,73,0,0,0,0,0,129,0,97,0,0,0,123,0,0,0,0,0,
  73,0,0,0,0,0,89,0,0,0,97,0,141,0,0,0,0,0,97,0,0,0,0,0,129,0,0,0,0,0,
  123,0,0,0,0,0,97,0,0,0,0,0,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  123,0,0,0,0,0,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem cert_ok : certOK 100 839 cert = true := by decide +kernel

/-- FC `erdos_694.variants.carmichael` fails below `100`: no `0 < n ≤ 100` has a unique
preimage under `φ`. -/
theorem carmichael_le_100 : ¬ ∃ n > 0, n ≤ 100 ∧ ∃! m, Nat.totient m = n := by
  rintro ⟨n, hn, hX, h⟩
  exact not_unique (X := 100) (C := cert) (bound_100 ▸ cert_ok) hn hX h

end ErdosSwarm.Erdos694Small
