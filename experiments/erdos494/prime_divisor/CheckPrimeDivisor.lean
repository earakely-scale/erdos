import ErdosSwarm

/-!
# Check: Erdős #494, Selfridge–Straus when a prime `p > k` divides `|A|`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/prime_divisor/CheckPrimeDivisor.lean`
-/

open Finset

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.card_divisible_by_prime_gt_k :=
  ErdosSwarm.Results.erdos_494_variants_card_divisible_by_prime_gt_k

-- The same statement, written out as in FC 494.lean.
example : ∀ (k card p : ℕ), p.Prime → k ∈ Set.Ioo 0 p → p ∣ card → Erdos494.Erdos494Unique k card :=
  ErdosSwarm.Results.erdos_494_variants_card_divisible_by_prime_gt_k

-- The module theorem, restated.
example {k n p : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) (hpn : p ∣ n) {A B : Finset ℂ}
    (hA : A.card = n) (hB : B.card = n)
    (h : Erdos494.sumMultiset A k = Erdos494.sumMultiset B k) : A = B :=
  ErdosSwarm.Erdos494.PrimeDivisor.eq_of_sumMultiset_eq hp hk0 hkp hpn hA hB h

-- Specialization: `k = 3`, `|A| = |B| = 10`, `p = 5`.
example (A B : Finset ℂ) (hA : A.card = 10) (hB : B.card = 10)
    (h : Erdos494.sumMultiset A 3 = Erdos494.sumMultiset B 3) : A = B :=
  ErdosSwarm.Erdos494.PrimeDivisor.eq_of_sumMultiset_eq (p := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hA hB h

-- Specialization: `k = 4`, `|A| = |B| = 7`, `p = 7`.
example (A B : Finset ℂ) (hA : A.card = 7) (hB : B.card = 7)
    (h : Erdos494.sumMultiset A 4 = Erdos494.sumMultiset B 4) : A = B :=
  ErdosSwarm.Erdos494.PrimeDivisor.eq_of_sumMultiset_eq (p := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hA hB h

-- The Newton-type identity `i S_i(t) = ∑_{j < i} (-1)^j W_{i-1-j}(j+1)`.
example (A : Finset ℂ) (t i : ℕ) :
    (i : ℂ) * ErdosSwarm.Erdos494.PrimeDivisor.S A i t =
      ∑ j ∈ range i, (-1 : ℂ) ^ j * ErdosSwarm.Erdos494.PrimeDivisor.W A t (i - 1 - j) (j + 1) :=
  ErdosSwarm.Erdos494.PrimeDivisor.newton A t i

-- Coefficient values. For `k = 2` the coefficient is `2n - 2 ^ t`, as in the `k = 2` module:
-- `M(6, 3, 2) = 12 - 8 = 4`. Also `M(10, 4, 3) = -48 ≡ 2 = (-1)^2 · 2! · 3^4 (mod 5)`.
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 6 3 2 = 4 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 10 4 3 = -48 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 10 1 4 = 2016 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 10 4 3 % 5 = 2 * 3 ^ 4 % 5 := by decide +kernel

/--
info: 'ErdosSwarm.Results.erdos_494_variants_card_divisible_by_prime_gt_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_494_variants_card_divisible_by_prime_gt_k

/--
info: 'ErdosSwarm.Erdos494.PrimeDivisor.eq_of_sumMultiset_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos494.PrimeDivisor.eq_of_sumMultiset_eq
