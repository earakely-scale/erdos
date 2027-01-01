import ErdosSwarm

/-! Restricted units for the Singer modulus, including b = 1, 7. -/
open Finset ErdosSwarm.Erdos30
variable {q m b a : ℕ} [NeZero m] (hm : m = q^2+q+1) (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : S.card = q+1)
include hm hS hk

example (hb : b ∣ m) (ha : a.Coprime b) :
    let P := m.primeFactors.filter fun p => ¬ p ∣ b
    |((S.filter fun x => IsUnit x ∧ x.val ≡ a [MOD b]).card : ℝ) -
      (q+1 : ℝ) / b * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤ 2^P.card * Real.sqrt q := by
  apply (prescribed_unit_discrepancy hm S hS hk hb ha).trans
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

example (hb : b ∣ m) (ha : a.Coprime b) (h : 2^28 * b^6 ≤ q) :
    Real.sqrt q < ((S.filter fun x => IsUnit x ∧ x.val ≡ a [MOD b]).card : ℝ) :=
  many_prescribed_units hm S hS hk hb ha h

example (h : 2^28 ≤ q) : ∃ x ∈ S, IsUnit x := by
  obtain ⟨x,hx,hu,-⟩ := exists_prescribed_unit hm S hS hk (one_dvd m)
    (Nat.coprime_one_right 0) (by simpa using h)
  exact ⟨x,hx,hu⟩

example (h7 : 7 ∣ m) (ha : a.Coprime 7) (h : 2^45 ≤ q) :
    ∃ x ∈ S, IsUnit x ∧ x.val ≡ a [MOD 7] :=
  exists_prescribed_unit hm S hS hk h7 ha (le_trans (by decide : 2^28 * 7^6 ≤ 2^45) h)

#print axioms ErdosSwarm.Erdos30.prescribed_unit_discrepancy
#print axioms ErdosSwarm.Erdos30.many_prescribed_units
#print axioms ErdosSwarm.Erdos30.exists_prescribed_unit
