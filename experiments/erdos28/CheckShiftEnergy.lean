import ErdosSwarm

/-! Energy of the shifted count with any width and any cutoff. -/

open Finset ErdosSwarm.Erdos28

variable (A : Set ℕ) {S : Finset ℕ} {N : ℕ}
  (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A)

include hS hA in
example (H m : ℕ) :
    2 * ∑ i ∈ range m, ((S ×ˢ range H).filter fun p => p.1 + p.2 = i).card ^ 2 ≤
      2*H^2 + H*(6*S.card + fourfoldSquareMass A (2*N)) :=
  shifted_energy_le A hS hA H m

include hS hA in
example (m : ℕ) : 2 * ∑ i ∈ range m, (shiftedPairs S 0 i).card ^ 2 ≤ 0 := by
  simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
    shifted_energy_le A hS hA 0 m

#print axioms shifted_energy_le
