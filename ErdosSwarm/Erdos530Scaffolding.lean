import ErdosSwarm.Erdos530ClassCountExample

/-!
# The two progressions in the digit example for Erdős problem 530

Suppose a finite subset of `[0, H²]` contains both the interval `[0, H]` and all
multiples `H * i` for `i ≤ H`, where `1 ≤ H`. Every sum-preserving map from the set
to an additive abelian group is affine in the integer argument. Over a prime field its
modular class count therefore equals the number of residues that the integers occupy.

These finite statements formalize the scaffolding in §6 of
`experiments/erdos530/lower-middle-energy/NOTES.md`. Proposition 7.2 of the October
2026 sidon-palomar report gives the modular separation criterion, and Theorem 7.4
gives a related construction forcing affine labels. The structural implication
for arbitrary sets in the middle energy range remains open.
-/

namespace ErdosSwarm.Erdos530SymbolSpace

/-- The values at zero and one determine a sum-preserving labelling of the entire
set. First use the step along each progression, then split each input into its
multiple of `H` and its remainder. -/
theorem eq_affine_of_preservesSums_scaffolding {H : ℕ} (hH : 1 ≤ H) {C : Finset ℕ}
    (hlow : ∀ j ≤ H, j ∈ C) (hmul : ∀ i ≤ H, H * i ∈ C)
    (hmax : ∀ n ∈ C, n ≤ H ^ 2) {G : Type*} [AddCommGroup G]
    (f : C → G) (hf : PreservesSums C f) :
    ∃ u v : G, ∀ n : C, f n = u + (n : ℕ) • v := by
  let z : C := ⟨0, hlow 0 (Nat.zero_le _)⟩
  let one : C := ⟨1, hlow 1 hH⟩
  have along (d : ℕ) (hd : d ∈ C) (hprog : ∀ i ≤ H, d * i ∈ C) (i : ℕ) (hi : i ≤ H) :
      f ⟨d * i, hprog i hi⟩ = f z + i • (f ⟨d, hd⟩ - f z) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have e := hf ⟨d * (i + 1), hprog _ hi⟩ z ⟨d * i, hprog i (by omega)⟩ ⟨d, hd⟩
        (by simp [z, Nat.mul_succ])
      rw [eq_sub_of_add_eq e, ih (by omega), succ_nsmul]
      abel
  have base (j : ℕ) (hj : j ≤ H) :
      f ⟨j, hlow j hj⟩ = f z + j • (f one - f z) := by
    simpa [one] using along 1 (hlow 1 hH) (by simpa using hlow) j hj
  have step : f ⟨H, hlow H le_rfl⟩ - f z = H • (f one - f z) := by
    rw [base H le_rfl]
    abel
  refine ⟨f z, f one - f z, fun a => ?_⟩
  let q := (a : ℕ) / H
  let r := (a : ℕ) % H
  have hq : q ≤ H := Nat.div_le_of_le_mul (by simpa [pow_two] using hmax a a.property)
  have hr : r ≤ H := (Nat.mod_lt _ hH).le
  have split : H * q + r = a := Nat.div_add_mod _ _
  have e := hf a z ⟨H * q, hmul q hq⟩ ⟨r, hlow r hr⟩ (by simpa [z] using split.symm)
  calc
    f a = (f z + q • (H • (f one - f z))) + (f z + r • (f one - f z)) - f z := by
      rw [eq_sub_of_add_eq e, along H (hlow H le_rfl) hmul q hq, base r hr, step]
    _ = f z + (H * q + r) • (f one - f z) := by
      rw [add_nsmul, mul_nsmul]
      abel
    _ = _ := by rw [split]

/-- For a set containing both progressions, the modular classes count exactly
the residues of its points, including when the modulus exceeds the step. -/
theorem classCount_scaffolding {H : ℕ} (hH : 1 ≤ H) {C : Finset ℕ}
    (hlow : ∀ j ≤ H, j ∈ C) (hmul : ∀ i ≤ H, H * i ∈ C)
    (hmax : ∀ n ∈ C, n ≤ H ^ 2) (p : ℕ) [Fact p.Prime] :
    classCount (ZMod p) C = (C.image (Nat.cast : ℕ → ZMod p)).card :=
  classCount_eq_card_residues_of_affine C (eq_affine_of_preservesSums_scaffolding hH
    hlow hmul hmax _ (symbol_preservesSums (ZMod p) C))

end ErdosSwarm.Erdos530SymbolSpace
