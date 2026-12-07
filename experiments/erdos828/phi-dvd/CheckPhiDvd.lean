import ErdosSwarm

/-!
# Check: Erdős #828, `φ n ∣ n ↔ n ≤ 1 ∨ n = 2^a·3^b` with `a > 0`

Restates the Formal Conjectures textbook variant through the root import, `_root_`-qualified by
`type_of%` and token for token, and applies it: `φ 12 ∣ 12` (`12 = 2^2·3^1`), `φ 18 ∣ 18`
(`18 = 2^1·3^2`) and `¬ φ 10 ∣ 10` (`5 ∣ 10` but `5 ∤ 2^a·3^b`).
-/

open scoped Nat

example : type_of% @_root_.Erdos828.erdos_828.variants.phi_dvd_self_iff_pow2_pow3 :=
  ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3

-- The upstream statement, token for token (pinned FC 828.lean line 53).
section Literal
open _root_.Erdos828

example {n : ℕ} :
    φ n ∣ n ↔ n ≤ 1 ∨ ∃ᵉ (a > 0) (b), n = 2 ^ a * 3 ^ b :=
  ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3

end Literal

/-- `12 = 2^2·3^1`, so `φ 12 ∣ 12`. -/
example : φ 12 ∣ 12 :=
  ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3.mpr
    (Or.inr ⟨2, by norm_num, 1, by norm_num⟩)

/-- `18 = 2^1·3^2`, so `φ 18 ∣ 18`. -/
example : φ 18 ∣ 18 :=
  ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3.mpr
    (Or.inr ⟨1, by norm_num, 2, by norm_num⟩)

/-- `10` is neither `≤ 1` nor of the form `2^a·3^b`, since `5 ∣ 10`. So `¬ φ 10 ∣ 10`. -/
example : ¬ φ 10 ∣ 10 := by
  rw [ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3]
  rintro (h | ⟨a, -, b, hab⟩)
  · norm_num at h
  · have h5 : 5 ∣ 2 ^ a * 3 ^ b := by
      rw [← hab]
      norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    rcases hp5.dvd_mul.mp h5 with h | h
    · have := hp5.dvd_of_dvd_pow h
      norm_num at this
    · have := hp5.dvd_of_dvd_pow h
      norm_num at this

/-- The exceptional cases `n = 0` and `n = 1`. -/
example : φ 0 ∣ 0 ∧ φ 1 ∣ 1 :=
  ⟨ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3.mpr (Or.inl (by norm_num)),
    ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3.mpr (Or.inl le_rfl)⟩

#print axioms ErdosSwarm.Results.erdos_828_variants_phi_dvd_self_iff_pow2_pow3
#print axioms ErdosSwarm.Erdos828.eq_three_pow_of_totient_dvd_two_mul
