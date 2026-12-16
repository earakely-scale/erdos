import ErdosSwarm.Erdos406Small

/-!
# Digits 0 and 2 in the ternary expansion of powers of two

Among the powers `2 ^ k` with `k ≤ 10000`, `Erdos406Small` classifies those missing
a ternary `0` or a ternary `2`. Their largest exponents are 15 and 8, respectively.
-/

namespace ErdosSwarm.Erdos406Small

/-- For `16 ≤ k ≤ 10000`, both `0` and `2` occur among the base-3 digits of `2 ^ k`. -/
theorem zero_mem_and_two_mem_digits_pow {k : ℕ} (h16 : 16 ≤ k) (hk : k ≤ 10000) :
    0 ∈ Nat.digits 3 (2 ^ k) ∧ 2 ∈ Nat.digits 3 (2 ^ k) := by
  have digit_lt {d : ℕ} (hd : d ∈ Nat.digits 3 (2 ^ k)) : d < 3 :=
    Nat.digits_lt_base (by decide) hd
  constructor
  · by_contra h0
    have hsub : Nat.digits 3 (2 ^ k) ⊆ [1, 2] := by
      intro d hd
      have := digit_lt hd
      interval_cases d <;> simp_all
    have := (digits_subset_one_two_iff hk).mp hsub
    omega
  · by_contra h2
    have hsub : Nat.digits 3 (2 ^ k) ⊆ [0, 1] := by
      intro d hd
      have := digit_lt hd
      interval_cases d <;> simp_all
    have := (digits_subset_zero_one_iff hk).mp hsub
    omega

end ErdosSwarm.Erdos406Small
