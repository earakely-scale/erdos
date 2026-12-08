import FormalConjectures.ErdosProblems.«16»
import Mathlib.Data.Nat.ModEq

/-!
# Erdős #16: an arithmetic progression of odd numbers not of the form `2 ^ k + p`

Erdős (1950) showed with covering congruences that the odd numbers which are not of the
form `2 ^ k + p` (`p` prime) contain an infinite arithmetic progression. We use his
progression `x ≡ 7629217 (mod 11184810)`.

Put `M = 5592405 = 3 · 5 · 7 · 13 · 17 · 241`, so `11184810 = 2 * M` and `2 ^ 24 ≡ 1 (mod M)`.
If `x = 2 ^ k + p`, then `p ≡ c_r (mod M)` with `r = k % 24` and
`c_r = (7629217 + M - 2 ^ r % M) % M`. For each of the 24 residues `r`, one of the six primes
`q ∈ {3, 5, 7, 13, 17, 241}` divides `c_r`, so `q ∣ p`, hence `p = q`. But then
`c_r = p % M = q ≤ 241`, while every `c_r` exceeds 241. The 24 residue checks are done by
`decide +kernel`. The case `k = 0` needs no special treatment.
-/

namespace ErdosSwarm.Erdos16

/-- The modulus `3 · 5 · 7 · 13 · 17 · 241`; the progression's difference is `2 * M`. -/
private abbrev M : ℕ := 5592405

private theorem two_pow_24_mod : 2 ^ 24 % M = 1 := by decide +kernel

/-- For each residue `r` of the exponent modulo 24, a covering prime divides `c_r`, and
`c_r` is larger than that prime. -/
private theorem covering_residues : ∀ r : Fin 24,
    ∃ q ∈ ([3, 5, 7, 13, 17, 241] : List ℕ), 2 ≤ q ∧ q ∣ M ∧
      q ∣ (7629217 + M - 2 ^ (r : ℕ) % M) % M ∧ q < (7629217 + M - 2 ^ (r : ℕ) % M) % M := by
  decide +kernel

/-- `2 ^ k` is congruent to `2 ^ (k % 24)` modulo `M`. -/
private theorem two_pow_mod_M (k : ℕ) : 2 ^ k % M = 2 ^ (k % 24) % M := by
  conv_lhs => rw [← Nat.mod_add_div k 24, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 24),
    two_pow_24_mod, one_pow, Nat.one_mod, mul_one, Nat.mod_mod]

/-- No member of Erdős's progression is `2 ^ k + p` with `p` prime. -/
theorem not_eq_two_pow_add_prime (m k p : ℕ) (hp : p.Prime) :
    7629217 + m * 11184810 ≠ 2 ^ k + p := by
  intro hx
  obtain ⟨q, _, hq2, hqM, hqc, hqlt⟩ := covering_residues ⟨k % 24, Nat.mod_lt _ (by decide)⟩
  simp only at hqc hqlt
  -- `p % M = c_r`
  have hpM : p % M = (7629217 + M - 2 ^ (k % 24) % M) % M := by
    have h1 : (2 ^ k + p) % M = 7629217 % M := by
      rw [← hx]; simp [M, Nat.add_mod, Nat.mul_mod]
    have h2 : 2 ^ (k % 24) % M < M := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod, two_pow_mod_M] at h1
    simp only [M] at h1 h2 ⊢
    omega
  have hqp : q ∣ p := by
    have : q ∣ p % M := hpM ▸ hqc
    have h := Nat.div_add_mod p M
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left hqM _) this
  have hpq : q = p := ((Nat.prime_def.mp hp).2 q hqp).resolve_left (by omega)
  subst hpq
  have hcM : (7629217 + M - 2 ^ (k % 24) % M) % M < M := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)] at hpM
  omega

/-- Erdős's progression `7629217 + 11184810 m` lies in `Erdos16Set`. -/
theorem progression_subset :
    { x | ∃ m : ℕ, x = 7629217 + m * 11184810 } ⊆ Erdos16.Erdos16Set := by
  rintro x ⟨m, rfl⟩
  refine ⟨⟨3814608 + m * 5592405, by ring⟩, ?_⟩
  rintro ⟨k, p, hp, hx⟩
  exact not_eq_two_pow_add_prime m k p hp hx

/-- The odd numbers not of the form `2 ^ k + p` contain an infinite arithmetic progression
(Erdős 1950). -/
theorem exists_progression_subset :
    ∃ a d : ℕ, d > 0 ∧ { x | ∃ m : ℕ, x = a + m * d } ⊆ Erdos16.Erdos16Set :=
  ⟨7629217, 11184810, by decide, progression_subset⟩

end ErdosSwarm.Erdos16
