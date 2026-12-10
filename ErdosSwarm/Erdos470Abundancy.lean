import Mathlib
import FormalConjectures.ErdosProblems.«470»

/-!
# Erdős #470: without odd weird numbers, every weird number has abundancy index `< 4`

FC `Erdos470.erdos_470.variants.abundancy_index` says: if no weird number is odd, then every
weird number `n` has `σ(n)/n < 4`.

Proof. Write `n = 2^k · m` with `m` odd. If `m` were abundant, it would not be weird (it is odd),
so it would be pseudoperfect; then `n`, a multiple of `m`, is pseudoperfect too
(`pseudoperfect_mul`), contradicting that `n` is weird. So `σ(m) ≤ 2m`. Powers of two are
deficient, so `σ(2^k) < 2 · 2^k`, and `σ` is multiplicative, hence
`σ(n) = σ(2^k) σ(m) < 2 · 2^k · 2m = 4n`.
-/

namespace ErdosSwarm.Erdos470

open Nat

/-- A positive multiple of a pseudoperfect number is pseudoperfect. -/
theorem pseudoperfect_mul {m : ℕ} (hm : m.Pseudoperfect) {c : ℕ} (hc : 0 < c) :
    (c * m).Pseudoperfect := by
  obtain ⟨hm0, s, hs, hsum⟩ := hm
  refine ⟨Nat.mul_pos hc hm0, s.image (c * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    have hd' := hs hd
    rw [Nat.mem_properDivisors] at hd' ⊢
    exact ⟨Nat.mul_dvd_mul_left c hd'.1, Nat.mul_lt_mul_of_pos_left hd'.2 hc⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hc h), ← Finset.mul_sum, hsum]

/-- `σ(2^k) < 2 · 2^k`: powers of two are deficient. -/
theorem sum_divisors_two_pow_lt (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d < 2 * 2 ^ k := by
  have h := Nat.prime_two.deficient_pow (m := k)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- A number that is not abundant has `σ(m) ≤ 2m`. -/
theorem sum_divisors_le_of_not_abundant {m : ℕ} (h : ¬ m.Abundant) :
    ∑ d ∈ m.divisors, d ≤ 2 * m := by
  unfold Nat.Abundant at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- `σ(2^k · m) = σ(2^k) σ(m)` for odd `m`. -/
theorem sum_divisors_two_pow_mul {k m : ℕ} (hm : Odd m) :
    ∑ d ∈ (2 ^ k * m).divisors, d = (∑ d ∈ (2 ^ k).divisors, d) * ∑ d ∈ m.divisors, d := by
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 hm).pow_left k
  have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_one_apply] using this

/-- The key inequality: if no weird number is odd, a weird `n` has `σ(n) < 4n`. -/
theorem sum_divisors_lt_four_mul (hodd : ∀ n : ℕ, n.Weird → ¬ Odd n) {n : ℕ} (hn : n.Weird) :
    ∑ d ∈ n.divisors, d < 4 * n := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.pos.ne'
  have hm0 : 0 < m := hm.pos
  have hmab : ¬ m.Abundant := by
    intro hab
    have hps : m.Pseudoperfect := by
      by_contra hps
      exact hodd m ⟨hab, hps⟩ hm
    exact hn.2 (pseudoperfect_mul hps (by positivity))
  have hσm := sum_divisors_le_of_not_abundant hmab
  have hσm0 : 0 < ∑ d ∈ m.divisors, d :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨m, Nat.mem_divisors_self m hm0.ne', hm0⟩
  rw [sum_divisors_two_pow_mul hm]
  calc (∑ d ∈ (2 ^ k).divisors, d) * ∑ d ∈ m.divisors, d
      < (2 * 2 ^ k) * ∑ d ∈ m.divisors, d :=
        Nat.mul_lt_mul_of_pos_right (sum_divisors_two_pow_lt k) hσm0
    _ ≤ (2 * 2 ^ k) * (2 * m) := Nat.mul_le_mul_left _ hσm
    _ = 4 * (2 ^ k * m) := by ring

/-- FC `Erdos470.erdos_470.variants.abundancy_index`: if there are no odd weird numbers, every
weird number has abundancy index `< 4`. -/
theorem abundancy_index :
    (∀ n : ℕ, n.Weird → ¬Odd n) → ∀ n, n.Weird → Erdos470.AbundancyIndex n < 4 := by
  intro hodd n hn
  have hlt := sum_divisors_lt_four_mul hodd hn
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hn.pos
  unfold Erdos470.AbundancyIndex
  rw [div_lt_iff₀ hn0]
  exact_mod_cast hlt

end ErdosSwarm.Erdos470
