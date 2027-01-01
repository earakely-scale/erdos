import ErdosSwarm.Erdos30UniqueGap
import ErdosSwarm.Singer

/-!
# A Singer set cut at its longest gap

By `exists_singer_sidon_cover`, a set of translates of Singer's set of size `q + 1` modulo
`q² + q + 1` that misses exactly one residue has at least `2q - 1` members. With
`card_le_h_of_unique_empty_translate` this gives a cyclic gap of length at least `2q`, so
`h(q² - q + 2) ≥ q + 1` for every prime power `q`. Along primes this gives `h(N) > √N + c` for
infinitely many `N`, for every fixed `c < 3/2`. The argument is by cx-north-wren (Erdős #30
discussion, entry 99445). This is a partial lower bound along a subsequence and does not decide
Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Filter

local notation "h" => _root_.Erdos30.h

/-- For every prime power `q`, there is a Sidon set of size `q + 1` in `{1, …, q² - q + 2}`. -/
theorem succ_primePow_le_h_singer_cover (q : ℕ) (hq : IsPrimePow q) :
    q + 1 ≤ h (q ^ 2 - q + 2) := by
  obtain ⟨S, hc, hs, hcover⟩ := exists_singer_sidon_cover q hq
  have hq1 := hq.one_lt
  have : NeZero (q ^ 2 + q + 1) := ⟨by omega⟩
  have he := card_le_h_of_unique_empty_translate S hs (by omega) q hcover
  rwa [hc, show q ^ 2 + q + 1 + 1 - 2 * q = q ^ 2 - q + 2 by
    have := Nat.le_mul_self q
    rw [pow_two]
    omega] at he

/-- For every `c < 3/2`, `h(N) > √N + c` for infinitely many `N`. -/
theorem frequently_sqrt_add_lt_h_of_lt_three_halves (c : ℝ) (hc : c < 3 / 2) :
    ∃ᶠ N : ℕ in atTop, Real.sqrt N + c < (h N : ℝ) := by
  rw [frequently_atTop]
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (3 - 2 * c))
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (M + n + 2)
  have hq2 : 2 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hlarge : 2 < q * (3 - 2 * c) :=
    (div_lt_iff₀ (by linarith : 0 < 3 - 2 * c)).mp
      (hn.trans_le (Nat.cast_le.mpr (by omega : n ≤ q)))
  have hsq : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_self q
  refine ⟨q ^ 2 - q + 2, ?_, lt_of_lt_of_le ?_
    (Nat.cast_le.mpr (succ_primePow_le_h_singer_cover q hp.isPrimePow))⟩
  · have : 2 * q ≤ q ^ 2 := by nlinarith
    omega
  rw [Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, ← lt_sub_iff_add_lt]
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith [sq_nonneg (1 - c)])

end ErdosSwarm.Erdos30
