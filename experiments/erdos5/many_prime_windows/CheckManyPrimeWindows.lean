import ErdosSwarm

/-! Root-import checks for the uniform lower density of windows containing many primes. -/

open Finset Real
open ErdosSwarm.Erdos5

-- The positive lower density is independent of the logarithmic window coefficient.
example : ∃ d > (0 : ℝ), ∀ c ≥ (1 : ℝ),
    d ≤ {x : ℕ | log 2 / 8 * c ≤
      (((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card : ℝ)}.lowerDensity Set.univ :=
  exists_lowerDensity_primeWindows_fraction

-- Both conclusions have the same density constant, including as k grows.
example : ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ d > (0 : ℝ),
    (∀ c ≥ (1 : ℝ), d ≤ {x : ℕ | a * c ≤
      (((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card : ℝ)}.lowerDensity Set.univ) ∧
    ∀ k : ℕ, 1 ≤ k → d ≤ {x : ℕ | k ≤
      ((Ioc x (x + ⌊B * k * log x⌋₊)).filter Nat.Prime).card}.lowerDensity Set.univ :=
  exists_uniform_lowerDensity_manyPrimeWindows

example : ∃ d > (0 : ℝ), d ≤ {x : ℕ | log 2 / 8 ≤
    (((Ioc x (x + ⌊log x⌋₊)).filter Nat.Prime).card : ℝ)}.lowerDensity Set.univ := by
  obtain ⟨d, hd, h⟩ := exists_lowerDensity_primeWindows_fraction
  exact ⟨d, hd, by simpa only [primesInWindow, mul_one, one_mul] using h 1 le_rfl⟩

example : ∃ B > (0 : ℝ), ∃ d > (0 : ℝ), d ≤ {x : ℕ | 3 ≤
    ((Ioc x (x + ⌊B * 3 * log x⌋₊)).filter Nat.Prime).card}.lowerDensity Set.univ := by
  obtain ⟨_, _, B, hB, d, hd, _, h⟩ := exists_uniform_lowerDensity_manyPrimeWindows
  exact ⟨B, hB, d, hd, by simpa only [primesInWindow, Nat.cast_ofNat] using h 3 (by decide)⟩

-- The prime at the left endpoint is excluded and the prime at the right endpoint is included.
example : primesInWindow 2 5 = 3 := by decide

#print axioms ErdosSwarm.Erdos5.exists_lowerDensity_primeWindows_fraction
#print axioms ErdosSwarm.Erdos5.exists_uniform_lowerDensity_manyPrimeWindows
