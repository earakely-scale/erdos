import FormalConjectures.ErdosProblems.«697»
import ErdosSwarm.Erdos929

/-!
# Erdős Problem 697: the density `δ(m, α)` exists

Formal Conjectures states `Erdos697.density_exists`: for every `m` and `α`, the set of `n`
divisible by some `d ≡ 1 (mod m)` with `1 < d < exp (m ^ α)` has a natural density.

Every such `d` is at most `N = ⌈exp (m ^ α)⌉₊`, so it divides `N !`. Hence the set is periodic
modulo `N !`, and a periodic set has a natural density (`ErdosSwarm.Erdos929.hasDensity_of_periodic`).
-/

namespace ErdosSwarm.Erdos697

open Filter Set Real

/-- The admissible divisors are at most `⌈exp (m ^ α)⌉₊`, so they divide its factorial. -/
lemma dvd_factorial_of_mem {m d : ℕ} {α : ℝ} (hd : (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α))) :
    d ∣ (⌈exp ((m : ℝ) ^ α)⌉₊).factorial := by
  have h0 : 0 < d := by exact_mod_cast (zero_lt_one.trans hd.1)
  have hle : (d : ℝ) ≤ ⌈exp ((m : ℝ) ^ α)⌉₊ := hd.2.le.trans (Nat.le_ceil _)
  exact Nat.dvd_factorial h0 (by exact_mod_cast hle)

/-- FC `Erdos697.density_exists`: the set has a natural density. -/
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  classical
  refine ⟨_, ErdosSwarm.Erdos929.hasDensity_of_periodic
    (Nat.factorial_pos ⌈exp ((m : ℝ) ^ α)⌉₊) ?_⟩
  intro n
  refine propext ⟨fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, ?_⟩, fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, ?_⟩⟩
  · simpa using Nat.dvd_sub h3 (dvd_factorial_of_mem h2)
  · exact dvd_add h3 (dvd_factorial_of_mem h2)

end ErdosSwarm.Erdos697
