import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #697, `density_exists`. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos697.density_exists :=
  ErdosSwarm.Results.erdos_697_density_exists

open Filter Set Real
open scoped Topology

namespace Erdos697

-- the FC statement, token for token (FC 697.lean, `theorem density_exists`)
example (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ :=
  ErdosSwarm.Results.erdos_697_density_exists m α

end Erdos697

-- the step: every admissible divisor divides `⌈exp (m ^ α)⌉₊ !`
example {m d : ℕ} {α : ℝ} (hd : (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α))) :
    d ∣ (⌈exp ((m : ℝ) ^ α)⌉₊).factorial :=
  ErdosSwarm.Erdos697.dvd_factorial_of_mem hd

-- the periodic-density lemma it uses (accepted, ErdosSwarm/Erdos929.lean)
example {p : ℕ → Prop} [DecidablePred p] {M : ℕ} (hM : 0 < M) (hp : Function.Periodic p M) :
    {n : ℕ | p n}.HasDensity ((Nat.count p M : ℝ) / M) :=
  ErdosSwarm.Erdos929.hasDensity_of_periodic hM hp

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_697_density_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_697_density_exists
