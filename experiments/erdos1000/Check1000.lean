import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos1000`

Run from the repository root, after the root build:
`lake env lean -DwarningAsError=true experiments/erdos1000/Check1000.lean`

FC `1000.lean`'s `variants.not_tendsto_zero`, checked against `type_of%` by `rfl` and restated
token for token; the Results export; the two lemmas behind it; and the axioms, pinned.
-/

namespace Erdos1000

open Filter
open scoped Topology

example : (type_of% @Erdos1000.erdos_1000.variants.not_tendsto_zero) =
    ∀ (n : ℕ → ℕ), StrictMono n → 0 < n 0 →
      ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := rfl

-- FC's header, token for token, proved by the Results export.
example (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
    ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
  ErdosSwarm.Results.erdos_1000_variants_not_tendsto_zero n hn hn0

example : type_of% @Erdos1000.erdos_1000.variants.not_tendsto_zero :=
  ErdosSwarm.Results.erdos_1000_variants_not_tendsto_zero

-- Infinitely many `n k` do not divide the lcm of the earlier terms, and at each such `k`,
-- `n k ≤ 2 φ_A(k)`.
example (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
    ∃ᶠ k in atTop, ¬ n k ∣ (Finset.range k).lcm n :=
  ErdosSwarm.Erdos1000.frequently_not_dvd_L hn hn0

example (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (k : ℕ)
    (hk : ¬ n k ∣ (Finset.range k).lcm n) : n k ≤ 2 * phiSeq n k :=
  ErdosSwarm.Erdos1000.le_two_mul_phiSeq hn hn0 hk

-- The bound `1/2` is attained: for `n k = 2 ^ k`, `φ_A(k)` counts the odd `m ≤ 2 ^ k` (`k ≥ 1`).
example : phiSeq (fun k => 2 ^ k) 5 = 16 := by decide

end Erdos1000

/--
info: 'ErdosSwarm.Results.erdos_1000_variants_not_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1000_variants_not_tendsto_zero
