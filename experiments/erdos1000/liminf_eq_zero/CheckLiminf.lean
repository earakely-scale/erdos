import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos1000Liminf`

Run from the repository root, after the root build:
`lake env lean -DwarningAsError=true experiments/erdos1000/liminf_eq_zero/CheckLiminf.lean`

FC `1000.lean`'s `variants.liminf_eq_zero`, checked against `type_of%` by `rfl` and restated token
for token; the Results export; the lemmas behind it; and the axioms, pinned.
-/

namespace Erdos1000

open Filter
open scoped Topology

example : (type_of% @Erdos1000.erdos_1000.variants.liminf_eq_zero) =
    ∃ n : ℕ → ℕ, StrictMono n ∧ 0 < n 0 ∧
      atTop.liminf (phiAvg n) = 0 := rfl

-- FC's header, token for token, proved by the Results export.
example :
    ∃ n : ℕ → ℕ, StrictMono n ∧ 0 < n 0 ∧
      atTop.liminf (phiAvg n) = 0 :=
  ErdosSwarm.Results.erdos_1000_variants_liminf_eq_zero

example : type_of% @Erdos1000.erdos_1000.variants.liminf_eq_zero :=
  ErdosSwarm.Results.erdos_1000_variants_liminf_eq_zero

open ErdosSwarm.Erdos1000Liminf in
-- The witness is `seq`, and its average at the end of block `r` is at most `2 / (r + 1)`.
example (r : ℕ) : phiAvg seq (c (r + 1)) ≤ 2 / ((r : ℝ) + 1) := phiAvg_c_le r

open ErdosSwarm.Erdos1000Liminf in
-- One term: if every `p ∈ s` divides `n k` and `n k / p` is an earlier term, then
-- `φ_A(k) / n_k ≤ ∏_{p ∈ s} (1 - 1/p)`.
example (n : ℕ → ℕ) (k : ℕ) {s : Finset ℕ} (hsp : ∀ p ∈ s, p.Prime)
    (hdvd : (∏ p ∈ s, p) ∣ n k) (hk : 0 < n k) (hearly : ∀ p ∈ s, ∃ j < k, n j = n k / p) :
    (phiSeq n k : ℝ) / n k ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) :=
  ratio_le_prod n k hsp hdvd hk hearly

open ErdosSwarm.Erdos1000Liminf in
-- Summing over a block: `∑_{t ⊆ W} ∏_{p ∈ t} (1 - 1/p) = 2^|W| ∏_{p ∈ W} (1 - 1/(2p))`.
example (W : Finset ℕ) :
    ∑ t ∈ W.powerset, ∏ p ∈ t, (1 - (p : ℝ)⁻¹) =
      2 ^ W.card * ∏ p ∈ W, (1 - ((2 : ℝ) * p)⁻¹) :=
  sum_powerset_prod W

open ErdosSwarm.Erdos1000Liminf in
-- Block `r` has `2^|W r|` terms below `B (r + 1)`.
example (r : ℕ) : 2 ^ (W r).card ≤ c (r + 1) := two_pow_le_c r

-- The one-term bound is sharp on a small case: for `n = (2, 6)`, `n 1 / 3 = 2` is earlier, so the
-- `m ≤ 6` that `3` divides are not counted, and `φ_A(1) = 4 = 6 (1 - 1/3)`.
example : phiSeq (fun k => if k = 0 then 2 else 6) 1 = 4 := by decide

end Erdos1000

/--
info: 'ErdosSwarm.Results.erdos_1000_variants_liminf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1000_variants_liminf_eq_zero
