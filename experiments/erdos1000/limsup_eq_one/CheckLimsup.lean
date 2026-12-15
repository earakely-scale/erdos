import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos1000Limsup`

Run from the repository root, after the root build:
`lake env lean -DwarningAsError=true experiments/erdos1000/limsup_eq_one/CheckLimsup.lean`

FC `1000.lean`'s `variants.limsup_eq_one`, checked against `type_of%` by `rfl` and restated token
for token; the Results export; the lemmas behind it; and the axioms, pinned.
-/

namespace Erdos1000

open Filter
open scoped Topology

example : (type_of% @Erdos1000.erdos_1000.variants.limsup_eq_one) =
    ∀ (n : ℕ → ℕ), StrictMono n → 0 < n 0 →
      atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0 →
        atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1 := rfl

-- FC's header, token for token, proved by the Results export.
example (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0)
    (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) :
    atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1 :=
  ErdosSwarm.Results.erdos_1000_variants_limsup_eq_one n hn hn0 h

example : type_of% @Erdos1000.erdos_1000.variants.limsup_eq_one :=
  ErdosSwarm.Results.erdos_1000_variants_limsup_eq_one

-- A prime dividing `n k` and no earlier term gives `φ_A(k) / n_k ≥ 1 - 1/p`.
example (n : ℕ → ℕ) (k p : ℕ) (hk : 0 < n k) (hp : p.Prime) (hpk : p ∣ n k)
    (hnew : ∀ j < k, ¬ p ∣ n j) : 1 - 1 / (p : ℝ) ≤ (phiSeq n k : ℝ) / (n k : ℝ) :=
  ErdosSwarm.Erdos1000Limsup.one_sub_inv_le_ratio n hk hp hpk hnew

-- `φ(m) / m ≥ ∏_{p ∈ S} (1 - 1/p)` when the prime factors of `m` lie in a set `S` of primes.
example (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hS : m.primeFactors ⊆ S)
    (hSp : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ (m.totient : ℝ) / m :=
  ErdosSwarm.Erdos1000Limsup.prod_le_totient_ratio hm hS hSp

-- The bound `1 - 1/p` is attained: for `n = (2, 6)`, the new prime `3` of `n 1 = 6` leaves the
-- four `m ≤ 6` with `3 ∤ m`, so `φ_A(1) = 4 = 6 - 6/3`.
example : phiSeq (fun k => if k = 0 then 2 else 6) 1 = 4 := by decide

end Erdos1000

/--
info: 'ErdosSwarm.Results.erdos_1000_variants_limsup_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1000_variants_limsup_eq_one
